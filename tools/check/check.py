import argparse
import collections
import concurrent.futures
import csv
import glob
import hashlib
import os
import re
import shutil
import subprocess
import sys
import time

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
sys.path.insert(0, os.path.join(ROOT, 'tools'))
sys.path.insert(0, os.path.join(ROOT, 'tools', 'check'))

import cfgmeta
import repo
import tlcmod

EXPECTED = os.path.join(ROOT, 'tools', 'check', 'expected.tsv')
FIELDS = ['model', 'config', 'verdict', 'name']
LINE_RE = re.compile(r'^(\S+)(?: \(\S+\))? \| exit (\d+) \| (.*?)(?: \| (.*))?$')
CACHEABLE_RE = re.compile(r'\| exit (?:0|1[1-4]) \||\| refused \|')
STATES_RE = re.compile(r'([0-9,]+) distinct states found')
SORRY_RE = re.compile(r"\buses 'sorry'")
CFG_SYM_RE = re.compile(r'^\s*SYMMETRY\b', re.M)
CFG_PROP_RE = re.compile(r'^\s*PROPERT(?:Y|IES)\b', re.M)
TLC_VERDICT_RE = re.compile(
    r'Model checking completed\. No error has been found\.|'
    r'Invariant [A-Za-z0-9_]+ is violated|'
    r'Action property [A-Za-z0-9_]+ is violated|'
    r'Temporal properties were violated|'
    r'Deadlock reached|'
    r'Error: [^.]*'
)
TLAC_KEY_VARS = (
    'TLAC_MAX', 'TLAC_NOFAST', 'TLAC_STATS', 'TLAC_COUNT', 'TLAC_ORACLE',
    'TLAC_DISK', 'TLAC_DISK_MEM', 'TLAC_EAGER_FCN', 'TLAC_ASSERT_LAZY',
    'TLAC_MAX_STATES', 'TLAC_MAX_DEPTH', 'TLAC_TIMEOUT_SEC',
)


def _log(msg):
    print(msg, file=sys.stderr, flush=True)


def _print_fail(msg):
    print(f'\nFAIL {msg}\n', flush=True)


def _distinct_states(text):
    if not text:
        return None
    m = STATES_RE.search(text)
    return int(m.group(1).replace(',', '')) if m else None


def _is_cacheable(line):
    if '| Stopped at ' in line or '| 0 distinct states found' in line:
        return False
    return bool(CACHEABLE_RE.search(line))


def _cfg_has_symmetry_and_properties(cfg_path):
    try:
        with open(cfg_path, errors='replace') as f:
            clean = repo.strip_tla_comments(f.read())
    except OSError:
        return False
    return bool(CFG_SYM_RE.search(clean) and CFG_PROP_RE.search(clean))


def verdict(code, detail, states=None):
    if code == 124 or detail.startswith('capped at '):
        return 'capped', ''
    if detail.startswith('Stopped at '):
        return 'error', detail
    if 'Model checking completed' in detail:
        if code != 0:
            return 'error', f'exit {code}'
        distinct = _distinct_states(states) if states is not None else _distinct_states(detail)
        if distinct == 0:
            return 'error', 'zero reachable states'
        return 'pass', ''
    found = None
    for kind, pattern in (('invariant', r'Invariant (\w+) is violated'), ('property', r'Action property (\w+) is violated')):
        x = re.search(pattern, detail)
        if x:
            found = kind, x.group(1)
            break
    if not found:
        for kind, text in (('temporal', 'Temporal properties'), ('deadlock', 'Deadlock'), ('assert', 'Assert')):
            if text in detail:
                found = kind, ''
                break
    if not found:
        return 'error', detail
    return found if 11 <= code <= 14 else ('error', f'exit {code}')


def parse_lines(text):
    results = {}
    for line in text.splitlines():
        if ' | no unique module' in line:
            results[line.split(' | ', 1)[0]] = ('error', 'no unique module')
            continue
        x = LINE_RE.match(line.strip())
        if x:
            results[x.group(1)] = verdict(int(x.group(2)), x.group(3), x.group(4))
    return results


def read_expected(path=None):
    path = path or EXPECTED
    with open(path, newline='') as f:
        reader = csv.DictReader(f, delimiter='\t')
        if reader.fieldnames != FIELDS:
            sys.exit(f'{path}: unexpected header')
        return {(r['model'], r['config']): (r['verdict'], r['name']) for r in reader}


def write_expected(rows, path=None):
    path = path or EXPECTED
    tmp = path + '.tmp'
    with open(tmp, 'w', newline='') as f:
        f.write('\t'.join(FIELDS) + '\n')
        for (m, c), (v, n) in sorted(rows.items()):
            f.write(f'{m}\t{c}\t{v}\t{n}\n')
    os.replace(tmp, path)


def targets(root=None):
    return repo.targets(root or ROOT)


def _specs_dir(mdir):
    sub = os.path.join(mdir, 'specs')
    return sub if os.path.isdir(sub) else mdir


def generated(mdir):
    specs = _specs_dir(mdir)
    for f in os.listdir(specs) if os.path.isdir(specs) else []:
        if f.endswith('.cfg') or (f.startswith('MC_') and f.endswith('.tla')) or f == cfgmeta.FILE:
            os.remove(os.path.join(specs, f))
    subprocess.run([sys.executable, '-I', os.path.join(mdir, 'cfgs.py')], stdout=subprocess.DEVNULL, check=True)
    return sorted(f[:-4] for f in os.listdir(specs) if f.endswith('.cfg'))


def list_tla_configs(mdir):
    specs = _specs_dir(mdir)
    cfgs_py = os.path.join(mdir, 'cfgs.py')
    if os.path.isdir(specs):
        cfgs = sorted(f for f in os.listdir(specs) if f.endswith('.cfg'))
        if cfgs and (not os.path.isfile(cfgs_py) or os.path.isfile(os.path.join(specs, cfgmeta.FILE))):
            cfgs_mtime = os.path.getmtime(cfgs_py) if os.path.isfile(cfgs_py) else 0
            if min(os.path.getmtime(os.path.join(specs, f)) for f in cfgs) >= cfgs_mtime:
                return [f[:-4] for f in cfgs]
    return generated(mdir)


def shows(mdir, rows):
    meta = cfgmeta.read(_specs_dir(mdir))
    return lambda c: cfgmeta.shows(meta.get(c), *rows.get(c, ('', '')))


def _hash_file(h, path):
    with open(path, 'rb') as f:
        for chunk in iter(lambda: f.read(65536), b''):
            h.update(chunk)


def _lib_tla_files(root):
    files = []
    lib_dir = os.path.join(root, 'lib')
    if os.path.isdir(lib_dir):
        for name in sorted(os.listdir(lib_dir)):
            p = os.path.join(lib_dir, name)
            if name.endswith('.tla') and os.path.isfile(p):
                files.append(p)
    for tree in ('components', 'models'):
        tree_dir = os.path.join(root, tree)
        if os.path.isdir(tree_dir):
            for comp in sorted(os.listdir(tree_dir)):
                sd = os.path.join(tree_dir, comp, 'specs')
                if os.path.isdir(sd):
                    for name in sorted(os.listdir(sd)):
                        p = os.path.join(sd, name)
                        if name.endswith('.tla') and not name.startswith('MC_') and os.path.isfile(p):
                            files.append(p)
    return files


def _backend_key(root, checker):
    if checker == 'tlc':
        return 'tlc'
    tlac_dir = os.path.join(root, 'tools', 'tlac')
    paths = sorted(glob.glob(os.path.join(tlac_dir, '*.java')))
    paths += sorted(glob.glob(os.path.join(tlac_dir, 'rt', '*')))
    paths.append(os.path.join(tlac_dir, 'tlac.sh'))
    paths.append(os.path.join(tlac_dir, 'build_cache.sh'))
    h = hashlib.sha256()
    for p in paths:
        if os.path.isfile(p):
            h.update((os.path.basename(p) + '\n').encode())
            _hash_file(h, p)
    return f'{checker} {h.hexdigest()[:16]}'


def _work_env_key(env):
    return '\n'.join(f'{k}={v}' for k, v in sorted(env.items()) if k.startswith('TLAC_WORK_'))


def _model_spec_hash(jar_hash, libs_hash, specs):
    h = hashlib.sha256()
    h.update((jar_hash + '\n' + libs_hash + '\n').encode())
    if os.path.isdir(specs):
        for name in sorted(os.listdir(specs)):
            p = os.path.join(specs, name)
            if name.endswith('.tla') and os.path.isfile(p):
                h.update((name + '\n').encode())
                _hash_file(h, p)
    return h.hexdigest()[:16]


def _config_key(sh, m, backend, tla_lib, env, work_env, cfg_path):
    ch = hashlib.sha256()
    _hash_file(ch, cfg_path)
    parts = [sh, m, backend, tla_lib, *(env.get(v, '') for v in TLAC_KEY_VARS), work_env, ch.hexdigest()]
    return hashlib.sha256(('\n'.join(parts) + '\n').encode()).hexdigest()[:32]


def build_jobs(env=None):
    env = os.environ if env is None else env
    raw = env.get('TLAC_BUILD_JOBS', '')
    if raw:
        if not re.fullmatch(r'[0-9]+', raw) or int(raw) < 1:
            print(f'invalid TLAC_BUILD_JOBS: {raw}', file=sys.stderr)
            sys.exit(2)
        return int(raw)
    n = max(1, os.cpu_count() or 1)
    try:
        with open('/proc/meminfo') as f:
            for line in f:
                if line.startswith('MemAvailable:'):
                    m = int(line.split()[1]) // 1048576
                    return max(1, min(m, n))
    except OSError:
        pass
    return n


def _pick_line(text, c):
    lines = [ln for ln in text.splitlines() if ln.strip()]
    prefix = f'{c} |'
    for ln in reversed(lines):
        if ln.startswith(prefix):
            return ln
    return lines[-1] if lines else ''


def _format_line(c, m, raw):
    prefix = f'{c} |'
    if raw.startswith(prefix):
        return f'{c} ({m}) |' + raw[len(prefix):]
    return raw


def _copy_tlac_out(out_root, arg, c, out_dir):
    src = os.path.join(out_root, 'tlac', arg, c, f'{c}.out')
    if os.path.isfile(src):
        shutil.copyfile(src, os.path.join(out_dir, f'{c}.out'))


def run_tlc(model_dir, m, c, cap, out_dir, jar, env):
    specs = _specs_dir(model_dir)
    cfg = os.path.join(specs, f'{c}.cfg')
    os.makedirs(out_dir, exist_ok=True)
    tlas = []
    if os.path.isdir(specs):
        for name in sorted(os.listdir(specs)):
            if name.endswith('.tla') and not (name.startswith('MC_') and name != f'{m}.tla'):
                p = os.path.join(specs, name)
                if os.path.isfile(p):
                    tlas.append(p)
    libs = _lib_tla_files(ROOT)
    tla_lib = env.get('TLA_LIBRARY', '')
    kh = hashlib.sha256()
    kh.update(f'{m}\n{c}\n{tla_lib}\n'.encode())
    for p in (jar, *libs, *tlas, cfg):
        _hash_file(kh, p)
    k = kh.hexdigest()[:32]
    kf = os.path.join(out_dir, f'.tlc-{c}.key')
    lf = os.path.join(out_dir, f'.tlc-{c}.line')
    out_file = os.path.join(out_dir, f'{c}.out')
    if not env.get('FRESH') and os.path.isfile(kf) and os.path.isfile(lf) and os.path.isfile(out_file):
        with open(kf) as f:
            if f.read().strip() == k:
                with open(lf) as g:
                    return 0, g.read().strip()
    for p in (kf, lf, out_file):
        if os.path.exists(p):
            os.remove(p)
    pid = os.getpid()
    tmp_base = env.get('TMPDIR') or os.path.join(out_dir, 'tmp')
    jtmp = os.path.join(tmp_base, f'tlc-{c}-{pid}')
    metadir = os.path.join(out_dir, f'meta-{c}-{pid}')
    os.makedirs(jtmp, exist_ok=True)
    cmd = [
        'java', '-XX:+UseParallelGC',
        f'-Djava.io.tmpdir={jtmp}',
        f'-DTLA-Library={tla_lib}',
    ]
    if env.get('TLA_HEAP'):
        cmd.append(f'-Xmx{env["TLA_HEAP"]}')
    cmd += [
        '-cp', jar, 'tlc2.TLC', '-nowarning',
        '-workers', 'auto',
        '-metadir', metadir,
        '-config', f'{c}.cfg',
        f'{m}.tla',
    ]
    try:
        with open(out_file, 'w') as f:
            try:
                p = subprocess.run(cmd, cwd=specs, env=env, stdout=f, stderr=subprocess.STDOUT, timeout=cap)
                rc = p.returncode
            except subprocess.TimeoutExpired:
                rc = 124
    finally:
        shutil.rmtree(metadir, ignore_errors=True)
        shutil.rmtree(jtmp, ignore_errors=True)
    with open(out_file, errors='replace') as f:
        text = f.read()
    vm = TLC_VERDICT_RE.search(text)
    v = vm.group(0) if vm else ''
    states = re.findall(r'[0-9,]+ distinct states found', text)
    s = states[-1] if states else ''
    t = len(re.findall(r'^State [0-9]+:', text, re.M))
    if rc == 124:
        v = f'capped at {cap}s' + (f', {v}' if v else '')
    line = f'{c} | exit {rc} | {v or "?"} | {s or "?"} | trace {t} states'
    if rc == 0 and _distinct_states(s) != 0:
        with open(kf, 'w') as f:
            f.write(k + '\n')
        with open(lf, 'w') as f:
            f.write(line + '\n')
    return rc, line


def _run_tlac(tlac_sh, arg, m, c, cap, env, specs=None):
    cmd = [tlac_sh, arg, m, c] if cap is None else [tlac_sh, arg, m, c, str(cap)]
    if specs:
        env = dict(env, TLAC_SPECS=specs)
    p = subprocess.run(cmd, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    raw = _pick_line(p.stdout, c)
    if not raw:
        raw = f'{c} | exit {p.returncode} | ? | ? | trace 0 states'
    return p.returncode, raw


def _model_arg(name, mdir):
    rel = os.path.relpath(mdir, ROOT)
    if os.path.basename(os.path.dirname(mdir)) in ('components', 'models') or rel.startswith('..'):
        return name
    return rel


def check_tla_targets(tla_targets, configs, expected, record, cap):
    t_gen = time.monotonic()
    if len(tla_targets) > 1:
        _log(f'[check] generating configs for {len(tla_targets)} models...')
        workers = min(len(tla_targets), max(1, os.cpu_count() or 1))
        with concurrent.futures.ThreadPoolExecutor(max_workers=workers) as ex:
            futs = [ex.submit(generated, mdir) for _, mdir in tla_targets]
            gen_list = [f.result() for f in futs]
    else:
        gen_list = [generated(mdir) for _, mdir in tla_targets]

    plans = []
    any_run = False
    for (name, mdir), have in zip(tla_targets, gen_list):
        rows = {c: v for (m, c), v in expected.items() if m == name}
        failures = [f'{name} {c}: not generated' for c in configs if c not in have]
        selected = [c for c in configs if c in have] if configs else have
        if not configs:
            if record:
                for c in set(rows) - set(have):
                    del expected[(name, c)]
                    del rows[c]
            else:
                failures += [f'{name} {c}: expected but not generated' for c in sorted(set(rows) - set(have))]
        run = [c for c in selected if configs or rows.get(c, ('',))[0] != 'skip']
        skipped = len(selected) - len(run)
        if run:
            any_run = True
        plans.append({
            'name': name,
            'mdir': mdir,
            'arg': _model_arg(name, mdir),
            'rows': rows,
            'failures': failures,
            'selected': selected,
            'run': run,
            'skipped': skipped,
            'entries': [],
            'out_dir': '',
        })

    checker = os.environ.get('CHECKER') or 'auto'
    jar = ''
    out_root = ''
    child_env = {}
    tlac_sh = os.path.join(ROOT, 'tools', 'tlac', 'tlac.sh')
    uncached = []
    build_results = {}

    if any_run:
        jar = os.environ.get('TLA2TOOLS') or os.path.join(ROOT, 'tools', 'tla2tools.jar')
        if not os.path.isfile(jar):
            print(f'no {jar}: run tools/tlac/fetch-tlc.sh {jar} or set TLA2TOOLS', file=sys.stderr)
            sys.exit(2)
        tla_lib = repo.tla_library(ROOT)
        out_root = os.path.realpath(os.environ.get('TLA_OUT') or os.path.join(ROOT, 'out'))
        child_env = dict(os.environ, TLA_LIBRARY=tla_lib, TLA2TOOLS=jar, TLA_OUT=out_root)
        fresh = bool(os.environ.get('FRESH'))
        lib_mods = tlcmod.load_lib_mods(ROOT)
        jh = hashlib.sha256()
        _hash_file(jh, jar)
        jar_hash = jh.hexdigest()
        lh = hashlib.sha256()
        for p in _lib_tla_files(ROOT):
            lh.update((os.path.relpath(p, ROOT) + '\n').encode())
            _hash_file(lh, p)
        libs_hash = lh.hexdigest()
        backend = _backend_key(ROOT, checker)
        work_env = _work_env_key(child_env)

        cached_count = 0
        for plan in plans:
            if not plan['run']:
                continue
            specs = _specs_dir(plan['mdir'])
            out_dir = os.path.join(out_root, plan['arg'])
            keys_dir = os.path.join(out_dir, '.keys')
            os.makedirs(keys_dir, exist_ok=True)
            plan['out_dir'] = out_dir
            spec_mods = tlcmod.load_spec_mods(specs)
            meta = cfgmeta.read(specs)
            sh = _model_spec_hash(jar_hash, libs_hash, specs)
            for c in plan['run']:
                cfg_path = os.path.join(specs, f'{c}.cfg')
                mods = tlcmod.pick(specs, cfg_path, lib_mods=lib_mods, spec_mods=spec_mods, meta=meta)
                if len(mods) != 1:
                    plan['entries'].append(('line', c, f'{c} | no unique module ({" ".join(mods) or "none"})'))
                    continue
                m = mods[0]
                if _cfg_has_symmetry_and_properties(cfg_path):
                    plan['entries'].append((
                        'line',
                        c,
                        f'{c} ({m}) | exit 4 | Error: SYMMETRY with PROPERTIES is unsound in TLC and refused by tlac | ? | trace 0 states',
                    ))
                    continue
                h = _config_key(sh, m, backend, tla_lib, child_env, work_env, cfg_path)
                kf = os.path.join(keys_dir, f'{c}.key')
                lf = os.path.join(keys_dir, f'{c}.line')
                if not fresh and os.path.isfile(kf) and os.path.isfile(lf) and os.path.getsize(lf) > 0:
                    with open(kf) as f:
                        if f.read().strip() == h:
                            with open(lf) as g:
                                plan['entries'].append(('line', c, f'{g.read().strip()} | unchanged'))
                            cached_count += 1
                            continue
                if os.path.exists(kf):
                    os.remove(kf)
                job_id = len(uncached)
                job = {
                    'id': job_id,
                    'arg': plan['arg'],
                    'mdir': plan['mdir'],
                    'specs': specs,
                    'out_dir': out_dir,
                    'keys_dir': keys_dir,
                    'c': c,
                    'm': m,
                    'h': h,
                }
                uncached.append(job)
                plan['entries'].append(('job', c, job))

        if len(tla_targets) > 1 or uncached:
            label = f'{len(tla_targets)} models' if len(tla_targets) > 1 else tla_targets[0][0]
            _log(f'[check] {label}: {len(uncached)} to run, {cached_count} cached ({time.monotonic() - t_gen:.1f}s)')

        if checker != 'tlc' and uncached:
            j = build_jobs(child_env)
            if len(uncached) >= 2:
                build_env = dict(child_env, TLAC_BUILD_ONLY='1', TLAC_SKIP_GC='1')
                build_env.pop('TLAC_RUN_ONLY', None)
                build_env.setdefault('TLAC_CC_JOBS', '1')
                workers = min(j, len(uncached))
                total_builds = len(uncached)
                t_build = time.monotonic()
                _log(f'[build] building {total_builds} configs ({workers} jobs)...')

                def _timed_build(job):
                    t0 = time.monotonic()
                    rc, raw = _run_tlac(tlac_sh, job['arg'], job['m'], job['c'], None, build_env, job['specs'])
                    return rc, raw, time.monotonic() - t0

                with concurrent.futures.ThreadPoolExecutor(max_workers=workers) as ex:
                    futs = {ex.submit(_timed_build, job): job for job in uncached}
                    for done, fut in enumerate(concurrent.futures.as_completed(futs), 1):
                        job = futs[fut]
                        rc, raw, dt = fut.result()
                        build_results[job['id']] = (rc, raw)
                        st = 'ok' if rc == 0 else f'exit {rc}'
                        _log(f'[build {done}/{total_builds}] {job["arg"]} {job["c"]}: {st} ({dt:.1f}s)')
                _log(f'[build] {total_builds}/{total_builds} done in {time.monotonic() - t_build:.1f}s')

    run_env = dict(child_env, TLAC_RUN_ONLY='1')
    run_env.pop('TLAC_BUILD_ONLY', None)
    run_env.pop('TLAC_SKIP_GC', None)
    direct_env = dict(child_env)
    direct_env.pop('TLAC_BUILD_ONLY', None)
    direct_env.pop('TLAC_RUN_ONLY', None)
    direct_env.pop('TLAC_SKIP_GC', None)

    total_ok = 0
    total_skipped = 0
    all_failures = []
    run_done = 0
    run_total = len(uncached)

    for plan in plans:
        name = plan['name']
        mdir = plan['mdir']
        rows = plan['rows']
        failures = plan['failures']
        selected = plan['selected']
        run = plan['run']
        skipped = plan['skipped']
        sum_lines = []
        phrase = shows(mdir, rows)
        ok = 0

        for line in failures:
            _print_fail(line)
        for c in selected:
            if c not in run:
                print(f'{name} {c}: {phrase(c)}', flush=True)

        for kind, c, payload in plan['entries']:
            dt = None
            if kind == 'line':
                line = payload
            else:
                job = payload
                m = job['m']
                run_done += 1
                _log(f'[run {run_done}/{run_total}] {name} {c} ...')
                t_job = time.monotonic()
                if checker == 'tlc':
                    _, raw = run_tlc(job['mdir'], m, c, cap, job['out_dir'], jar, direct_env)
                elif job['id'] in build_results:
                    b_rc, b_raw = build_results[job['id']]
                    if b_rc == 0:
                        rc, raw = _run_tlac(tlac_sh, job['arg'], m, c, cap, run_env, job['specs'])
                        if rc == 4 and checker != 'tlac':
                            if 'SYMMETRY with temporal properties' in raw:
                                raw = f'{c} | exit 4 | Error: SYMMETRY with temporal properties is unsound in TLC | ? | trace 0 states'
                            else:
                                _, raw = run_tlc(job['mdir'], m, c, cap, job['out_dir'], jar, direct_env)
                        else:
                            _copy_tlac_out(out_root, job['arg'], c, job['out_dir'])
                    elif b_rc == 4 and checker != 'tlac':
                        if 'SYMMETRY with temporal properties' in b_raw:
                            raw = f'{c} | exit 4 | Error: SYMMETRY with temporal properties is unsound in TLC | ? | trace 0 states'
                        else:
                            _, raw = run_tlc(job['mdir'], m, c, cap, job['out_dir'], jar, direct_env)
                    else:
                        raw = b_raw
                else:
                    rc, raw = _run_tlac(tlac_sh, job['arg'], m, c, cap, direct_env, job['specs'])
                    if rc == 4 and checker != 'tlac':
                        if 'SYMMETRY with temporal properties' in raw:
                            raw = f'{c} | exit 4 | Error: SYMMETRY with temporal properties is unsound in TLC | ? | trace 0 states'
                        else:
                            _, raw = run_tlc(job['mdir'], m, c, cap, job['out_dir'], jar, direct_env)
                    else:
                        _copy_tlac_out(out_root, job['arg'], c, job['out_dir'])
                dt = time.monotonic() - t_job
                line = _format_line(c, m, raw)
                if _is_cacheable(line):
                    with open(os.path.join(job['keys_dir'], f'{c}.line'), 'w') as f:
                        f.write(line + '\n')
                    with open(os.path.join(job['keys_dir'], f'{c}.key'), 'w') as f:
                        f.write(job['h'] + '\n')
            sum_lines.append(line)

            got = parse_lines(line).get(c, ('error', 'no result'))
            if record:
                if got[0] in ('capped', 'error'):
                    msg = f'{name} {c}: {got[0]} {got[1]}'.rstrip()
                    failures.append(msg)
                    _print_fail(msg)
                else:
                    expected[(name, c)] = got
                    ok += 1
                    if dt is not None:
                        _log(f'[run {run_done}/{run_total}] {name} {c}: {cfgmeta.happened(*got)} ({dt:.1f}s)')
            elif rows.get(c, ('',))[0] == 'skip':
                print(f'{name} {c}: {cfgmeta.happened(*got)} ({phrase(c)})', flush=True)
                skipped += 1
                if dt is not None:
                    _log(f'[run {run_done}/{run_total}] {name} {c}: done ({dt:.1f}s)')
            elif c not in rows:
                msg = f'{name} {c}: no expectation, got {got[0]} {got[1]}'.rstrip()
                failures.append(msg)
                _print_fail(msg)
                if dt is not None:
                    _log(f'[run {run_done}/{run_total}] {name} {c}: FAIL ({dt:.1f}s)')
            elif got != rows[c]:
                msg = f'{name} {c}: UNEXPECTED: {cfgmeta.happened(*got)} (expected {phrase(c)})'
                failures.append(msg)
                _print_fail(msg)
                if dt is not None:
                    _log(f'[run {run_done}/{run_total}] {name} {c}: FAIL ({dt:.1f}s)')
            else:
                print(f'{name} {c}: ok: {phrase(c)}', flush=True)
                ok += 1
                if dt is not None:
                    _log(f'[run {run_done}/{run_total}] {name} {c}: ok ({dt:.1f}s)')

        if run:
            with open(os.path.join(plan['out_dir'], 'check-all.txt'), 'w') as f:
                f.write('\n'.join(sum_lines) + ('\n' if sum_lines else ''))

        total_ok += ok
        total_skipped += skipped
        all_failures += failures

    return total_ok, total_skipped, all_failures


def check_lean(name, path):
    p = subprocess.run(['lake', 'build'], cwd=path, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    if p.returncode:
        tail = p.stdout.strip().splitlines()[-1:] or ['']
        return 0, [f'{name} (lean): exit {p.returncode}: {tail[0]}']
    sorry_lines = [ln.strip() for ln in p.stdout.splitlines() if SORRY_RE.search(ln)]
    if sorry_lines:
        return 0, [f'{name} (lean): sorry found: {sorry_lines[0]}']
    return 1, []


def main(argv=None):
    ap = argparse.ArgumentParser(prog='check')
    ap.add_argument('--record', action='store_true')
    ap.add_argument('--list', action='store_true')
    ap.add_argument('--dirs', action='store_true')
    ap.add_argument('--list-configs', action='store_true')
    ap.add_argument('--link', action='store_true')
    ap.add_argument('--expected', default=None)
    ap.add_argument('name', nargs='?')
    ap.add_argument('configs', nargs='*')
    args = ap.parse_args(argv)
    cap = int(os.environ.get('CHECK_CAP', '300'))
    found = targets()
    if args.list and not args.name:
        for kind, name, _, base in found:
            print(f'{name:24} {kind:8} {os.path.relpath(base, ROOT)}')
        return
    if args.name:
        found = [t for t in found if t[1] == args.name or os.path.relpath(t[3], ROOT) == args.name.rstrip('/')]
        if not found:
            cand = os.path.abspath(args.name.rstrip('/'))
            if os.path.isdir(cand) and os.path.isfile(os.path.join(cand, 'cfgs.py')):
                found = [('tla', os.path.basename(cand), cand, cand)]
            else:
                sys.exit(f'unknown name: {args.name} (see just models)')
    if args.dirs:
        counts = collections.Counter(n for n, _ in {(t[1], t[3]) for t in targets()})
        for base in dict.fromkeys(os.path.relpath(t[3], ROOT) for t in found):
            name = os.path.basename(base)
            tree = os.path.dirname(base)
            print(name if counts[name] == 1 and tree in ('components', 'models', 'lean') else base, base)
        return
    if args.list_configs or args.list:
        if not args.name:
            return
        names = {}
        expected = read_expected(args.expected)
        for kind, name, path, base in found:
            specs_dir = _specs_dir(base)
            rows = cfgmeta.link_rows(specs_dir)
            if args.link and rows:
                meta = cfgmeta.read(specs_dir)
                for c, r in rows.items():
                    d = meta.get(c) or dict(kind='link' if any(k == 'link' for k, _ in r) else 'cal', mut=','.join(m for _, ms in r for m in ms))
                    names.setdefault(c, cfgmeta.shows(d, 'pass'))
            elif not args.link and kind == 'tla':
                cfgs = list_tla_configs(path)
                phrase = shows(path, {c: v for (m, c), v in expected.items() if m == name})
                for c in cfgs:
                    names.setdefault(c, phrase(c))
        w = max(map(len, names), default=0)
        if args.list and names:
            print(f'{"CONFIG":<{w}}  SHOWS')
        for c, p in names.items():
            print(f'{c:<{w}}  {p}')
        return
    if args.configs or args.record:
        found = [t for t in found if t[0] == 'tla']
        if not found:
            sys.exit(f'{args.name.rstrip("/")} has no TLA+ model' if args.name else 'no TLA+ models found')
    expected = read_expected(args.expected)
    ok = skipped = 0
    failures = []
    if not args.name:
        tla_names = {t[1] for t in found if t[0] == 'tla'}
        stale_models = sorted({m for m, _ in expected} - tla_names)
        if args.record:
            for key in [k for k in expected if k[0] in stale_models]:
                del expected[key]
        else:
            for m in stale_models:
                line = f'{m}: expected but model not found'
                failures.append(line)
                _print_fail(line)
    tla_targets = [(name, path) for kind, name, path, _ in found if kind == 'tla']
    if tla_targets:
        k, s, f = check_tla_targets(tla_targets, args.configs, expected, args.record, cap)
        ok += k
        skipped += s
        failures += f
    lean_targets = [(name, path) for kind, name, path, _ in found if kind == 'lean']
    for idx, (name, path) in enumerate(lean_targets, 1):
        _log(f'[lean {idx}/{len(lean_targets)}] {name} ...')
        t_lean = time.monotonic()
        k, f = check_lean(name, path)
        _log(f'[lean {idx}/{len(lean_targets)}] {name}: {"ok" if not f else "FAIL"} ({time.monotonic() - t_lean:.1f}s)')
        ok += k
        failures += f
        for line in f:
            _print_fail(line)
    if args.record:
        write_expected(expected, args.expected)
    print(f'{ok} ok, {len(failures)} failed, {skipped} skipped')
    sys.exit(1 if failures else 0)


if __name__ == '__main__':
    main()

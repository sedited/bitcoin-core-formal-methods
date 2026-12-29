#!/usr/bin/env python3
import argparse
import concurrent.futures
import glob
import hashlib
import json
import os
import re
import shlex
import shutil
import stat
import subprocess
import sys
import tempfile
import time

TOOLS_DIR = os.path.dirname(os.path.realpath(__file__))
if TOOLS_DIR not in sys.path:
    sys.path.insert(0, TOOLS_DIR)

import mutate
import repo

BRANCH_KINDS = (4, 6)
CODE_REGION_KIND = 0


def parse_scope_file(scope_path):
    return repo.parse_scope_map(scope_path)


def parse_configs_txt(model_dir, include_cal=False):
    return repo.parse_link_configs(model_dir, include_cal=include_cal)


def detect_tool(name, env_var=None):
    if env_var and os.environ.get(env_var):
        return os.environ[env_var]
    found = shutil.which(name)
    if found:
        return found
    cxx = os.environ.get('CXX', '')
    if cxx:
        cand = os.path.join(os.path.dirname(os.path.realpath(cxx)), name)
        if os.path.isfile(cand) and os.access(cand, os.X_OK):
            return cand
    raise RuntimeError(f'required tool not found on PATH: {name}')


_NODE_SUBSYSTEM_SRCS = frozenset({
    'validation.cpp',
    'net.cpp',
    'net_processing.cpp',
    'txmempool.cpp',
    'blockencodings.cpp',
    'addrman.cpp',
    'banman.cpp',
    'addrdb.cpp',
    'httpserver.cpp',
    'httprpc.cpp',
    'init.cpp',
    'headerssync.cpp',
    'txrequest.cpp',
    'txdb.cpp',
    'coins.cpp',
    'txgraph.cpp',
    'validationinterface.cpp',
    'scheduler.cpp',
    'torcontrol.cpp',
    'rest.cpp',
})


_TLAC_NODE_BASE_STATIC_LIBS = frozenset({
    'libbitcoin_node.a',
    'libbitcoin_common.a',
    'libbitcoin_consensus.a',
    'libminisketch.a',
    'libleveldb.a',
    'libcrc32c.a',
    'libbitcoin_util.a',
    'libbitcoin_crypto.a',
    'libbitcoin_clientversion.a',
    'libsecp256k1.a',
    'libunivalue.a',
})


def detect_linked_static_libs(build_sh_path):
    if not build_sh_path or not os.path.isfile(build_sh_path):
        return set()
    with open(build_sh_path, encoding='utf-8', errors='replace') as f:
        txt = f.read()
    libs = set(re.findall(r'\b(lib[A-Za-z0-9_]+\.a)\b', txt))
    active_txt = '\n'.join(line.split('#', 1)[0] for line in txt.splitlines())
    for m in re.finditer(r'\btlac_use_node_libs\b([^\n;#|&]*)', active_txt):
        args = m.group(1).split()
        libs.update(_TLAC_NODE_BASE_STATIC_LIBS)
        if '--no-test-util' not in args:
            libs.add('libtest_util.a')
    if re.search(r'\btlac_ensure_wallet_lib\b', active_txt):
        libs.add('libbitcoin_wallet.a')
    return libs


def _src_compatible_with_libs(rel_src, linked_libs):
    if not linked_libs:
        return True
    if rel_src.startswith('wallet/') and rel_src != 'wallet/coinselection.cpp':
        return 'libbitcoin_wallet.a' in linked_libs
    if rel_src.startswith('zmq/'):
        return 'libbitcoin_zmq.a' in linked_libs
    if rel_src.startswith('ipc/'):
        return 'libbitcoin_ipc.a' in linked_libs or 'libmultiprocess.a' in linked_libs
    if rel_src.startswith(('node/', 'index/', 'rpc/')) or rel_src in _NODE_SUBSYSTEM_SRCS:
        return 'libbitcoin_node.a' in linked_libs
    return True


def resolve_extra_srcs(scope_files, core_src, model_dir, hdr_deps=None, build_sh=None):
    bsh = build_sh or (os.path.join(model_dir, 'link', 'fuzz_tlac_build.sh') if model_dir else '')
    linked_libs = detect_linked_static_libs(bsh)
    bsh_cpps = []
    if bsh and os.path.isfile(bsh):
        with open(bsh, encoding='utf-8', errors='replace') as f:
            btxt = f.read()
        seen_b = set()
        for m in re.finditer(r'([A-Za-z0-9_./-]+\.(?:cpp|cc|cxx|c))\b', btxt):
            rel = m.group(1).replace('\\', '/')
            if rel not in seen_b and os.path.isfile(os.path.join(core_src, rel)):
                seen_b.add(rel)
                bsh_cpps.append(rel)

    srcs = set()
    hdr_map = hdr_deps or {}
    inc_cache = {}
    for rel_file in sorted(scope_files.keys()):
        full = os.path.join(core_src, rel_file)
        if not os.path.isfile(full):
            continue
        if rel_file.endswith(mutate.CPP_SRC_EXTS):
            if _src_compatible_with_libs(rel_file, linked_libs):
                srcs.add(rel_file)
        else:
            companions = [
                cand
                for cand in mutate.companion_cpp_candidates(rel_file, core_src)
                if _src_compatible_with_libs(cand, linked_libs)
            ]
            if companions:
                srcs.update(companions)
                for dep in hdr_map.get(rel_file, []):
                    if (
                        dep in scope_files
                        and os.path.isfile(os.path.join(core_src, dep))
                        and _src_compatible_with_libs(dep, linked_libs)
                    ):
                        srcs.add(dep)
            else:
                added = False
                for dep in hdr_map.get(rel_file, []):
                    if (
                        os.path.isfile(os.path.join(core_src, dep))
                        and _src_compatible_with_libs(dep, linked_libs)
                    ):
                        srcs.add(dep)
                        added = True
                if not added:
                    for cand in bsh_cpps:
                        if (
                            _src_compatible_with_libs(cand, linked_libs)
                            and mutate.file_includes_header(cand, rel_file, core_src, inc_cache)
                        ):
                            srcs.add(cand)
    return sorted(srcs)


def resolve_lean_fuzz_runs(model_dir, cfg_list=None):
    txt_rows = parse_configs_txt(model_dir, include_cal=False)
    spec_modes = tuple(ev['FUZZ_MODE'] for _, ev in txt_rows if ev.get('FUZZ_MODE'))
    all_runs = []
    if spec_modes:
        for idx, (name, extra_env) in enumerate(txt_rows):
            fm = extra_env.get('FUZZ_MODE', '')
            all_runs.append((name, dict(extra_env), spec_modes.index(fm) if fm in spec_modes else idx))
    elif len(txt_rows) == 1:
        name, extra_env = txt_rows[0]
        all_runs.append((name, dict(extra_env), 0))
    else:
        all_runs.append(('all', {}, None))

    if not cfg_list:
        return all_runs

    by_name = {name: (name, extra_env, m_idx) for name, extra_env, m_idx in all_runs}
    by_mode = {}
    for name, extra_env, m_idx in all_runs:
        fm = extra_env.get('FUZZ_MODE', '')
        if fm and fm not in by_mode:
            by_mode[fm] = (name, extra_env, m_idx)

    selected = []
    seen = set()
    for c in cfg_list:
        hit = by_name.get(c) or by_mode.get(c)
        if hit is not None:
            key = hit[0]
            if key not in seen:
                seen.add(key)
                selected.append((hit[0], dict(hit[1]), hit[2]))
        else:
            if c not in seen:
                seen.add(c)
                m_idx = spec_modes.index(c) if c in spec_modes else None
                selected.append((c, {'FUZZ_MODE': c}, m_idx))
    return selected


def discover_cov_models(root, backend='all'):
    entries = []
    seen_tlac = set()
    for base in ('components', 'models'):
        bdir = os.path.join(root, base)
        if not os.path.isdir(bdir):
            continue
        for name in sorted(os.listdir(bdir)):
            if name in seen_tlac:
                continue
            mdir = os.path.join(bdir, name)
            scope_path = os.path.join(mdir, 'scope')
            if not os.path.isfile(scope_path):
                continue
            if not os.path.isfile(os.path.join(mdir, 'link', 'fuzz_tlac_build.sh')):
                continue
            if (
                backend != 'fuzz_tlac'
                and mutate.lean_fuzz_info(root, name)
                and not parse_scope_file(scope_path)
            ):
                continue
            if backend in ('all', 'auto', 'fuzz_tlac'):
                seen_tlac.add(name)
                entries.append((name, 'fuzz_tlac', f'{base}/{name}'))
    if backend in ('all', 'auto', 'fuzz_lean'):
        for pkg in sorted(os.listdir(os.path.join(root, 'lean'))):
            rel_dir = f'lean/{pkg}'
            if not mutate.lean_fuzz_info(root, pkg) or not os.path.isfile(os.path.join(root, rel_dir, 'scope')):
                continue
            label = f'lean/{pkg}' if pkg in seen_tlac else pkg
            entries.append((label, 'fuzz_lean', rel_dir))
    return sorted(entries)


def select_cov_backend(root, model, backend='auto'):
    if backend not in ('auto', *BACKENDS.keys()):
        raise ValueError(f'unsupported backend: {backend}')
    if model.startswith('lean/'):
        sub = model.split('/', 1)[1]
        if backend in ('auto', 'fuzz_lean') and mutate.lean_fuzz_info(root, sub):
            return ('fuzz_lean', sub, os.path.join(root, 'lean', sub))
        raise ValueError(f'unsupported model for coverage ({backend}): {model}')
    if model.startswith(('components/', 'models/')):
        if backend == 'fuzz_lean':
            raise ValueError(f'unsupported model for coverage ({backend}): {model}')
        tdir = os.path.join(root, model)
        if os.path.isfile(os.path.join(tdir, 'link', 'fuzz_tlac_build.sh')):
            return ('fuzz_tlac', model.split('/', 1)[1], tdir)
        raise ValueError(f'unsupported model for coverage ({backend}): {model}')
    if backend == 'fuzz_lean':
        pkg = 'pow_arith' if model == 'pow' else model
        if mutate.lean_fuzz_info(root, pkg):
            return ('fuzz_lean', pkg, os.path.join(root, 'lean', pkg))
        raise ValueError(f'unsupported model for coverage ({backend}): {model}')
    model_dir = repo.model_dir(model, root)
    if backend == 'fuzz_tlac':
        if os.path.isfile(os.path.join(model_dir, 'link', 'fuzz_tlac_build.sh')):
            return ('fuzz_tlac', model, model_dir)
        raise ValueError(f'unsupported model for coverage ({backend}): {model}')
    if mutate.lean_fuzz_info(root, model):
        tla_scope = os.path.join(model_dir, 'scope')
        if (
            os.path.isfile(os.path.join(model_dir, 'link', 'fuzz_tlac_build.sh'))
            and os.path.isfile(tla_scope)
            and parse_scope_file(tla_scope)
        ):
            return ('fuzz_tlac', model, model_dir)
        return ('fuzz_lean', model, os.path.join(root, 'lean', model))
    if os.path.isfile(os.path.join(model_dir, 'link', 'fuzz_tlac_build.sh')):
        return ('fuzz_tlac', model, model_dir)
    raise ValueError(f'unsupported model for coverage ({backend}): {model}')


def compute_lines_from_segments(segments):
    if not segments:
        return {}
    by_line = {}
    max_line = 0
    for seg in segments:
        ln = int(seg[0])
        if ln > max_line:
            max_line = ln
        by_line.setdefault(ln, []).append(seg)
    wrapped = None
    line_stats = {}
    for ln in range(1, max_line + 1):
        segs = by_line.get(ln, [])
        entries = [s for s in segs if s[3] and s[4]]
        starts_skipped = bool(segs and not segs[0][3] and segs[0][4])
        has_wrapped = wrapped is not None and bool(wrapped[3]) and not bool(wrapped[5])
        mapped = (not starts_skipped and has_wrapped) or bool(entries)
        if mapped:
            count = int(wrapped[2]) if (has_wrapped and not starts_skipped) else 0
            for s in entries:
                sc = int(s[2])
                if sc > count:
                    count = sc
            line_stats[ln] = count
        if segs:
            wrapped = segs[-1]
    return line_stats


def _pct(covered, total):
    if total <= 0:
        return 0.0
    return round(100.0 * covered / total, 2)


def _match_fn_for_line(ranges, line_no):
    best = None
    best_span = None
    for start_ln, end_ln, fn_name in ranges:
        if start_ln <= line_no <= end_ln:
            span = end_ln - start_ln
            if best_span is None or span < best_span:
                best = fn_name
                best_span = span
    return best


def analyze_llvm_cov_export(cov_data, scope_files, core_src):
    core_real = os.path.realpath(core_src)
    path_to_rel = {}
    file_lines_text = {}
    file_ranges = {}
    fn_bounds = {}

    for rel_file, scoped_fns in sorted(scope_files.items()):
        norm_rel = rel_file.replace('\\', '/')
        full_path = os.path.join(core_real, norm_rel)
        real_path = os.path.realpath(full_path)
        path_to_rel[real_path] = norm_rel
        path_to_rel[os.path.normpath(full_path)] = norm_rel
        if os.path.isfile(full_path):
            with open(full_path, encoding='utf-8', errors='replace') as sf:
                text = sf.read()
            lines = text.splitlines()
            file_lines_text[norm_rel] = lines
            if scoped_fns is None:
                ranges = [(1, max(1, len(lines)), '*')]
            else:
                ranges = mutate.find_scoped_fn_ranges(text, scoped_fns)
            file_ranges[norm_rel] = ranges
            for s_ln, e_ln, fn_name in ranges:
                key = (norm_rel, fn_name)
                if key not in fn_bounds:
                    fn_bounds[key] = [s_ln, e_ln]
                else:
                    fn_bounds[key][0] = min(fn_bounds[key][0], s_ln)
                    fn_bounds[key][1] = max(fn_bounds[key][1], e_ln)
            if scoped_fns is not None:
                for fn_name in sorted(scoped_fns):
                    key = (norm_rel, fn_name)
                    if key not in fn_bounds:
                        fn_bounds[key] = [0, 0]
        else:
            file_lines_text[norm_rel] = []
            file_ranges[norm_rel] = []
            if scoped_fns is None:
                fn_bounds[(norm_rel, '*')] = [0, 0]
            else:
                for fn_name in sorted(scoped_fns):
                    fn_bounds[(norm_rel, fn_name)] = [0, 0]

    def resolve_rel(raw_filename):
        if not raw_filename:
            return None
        rp = os.path.realpath(raw_filename)
        if rp in path_to_rel:
            return path_to_rel[rp]
        np = os.path.normpath(raw_filename)
        if np in path_to_rel:
            return path_to_rel[np]
        try:
            rel = os.path.relpath(rp, core_real).replace('\\', '/')
        except ValueError:
            return None
        if rel in file_ranges:
            return rel
        return None

    branches_by_file = {}
    regions_by_file = {}
    lines_by_file = {}

    for entry in cov_data.get('data', []):
        for fobj in entry.get('files', []):
            rel = resolve_rel(fobj.get('filename', ''))
            if rel is None:
                continue
            bmap = branches_by_file.setdefault(rel, {})
            for b in fobj.get('branches', []):
                if len(b) < 9:
                    continue
                ls, cs, le, ce, t_cnt, f_cnt, file_id, _, kind = b[:9]
                if file_id != 0 or kind not in BRANCH_KINDS:
                    continue
                bkey = (int(ls), int(cs), int(le), int(ce))
                prev_t, prev_f = bmap.get(bkey, (0, 0))
                bmap[bkey] = (prev_t + int(t_cnt), prev_f + int(f_cnt))

            lmap = lines_by_file.setdefault(rel, {})
            seg_lines = compute_lines_from_segments(fobj.get('segments', []))
            for ln, cnt in seg_lines.items():
                if cnt > lmap.get(ln, -1):
                    lmap[ln] = cnt

        for fnobj in entry.get('functions', []):
            fnames = fnobj.get('filenames', [])
            if not fnames:
                continue
            rel = resolve_rel(fnames[0])
            if rel is None:
                continue
            rmap = regions_by_file.setdefault(rel, {})
            for reg in fnobj.get('regions', []):
                if len(reg) < 8:
                    continue
                ls, cs, le, ce, cnt, file_id, _, kind = reg[:8]
                if file_id != 0 or kind != CODE_REGION_KIND:
                    continue
                rkey = (int(ls), int(cs), int(le), int(ce))
                if int(cnt) > rmap.get(rkey, -1):
                    rmap[rkey] = int(cnt)
            if rel not in branches_by_file or not branches_by_file[rel]:
                bmap = branches_by_file.setdefault(rel, {})
                for b in fnobj.get('branches', []):
                    if len(b) < 9:
                        continue
                    ls, cs, le, ce, t_cnt, f_cnt, file_id, _, kind = b[:9]
                    if file_id != 0 or kind not in BRANCH_KINDS:
                        continue
                    bkey = (int(ls), int(cs), int(le), int(ce))
                    prev_t, prev_f = bmap.get(bkey, (0, 0))
                    bmap[bkey] = (prev_t + int(t_cnt), prev_f + int(f_cnt))

    fn_stats = {}
    for (rel, fn_name), (s_ln, e_ln) in fn_bounds.items():
        fn_stats[(rel, fn_name)] = {
            'file': rel,
            'fn': fn_name,
            'start_line': s_ln,
            'end_line': e_ln,
            'branches_total': 0,
            'branches_covered': 0,
            'regions_total': 0,
            'regions_covered': 0,
            'lines_total': 0,
            'lines_covered': 0,
        }

    uncovered_branches = []

    for rel, ranges in sorted(file_ranges.items()):
        if not ranges:
            continue
        src_lines = file_lines_text.get(rel, [])
        for (ls, cs, le, ce), (t_cnt, f_cnt) in sorted(branches_by_file.get(rel, {}).items()):
            fn_name = _match_fn_for_line(ranges, ls)
            if fn_name is None:
                continue
            st = fn_stats[(rel, fn_name)]
            st['branches_total'] += 2
            cov = (1 if t_cnt > 0 else 0) + (1 if f_cnt > 0 else 0)
            st['branches_covered'] += cov
            if cov < 2:
                if t_cnt == 0 and f_cnt == 0:
                    side = 'both'
                elif t_cnt == 0:
                    side = 'true'
                else:
                    side = 'false'
                if 1 <= ls <= len(src_lines):
                    raw_line = src_lines[ls - 1]
                    if ls == le and 1 <= cs <= len(raw_line) and cs < ce <= len(raw_line) + 1:
                        snippet = raw_line[cs - 1:ce - 1].strip()
                        code_line = snippet if len(snippet) >= 2 else raw_line.strip()
                    else:
                        code_line = raw_line.strip()
                else:
                    code_line = ''
                uncovered_branches.append({
                    'file': rel,
                    'fn': fn_name,
                    'line': ls,
                    'col': cs,
                    'side': side,
                    'code': code_line,
                })

        for (ls, cs, le, ce), cnt in sorted(regions_by_file.get(rel, {}).items()):
            fn_name = _match_fn_for_line(ranges, ls)
            if fn_name is None:
                continue
            st = fn_stats[(rel, fn_name)]
            st['regions_total'] += 1
            if cnt > 0:
                st['regions_covered'] += 1

        for ln, cnt in sorted(lines_by_file.get(rel, {}).items()):
            fn_name = _match_fn_for_line(ranges, ln)
            if fn_name is None:
                continue
            st = fn_stats[(rel, fn_name)]
            st['lines_total'] += 1
            if cnt > 0:
                st['lines_covered'] += 1

    functions_out = []
    tot_bt = 0
    tot_bc = 0
    tot_rt = 0
    tot_rc = 0
    tot_lt = 0
    tot_lc = 0

    for st in sorted(fn_stats.values(), key=lambda x: (x['file'], x['start_line'], x['fn'])):
        st['branch_pct'] = _pct(st['branches_covered'], st['branches_total'])
        functions_out.append(st)
        tot_bt += st['branches_total']
        tot_bc += st['branches_covered']
        tot_rt += st['regions_total']
        tot_rc += st['regions_covered']
        tot_lt += st['lines_total']
        tot_lc += st['lines_covered']

    uncovered_branches.sort(key=lambda x: (x['file'], x['line'], x['col'], x['fn']))

    return {
        'branches_total': tot_bt,
        'branches_covered': tot_bc,
        'branch_pct': _pct(tot_bc, tot_bt),
        'regions_total': tot_rt,
        'regions_covered': tot_rc,
        'region_pct': _pct(tot_rc, tot_rt),
        'lines_total': tot_lt,
        'lines_covered': tot_lc,
        'line_pct': _pct(tot_lc, tot_lt),
        'functions': functions_out,
        'uncovered_branches': uncovered_branches,
    }


def merge_and_export_llvm_cov(binaries, profraws, scoped_abs_files, profdata_path, llvm_profdata=None, llvm_cov=None):
    if not binaries:
        raise RuntimeError('no instrumented binaries produced')
    if not profraws:
        raise RuntimeError('no .profraw profile files produced')
    profdata_bin = llvm_profdata or detect_tool('llvm-profdata', 'LLVM_PROFDATA')
    cov_bin = llvm_cov or detect_tool('llvm-cov', 'LLVM_COV')

    os.makedirs(os.path.dirname(os.path.realpath(profdata_path)), exist_ok=True)
    merge_cmd = [profdata_bin, 'merge', '-sparse', *sorted(profraws), '-o', profdata_path]
    mr = subprocess.run(merge_cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
    if mr.returncode != 0:
        raise RuntimeError(f'llvm-profdata merge failed (rc={mr.returncode}):\n{mr.stderr[-1200:]}')

    export_cmd = [cov_bin, 'export', '--format=text', binaries[0]]
    for b in binaries[1:]:
        export_cmd.extend(['-object', b])
    export_cmd.append(f'-instr-profile={profdata_path}')
    existing_files = [p for p in scoped_abs_files if os.path.isfile(p)]
    export_cmd.extend(existing_files)

    er = subprocess.run(export_cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
    if er.returncode != 0:
        raise RuntimeError(f'llvm-cov export failed (rc={er.returncode}):\n{er.stderr[-1200:]}')
    return json.loads(er.stdout)


def _cov_cxxflags(base_cxxflags):
    toks = shlex.split(base_cxxflags) if base_cxxflags else []
    for fl in ('-fprofile-instr-generate', '-fcoverage-mapping'):
        if fl not in toks:
            toks.append(fl)
    prof_rt = os.environ.get('LLVM_PROFILE_RT', '').strip()
    if prof_rt and prof_rt not in toks:
        toks.append(prof_rt)
    return ' '.join(shlex.quote(t) for t in toks)


def default_cov_obj_cache_dir():
    env_dir = os.environ.get('FM_COV_OBJ_CACHE', '').strip()
    if env_dir:
        return os.path.realpath(env_dir)
    return os.path.realpath(os.path.expanduser('~/.cache/fm-cov-obj'))


def _core_git_sig(core_src):
    if not core_src or not os.path.isdir(core_src):
        return ''
    try:
        rev = subprocess.run(
            ['git', '-C', core_src, 'rev-parse', 'HEAD'],
            stdout=subprocess.PIPE,
            stderr=subprocess.DEVNULL,
            text=True,
            timeout=10,
        )
        if rev.returncode != 0:
            return ''
        diff = subprocess.run(
            ['git', '-C', core_src, 'diff', 'HEAD'],
            stdout=subprocess.PIPE,
            stderr=subprocess.DEVNULL,
            timeout=10,
        )
        status = subprocess.run(
            ['git', '-C', core_src, 'status', '--porcelain'],
            stdout=subprocess.PIPE,
            stderr=subprocess.DEVNULL,
            timeout=10,
        )
        h = hashlib.sha256()
        h.update(rev.stdout.strip().encode())
        h.update(b'\0')
        h.update(diff.stdout or b'')
        h.update(b'\0')
        h.update(status.stdout or b'')
        return f'{rev.stdout.strip()}:{h.hexdigest()[:16]}'
    except (OSError, subprocess.SubprocessError):
        return ''


def create_cxx_wrapper(
    wrap_dir,
    base_cxx,
    core_src,
    obj_cache_dir=None,
    filter_work_dir=None,
    repo_root=None,
):
    os.makedirs(wrap_dir, exist_ok=True)
    real_cxx = shutil.which(base_cxx) or base_cxx
    real_cxx = os.path.realpath(real_cxx) if os.path.exists(real_cxx) else real_cxx
    ccache_bin = '' if os.environ.get('NO_CCACHE', '0') == '1' else (shutil.which('ccache') or '')
    cache_dir = obj_cache_dir or default_cov_obj_cache_dir()
    os.makedirs(cache_dir, exist_ok=True)
    real_core_src = os.path.realpath(core_src) if core_src else ''
    core_sig = _core_git_sig(real_core_src)
    wrap_path = os.path.join(wrap_dir, 'cxx-wrap')
    cfg_path = os.path.join(wrap_dir, 'cxx-wrap.json')
    with open(cfg_path, 'w', encoding='utf-8') as cf:
        json.dump(
            {
                'real_cxx': real_cxx,
                'ccache': ccache_bin,
                'core_src': real_core_src,
                'core_sig': core_sig,
                'work_dir': os.path.realpath(filter_work_dir or wrap_dir),
                'repo_root': os.path.realpath(repo_root) if repo_root else '',
                'cache_dir': os.path.realpath(cache_dir),
            },
            cf,
        )
    script = '\n'.join(
        [
            '#!/usr/bin/env python3',
            'import hashlib, json, os, shutil, subprocess, sys',
            f'with open({cfg_path!r}, encoding="utf-8") as _cf:',
            '    CFG = json.load(_cf)',
            'args = sys.argv[1:]',
            'real_cxx = CFG["real_cxx"]',
            'ccache = CFG["ccache"]',
            'core_src = CFG["core_src"]',
            'core_sig = CFG.get("core_sig", "")',
            'work_dir = CFG["work_dir"]',
            'repo_root = CFG["repo_root"]',
            'cache_dir = CFG["cache_dir"]',
            'def _parse_depfile(path):',
            '    with open(path, encoding="utf-8", errors="surrogateescape") as df:',
            '        raw = df.read()',
            '    raw = raw.replace("\\\\\\n", " ")',
            '    colon = raw.find(":")',
            '    if colon >= 0:',
            '        raw = raw[colon + 1:]',
            '    deps = []',
            '    cur = []',
            '    k = 0',
            '    while k < len(raw):',
            '        ch = raw[k]',
            '        if ch == "\\\\" and k + 1 < len(raw) and raw[k + 1] in (" ", "\\t", "\\\\", "#"):',
            '            cur.append(raw[k + 1])',
            '            k += 2',
            '            continue',
            '        if ch.isspace():',
            '            if cur:',
            '                deps.append("".join(cur))',
            '                cur = []',
            '        else:',
            '            cur.append(ch)',
            '        k += 1',
            '    if cur:',
            '        deps.append("".join(cur))',
            '    return deps',
            'def _deps_valid(meta_path):',
            '    try:',
            '        with open(meta_path, encoding="utf-8") as mf:',
            '            entries = json.load(mf)',
            '    except (OSError, ValueError):',
            '        return False',
            '    if not isinstance(entries, list):',
            '        return False',
            '    for item in entries:',
            '        if not isinstance(item, list) or len(item) != 3:',
            '            return False',
            '        p, sz, mt = item',
            '        try:',
            '            ds = os.stat(p)',
            '        except OSError:',
            '            return False',
            '        if ds.st_size != sz or ds.st_mtime_ns != mt:',
            '            return False',
            '    return True',
            'if "-c" in args:',
            '    env = os.environ.copy()',
            '    env.setdefault("CCACHE_NOHASHDIR", "1")',
            '    out_obj = ""',
            '    src_file = ""',
            '    req_mf = ""',
            '    has_md = False',
            '    i = 0',
            '    while i < len(args):',
            '        a = args[i]',
            '        if a == "-o" and i + 1 < len(args):',
            '            out_obj = args[i + 1]',
            '            i += 2',
            '            continue',
            '        if a.startswith("-o") and len(a) > 2:',
            '            out_obj = a[2:]',
            '        elif a == "-MF" and i + 1 < len(args):',
            '            req_mf = args[i + 1]',
            '            i += 2',
            '            continue',
            '        elif a.startswith("-MF") and len(a) > 3:',
            '            req_mf = a[3:]',
            '        elif a in ("-MD", "-MMD"):',
            '            has_md = True',
            '        elif not a.startswith("-") and a.endswith((".cpp", ".cc", ".cxx", ".c")):',
            '            src_file = a',
            '        i += 1',
            '    src_real = os.path.realpath(src_file) if src_file and os.path.exists(src_file) else ""',
            '    is_core_src = bool(src_real and core_src and (src_real == core_src or src_real.startswith(core_src + os.sep)))',
            '    if is_core_src and out_obj:',
            '        st = os.stat(src_real)',
            '        key_args = []',
            '        j = 0',
            '        while j < len(args):',
            '            a = args[j]',
            '            if a in ("-o", "-MF", "-MT", "-MQ"):',
            '                j += 2',
            '                continue',
            '            if (a.startswith("-o") and len(a) > 2) or (a.startswith(("-MF", "-MT", "-MQ")) and len(a) > 3):',
            '                j += 1',
            '                continue',
            '            if a in ("-MD", "-MMD", "-MP"):',
            '                j += 1',
            '                continue',
            '            if a == "-I" and j + 1 < len(args):',
            '                inc = os.path.realpath(args[j + 1])',
            '                skip_inc = inc == work_dir or inc.startswith(work_dir + os.sep) or (repo_root and (inc == repo_root or inc.startswith(repo_root + os.sep)))',
            '                if not skip_inc:',
            '                    key_args.extend(["-I", inc])',
            '                j += 2',
            '                continue',
            '            if a.startswith("-I") and len(a) > 2:',
            '                inc = os.path.realpath(a[2:])',
            '                skip_inc = inc == work_dir or inc.startswith(work_dir + os.sep) or (repo_root and (inc == repo_root or inc.startswith(repo_root + os.sep)))',
            '                if not skip_inc:',
            '                    key_args.append("-I" + inc)',
            '                j += 1',
            '                continue',
            '            key_args.append(src_real if a == src_file else a)',
            '            j += 1',
            '        h = hashlib.sha256()',
            '        h.update(f"v2\\0{real_cxx}\\0{core_sig}\\0{src_real}\\0{st.st_size}:{st.st_mtime_ns}\\0".encode())',
            '        h.update("\\0".join(key_args).encode())',
            '        base = os.path.join(cache_dir, h.hexdigest()[:32])',
            '        cached = base + ".o"',
            '        cached_deps = base + ".deps.json"',
            '        cached_d = base + ".d"',
            '        if os.path.isfile(cached) and os.path.isfile(cached_deps) and _deps_valid(cached_deps):',
            '            os.makedirs(os.path.dirname(os.path.realpath(out_obj)), exist_ok=True)',
            '            shutil.copy2(cached, out_obj)',
            '            if req_mf and os.path.isfile(cached_d):',
            '                os.makedirs(os.path.dirname(os.path.realpath(req_mf)), exist_ok=True)',
            '                shutil.copy2(cached_d, req_mf)',
            '            raise SystemExit(0)',
            '        tmp_obj = f"{cached}.tmp.{os.getpid()}"',
            '        tmp_deps = f"{cached_deps}.tmp.{os.getpid()}"',
            '        tmp_d = f"{cached_d}.tmp.{os.getpid()}"',
            '        own_dep = not req_mf',
            '        dep_path = req_mf if req_mf else f"{base}.dep.{os.getpid()}.d"',
            '        extra_dep_args = []',
            '        if own_dep:',
            '            extra_dep_args = ["-MF", dep_path, "-MT", out_obj] if has_md else ["-MMD", "-MF", dep_path, "-MT", out_obj]',
            '        cmd = ([ccache, real_cxx] if ccache else [real_cxx]) + args + extra_dep_args',
            '        r = subprocess.run(cmd, env=env)',
            '        if r.returncode != 0:',
            '            if own_dep:',
            '                try:',
            '                    os.unlink(dep_path)',
            '                except OSError:',
            '                    pass',
            '            raise SystemExit(r.returncode)',
            '        try:',
            '            dep_entries = []',
            '            deps_ok = True',
            '            if os.path.isfile(dep_path):',
            '                for dp in _parse_depfile(dep_path):',
            '                    try:',
            '                        ds = os.stat(dp)',
            '                        dep_entries.append([dp, ds.st_size, ds.st_mtime_ns])',
            '                    except OSError:',
            '                        deps_ok = False',
            '                        break',
            '            if deps_ok:',
            '                shutil.copy2(out_obj, tmp_obj)',
            '                os.replace(tmp_obj, cached)',
            '                if os.path.isfile(dep_path):',
            '                    shutil.copy2(dep_path, tmp_d)',
            '                    os.replace(tmp_d, cached_d)',
            '                with open(tmp_deps, "w", encoding="utf-8") as mf:',
            '                    json.dump(dep_entries, mf)',
            '                os.replace(tmp_deps, cached_deps)',
            '        except OSError:',
            '            for p in (tmp_obj, tmp_deps, tmp_d):',
            '                try:',
            '                    os.unlink(p)',
            '                except OSError:',
            '                    pass',
            '        finally:',
            '            if own_dep:',
            '                try:',
            '                    os.unlink(dep_path)',
            '                except OSError:',
            '                    pass',
            '        raise SystemExit(0)',
            '    cmd = ([ccache, real_cxx] if ccache else [real_cxx]) + args',
            '    raise SystemExit(subprocess.run(cmd, env=env).returncode)',
            'raise SystemExit(subprocess.run([real_cxx, *args]).returncode)',
        ]
    ) + '\n'
    with open(wrap_path, 'w', encoding='utf-8') as wf:
        wf.write(script)
    os.chmod(wrap_path, os.stat(wrap_path).st_mode | stat.S_IXUSR | stat.S_IXGRP | stat.S_IXOTH)
    return wrap_path


def measure_fuzz_tlac_model(
    model,
    root,
    core_src,
    core_build,
    work_dir,
    cfg_list=None,
    jobs=1,
    timeout=300,
    llvm_profdata=None,
    llvm_cov=None,
):
    t0 = time.monotonic()
    model_dir = repo.model_dir(model, root)
    build_sh = os.path.join(model_dir, 'link', 'fuzz_tlac_build.sh')
    if not os.path.isfile(build_sh):
        raise RuntimeError(f'missing fuzz_tlac_build.sh for {model}: {build_sh}')
    scope_path = os.path.join(model_dir, 'scope')
    if not os.path.isfile(scope_path):
        raise RuntimeError(f'missing scope file for {model}: {scope_path}')

    scope_files = parse_scope_file(scope_path)
    if not scope_files:
        raise RuntimeError(f'no scoped files found in {scope_path}')

    extra_srcs = resolve_extra_srcs(
        scope_files,
        core_src,
        model_dir,
        build_sh=build_sh,
    )
    existing_scoped = [rf for rf in sorted(scope_files.keys()) if os.path.isfile(os.path.join(core_src, rf))]
    if not extra_srcs and not existing_scoped:
        raise RuntimeError(f'no Core source files resolved for {model} from {scope_path}')

    txt_rows = parse_configs_txt(model_dir, include_cal=False)
    env_by_cfg = {c: ev for c, ev in txt_rows}
    if cfg_list:
        selected_cfgs = [(c, env_by_cfg.get(c, {})) for c in cfg_list]
    else:
        selected_cfgs = txt_rows
    if not selected_cfgs:
        raise RuntimeError(f'no configs selected for {model}')

    cfgs_py = os.path.join(model_dir, 'cfgs.py')
    if os.path.isfile(cfgs_py):
        subprocess.run([sys.executable, '-I', cfgs_py], stdout=subprocess.DEVNULL, check=True)

    tla_lib = repo.tla_library(root)
    cov_cxxflags = _cov_cxxflags(os.environ.get('CXXFLAGS', ''))
    extra_joined = ' '.join(extra_srcs)

    model_work = os.path.join(work_dir, model.replace('/', '_'))
    if os.path.exists(model_work):
        shutil.rmtree(model_work)
    os.makedirs(model_work, exist_ok=True)

    base_cxx = os.environ.get('CXX', 'clang++')
    rpath_ldflags = mutate.runtime_rpath_ldflags(core_build, base_cxx, os.environ.get('LDFLAGS', ''))
    cov_cxx = create_cxx_wrapper(
        model_work,
        base_cxx,
        core_src=core_src,
        filter_work_dir=work_dir,
        repo_root=root,
    )

    max_workers = max(1, min(int(jobs), len(selected_cfgs)))
    nproc = os.cpu_count() or 1
    per_cfg_bfs = max(1, min(16, (nproc + max_workers - 1) // max_workers))
    if max_workers > 1 and per_cfg_bfs < 2:
        per_cfg_bfs = 2

    def run_one_cfg(item):
        idx, (cfg_name, cfg_env) = item
        cfg_dir = os.path.join(model_work, f'c_{idx:02d}_{cfg_name}')
        out_dir = os.path.join(cfg_dir, 'out')
        tlac_dir = os.path.join(cfg_dir, 'tlac')
        prof_dir = os.path.join(cfg_dir, 'prof')
        tmp_dir = os.path.join(cfg_dir, 'tmp')
        for d in (out_dir, tlac_dir, prof_dir, tmp_dir):
            os.makedirs(d, exist_ok=True)

        env = os.environ.copy()
        env['CXX'] = cov_cxx
        env['TLAC_NO_CCACHE'] = '1'
        env['TLA_LIBRARY'] = tla_lib
        env['BITCOIN_CORE'] = os.path.dirname(core_src)
        env['BITCOIN_SRC'] = core_src
        env['BITCOIN_BUILD'] = core_build
        env['TLAC_FUZZ_MODE'] = 'bfs'
        env['TLAC_FUZZ_OUT'] = out_dir
        env['TLAC_CFG'] = cfg_name
        env['TLAC_BFS_CFG'] = cfg_name
        env['TLAC_FUZZ_TLA_OUT'] = tlac_dir
        env['TLAC_FUZZ_EXTRA_SRCS'] = extra_joined
        env['LINK_CFGS_READY'] = '1'
        env['TMPDIR'] = tmp_dir
        env['CXXFLAGS'] = cov_cxxflags
        if rpath_ldflags:
            env['LDFLAGS'] = rpath_ldflags

        br = mutate.run_killpg(['bash', build_sh], env=env, text=True, timeout=max(240, timeout))
        if br.returncode != 0:
            raise RuntimeError(
                f'build failed for {model}/{cfg_name} (rc={br.returncode}):\n'
                f'{(br.stderr or br.stdout)[-1500:]}'
            )
        out_lines = [ln.strip() for ln in br.stdout.splitlines() if ln.strip()]
        bin_path = out_lines[-1] if out_lines else ''
        if not bin_path or not os.path.isfile(bin_path):
            raise RuntimeError(f'build did not emit binary path for {model}/{cfg_name}: {bin_path!r}')

        run_env = env.copy()
        run_env.setdefault('TLAC_BFS_JOBS', str(per_cfg_bfs))
        run_env.update(cfg_env)
        run_env['TLAC_MODE'] = 'bfs'
        run_env['LLVM_PROFILE_FILE'] = os.path.join(prof_dir, 'prof-%p-%m.profraw')
        rr = mutate.run_killpg([bin_path], env=run_env, text=True, timeout=timeout)
        combined = (rr.stdout or '') + '\n' + (rr.stderr or '')
        if rr.returncode != 0:
            raise RuntimeError(
                f'run failed for {model}/{cfg_name} (rc={rr.returncode}):\n{combined[-1500:]}'
            )
        profraws = sorted(glob.glob(os.path.join(prof_dir, '*.profraw')))
        if not profraws:
            raise RuntimeError(f'no .profraw generated for {model}/{cfg_name}')
        return idx, cfg_name, bin_path, profraws

    cfg_results = []
    with concurrent.futures.ThreadPoolExecutor(max_workers=max_workers) as ex:
        futs = [ex.submit(run_one_cfg, item) for item in enumerate(selected_cfgs)]
        for fut in concurrent.futures.as_completed(futs):
            cfg_results.append(fut.result())
    cfg_results.sort(key=lambda x: x[0])

    binaries = [r[2] for r in cfg_results]
    all_profraws = []
    for r in cfg_results:
        all_profraws.extend(r[3])

    scoped_abs_files = [os.path.realpath(os.path.join(core_src, rf)) for rf in sorted(scope_files.keys())]
    profdata_path = os.path.join(model_work, 'merged.profdata')
    cov_data = merge_and_export_llvm_cov(
        binaries,
        all_profraws,
        scoped_abs_files,
        profdata_path,
        llvm_profdata=llvm_profdata,
        llvm_cov=llvm_cov,
    )
    analysis = analyze_llvm_cov_export(cov_data, scope_files, core_src)
    elapsed = round(time.monotonic() - t0, 2)
    rel_model_dir = os.path.relpath(model_dir, root).replace('\\', '/')

    return {
        'model': model,
        'backend': 'fuzz_tlac',
        'model_dir': rel_model_dir,
        'configs': [c for c, _ in selected_cfgs],
        'extra_srcs': extra_srcs,
        'elapsed_secs': elapsed,
        **analysis,
    }


def measure_fuzz_lean_model(
    model,
    root,
    core_src,
    core_build,
    work_dir,
    cfg_list=None,
    jobs=1,
    timeout=300,
    llvm_profdata=None,
    llvm_cov=None,
    lean_secs=5,
):
    t0 = time.monotonic()
    pkg = model.split('/', 1)[1] if model.startswith('lean/') else model
    info = mutate.lean_fuzz_info(root, pkg)
    if info is None:
        raise RuntimeError(f'unknown lean fuzz package: {model}')
    model_dir = info['pkg_dir']
    scope_path = os.path.join(model_dir, 'scope')
    if not os.path.isfile(scope_path):
        raise RuntimeError(f'missing scope file for {pkg}: {scope_path}')
    scope_files = parse_scope_file(scope_path)
    if not scope_files:
        raise RuntimeError(f'no scoped files found in {scope_path}')
    selected_runs = resolve_lean_fuzz_runs(model_dir, cfg_list=cfg_list)
    if not selected_runs:
        raise RuntimeError(f'no fuzz runs selected for {pkg}')
    model_work = os.path.join(work_dir, f'lean_{pkg}')
    if os.path.exists(model_work):
        shutil.rmtree(model_work)
    runs_dir = os.path.join(model_work, 'runs')
    os.makedirs(runs_dir, exist_ok=True)
    cov_flags = shlex.join(['-g', '-fsanitize=fuzzer', *shlex.split(_cov_cxxflags(''))])
    areas = [ev['FUZZ_MODE'] for _, ev, _ in selected_runs if ev.get('FUZZ_MODE')] if info.get('areas') else None
    cov_bin = mutate.lean_fuzz_build(
        info, os.path.join(model_work, 'out'), san_flags=cov_flags, timeout=max(600, timeout), areas=areas,
    )

    secs = max(1, int(lean_secs))
    run_timeout = max(int(timeout), secs * 4 + 60)

    def run_one_mode(item):
        idx, (cfg_name, cfg_env, mode_idx) = item
        run_dir = os.path.join(runs_dir, f'r_{idx:02d}_{cfg_name}')
        corpus_dir = os.path.join(run_dir, 'corpus')
        prof_dir = os.path.join(run_dir, 'prof')
        os.makedirs(corpus_dir, exist_ok=True)
        os.makedirs(prof_dir, exist_ok=True)
        if mode_idx is not None and 0 <= mode_idx <= 255:
            with open(os.path.join(corpus_dir, 'seed'), 'wb') as sf:
                sf.write(bytes([mode_idx]))

        run_env = os.environ.copy()
        run_env.update(cfg_env)
        run_env['LLVM_PROFILE_FILE'] = os.path.join(prof_dir, 'prof-%p-%m.profraw')
        cmd = [
            cov_bin,
            corpus_dir,
            '-seed=1',
            '-len_control=0',
            '-reduce_inputs=0',
            '-rss_limit_mb=0',
            f'-max_total_time={secs}',
            f'-artifact_prefix={run_dir}/',
        ]
        rr = mutate.run_killpg(cmd, env=run_env, text=True, timeout=run_timeout)
        combined = (rr.stdout or '') + '\n' + (rr.stderr or '')
        if rr.returncode != 0:
            if cfg_env.get('FUZZ_MODE') and mutate.LEAN_FUZZ_UNAVAILABLE in (rr.stderr or ''):
                return idx, None
            raise RuntimeError(
                f'lean fuzz run failed for {pkg}/{cfg_name} (rc={rr.returncode}):\n{combined[-1500:]}'
            )
        profraws = sorted(glob.glob(os.path.join(prof_dir, '*.profraw')))
        if not profraws:
            raise RuntimeError(f'no .profraw generated for {pkg}/{cfg_name}')
        return idx, profraws

    run_workers = max(1, min(len(selected_runs), int(jobs)))
    run_results = []
    with concurrent.futures.ThreadPoolExecutor(max_workers=run_workers) as rex:
        futs = [rex.submit(run_one_mode, item) for item in enumerate(selected_runs)]
        for fut in concurrent.futures.as_completed(futs):
            run_results.append(fut.result())
    run_results.sort(key=lambda x: x[0])
    skipped = [selected_runs[idx][0] for idx, profs in run_results if profs is None]
    run_results = [(idx, profs) for idx, profs in run_results if profs is not None]
    if not run_results:
        raise RuntimeError(f'no implemented fuzz runs for {pkg}: {", ".join(skipped)}')
    if skipped:
        print(f'  {pkg}: skipped unimplemented runs: {", ".join(skipped)}', file=sys.stderr, flush=True)

    all_profraws = []
    for _, profs in run_results:
        all_profraws.extend(profs)

    scoped_abs_files = [os.path.realpath(os.path.join(core_src, rf)) for rf in sorted(scope_files.keys())]
    profdata_path = os.path.join(model_work, 'merged.profdata')
    cov_data = merge_and_export_llvm_cov(
        [cov_bin],
        all_profraws,
        scoped_abs_files,
        profdata_path,
        llvm_profdata=llvm_profdata,
        llvm_cov=llvm_cov,
    )
    analysis = analyze_llvm_cov_export(cov_data, scope_files, core_src)
    elapsed = round(time.monotonic() - t0, 2)
    rel_model_dir = os.path.relpath(model_dir, root).replace('\\', '/')

    return {
        'model': pkg,
        'backend': 'fuzz_lean',
        'model_dir': rel_model_dir,
        'configs': [selected_runs[idx][0] for idx, _ in run_results],
        'skipped_configs': skipped,
        'extra_srcs': info['core_srcs'],
        'elapsed_secs': elapsed,
        **analysis,
    }


BACKENDS = {
    'fuzz_tlac': measure_fuzz_tlac_model,
    'fuzz_lean': measure_fuzz_lean_model,
}


def summarize_models(model_reports):
    tot_bt = sum(m['branches_total'] for m in model_reports)
    tot_bc = sum(m['branches_covered'] for m in model_reports)
    tot_rt = sum(m['regions_total'] for m in model_reports)
    tot_rc = sum(m['regions_covered'] for m in model_reports)
    tot_lt = sum(m['lines_total'] for m in model_reports)
    tot_lc = sum(m['lines_covered'] for m in model_reports)
    return {
        'version': 1,
        'totals': {
            'models': len(model_reports),
            'branches_total': tot_bt,
            'branches_covered': tot_bc,
            'branch_pct': _pct(tot_bc, tot_bt),
            'regions_total': tot_rt,
            'regions_covered': tot_rc,
            'region_pct': _pct(tot_rc, tot_rt),
            'lines_total': tot_lt,
            'lines_covered': tot_lc,
            'line_pct': _pct(tot_lc, tot_lt),
        },
        'models': model_reports,
    }


def format_human_report(report, show_uncovered=20):
    lines = []
    hdr = f'{"Model":<20} {"Backend":<10} {"Branches":>18} {"Regions":>15} {"Lines":>15} {"Time":>7}'
    lines.append(hdr)
    lines.append('-' * len(hdr))
    for m in report['models']:
        b_str = f'{m["branches_covered"]}/{m["branches_total"]} ({m["branch_pct"]:5.1f}%)' if m['branches_total'] else '0/0 (  n/a)'
        r_str = f'{m["regions_covered"]}/{m["regions_total"]}'
        l_str = f'{m["lines_covered"]}/{m["lines_total"]}'
        t_str = f'{m.get("elapsed_secs", 0.0):.1f}s'
        lines.append(f'{m["model"]:<20} {m["backend"]:<10} {b_str:>18} {r_str:>15} {l_str:>15} {t_str:>7}')
    if len(report['models']) > 1:
        t = report['totals']
        lines.append('-' * len(hdr))
        b_str = f'{t["branches_covered"]}/{t["branches_total"]} ({t["branch_pct"]:5.1f}%)' if t['branches_total'] else '0/0 (  n/a)'
        r_str = f'{t["regions_covered"]}/{t["regions_total"]}'
        l_str = f'{t["lines_covered"]}/{t["lines_total"]}'
        lines.append(f'{"TOTAL":<20} {"":<10} {b_str:>18} {r_str:>15} {l_str:>15}')

    for m in report['models']:
        lines.append('')
        lines.append(f'[{m["model"]}] functions ({len(m["functions"])}):')
        for fn in m['functions']:
            if fn['branches_total']:
                fb = f'{fn["branches_covered"]}/{fn["branches_total"]} ({fn["branch_pct"]:5.1f}%)'
            else:
                fb = '0/0 (  n/a)'
            fl = f'{fn["lines_covered"]}/{fn["lines_total"]}'
            lines.append(f'  {fn["file"]}:{fn["fn"]:<45} br={fb:<18} ln={fl}')
        unc = m.get('uncovered_branches', [])
        if unc and show_uncovered != 0:
            shown = unc if show_uncovered < 0 else unc[:show_uncovered]
            lines.append(f'[{m["model"]}] uncovered branches ({len(unc)} total, showing {len(shown)}):')
            for u in shown:
                lines.append(f'  {u["file"]}:{u["line"]}:{u["col"]} [{u["side"]}] ({u["fn"]}) {u["code"]}')
    return '\n'.join(lines) + '\n'


def build_arg_parser():
    ap = argparse.ArgumentParser()
    ap.add_argument('models', nargs='*')
    ap.add_argument('--all', action='store_true')
    ap.add_argument('--list', action='store_true')
    ap.add_argument('--configs', default='')
    ap.add_argument('--backend', default='auto', choices=['auto', *sorted(BACKENDS.keys())])
    ap.add_argument('--json', dest='json_out', default='')
    ap.add_argument('--jobs', type=int, default=min(16, os.cpu_count() or 1))
    ap.add_argument('--work-dir', default='')
    ap.add_argument('--keep-work', action='store_true')
    ap.add_argument('--timeout', type=int, default=300)
    ap.add_argument('--lean-secs', type=int, default=5)
    ap.add_argument('--show-uncovered', type=int, default=20)
    ap.add_argument('--continue-on-error', action='store_true')
    return ap


def merge_coverage_report(out_path, report):
    merged = {}
    if os.path.isfile(out_path):
        try:
            with open(out_path, encoding='utf-8') as f_in:
                old = json.load(f_in)
            for m in (old.get('models') or []) if isinstance(old, dict) else []:
                if isinstance(m, dict):
                    key = (m.get('model_dir') or m.get('model', ''), m.get('backend', ''))
                    merged[key] = m
        except (OSError, ValueError):
            pass
    for m in report.get('models') or []:
        if isinstance(m, dict):
            key = (m.get('model_dir') or m.get('model', ''), m.get('backend', ''))
            merged[key] = m
    models = sorted(merged.values(), key=lambda m: (m.get('model', ''), m.get('backend', ''), m.get('model_dir', '')))
    out = summarize_models(models)
    if report.get('errors'):
        out['errors'] = report['errors']
    return out


def main(argv=None):
    ap = build_arg_parser()
    args = ap.parse_args(argv)
    root = os.path.dirname(TOOLS_DIR)

    if args.list:
        for name, kind, rel in discover_cov_models(root, backend=args.backend):
            print(f'{name}\t{kind}\t{rel}')
        return 0

    if args.all:
        targets = [name for name, _, _ in discover_cov_models(root, backend=args.backend)]
    else:
        targets = list(args.models)

    if not targets:
        ap.error('specify one or more models, --all, or --list')

    core_src = os.path.realpath(repo.core_src())
    core_build = os.path.realpath(repo.core_build())
    cfg_list = [c.strip() for c in args.configs.split(',') if c.strip()] if args.configs else None
    if cfg_list and len(targets) > 1:
        ap.error('--configs can only be used with a single model')

    created_work = False
    if args.work_dir:
        work_base = os.path.realpath(args.work_dir)
        os.makedirs(work_base, exist_ok=True)
        work_dir = tempfile.mkdtemp(prefix='cov_', dir=work_base)
        created_work = True
    else:
        default_base = os.path.join(root, 'out', 'coverage')
        os.makedirs(default_base, exist_ok=True)
        work_dir = tempfile.mkdtemp(prefix='cov_', dir=default_base)
        created_work = True

    llvm_profdata = detect_tool('llvm-profdata', 'LLVM_PROFDATA')
    llvm_cov = detect_tool('llvm-cov', 'LLVM_COV')

    model_reports = []
    errors = []
    model_workers = 1 if len(targets) <= 1 or args.jobs <= 1 else min(len(targets), max(1, min(8, args.jobs)))
    per_model_jobs = max(1, args.jobs // model_workers) if model_workers > 1 else args.jobs

    def run_target(item):
        idx, m = item
        backend_name, target_model, _ = select_cov_backend(root, m, backend=args.backend)
        runner = BACKENDS[backend_name]
        extra_kw = {'lean_secs': args.lean_secs} if backend_name == 'fuzz_lean' else {}
        res = runner(
            target_model,
            root,
            core_src,
            core_build,
            work_dir,
            cfg_list=cfg_list,
            jobs=per_model_jobs,
            timeout=args.timeout,
            llvm_profdata=llvm_profdata,
            llvm_cov=llvm_cov,
            **extra_kw,
        )
        return idx, res

    try:
        if model_workers == 1:
            for item in enumerate(targets):
                try:
                    _, res = run_target(item)
                    model_reports.append(res)
                except Exception as exc:
                    if not args.continue_on_error:
                        raise
                    errors.append({'model': item[1], 'error': str(exc)})
        else:
            ordered = []
            with concurrent.futures.ThreadPoolExecutor(max_workers=model_workers) as mex:
                futs = {mex.submit(run_target, item): item for item in enumerate(targets)}
                for fut in concurrent.futures.as_completed(futs):
                    idx, m = futs[fut]
                    try:
                        ordered.append(fut.result())
                    except Exception as exc:
                        if not args.continue_on_error:
                            raise
                        errors.append({'model': m, 'error': str(exc)})
            ordered.sort(key=lambda x: x[0])
            model_reports = [r for _, r in ordered]
    finally:
        if created_work and not args.keep_work:
            shutil.rmtree(work_dir, ignore_errors=True)

    report = summarize_models(model_reports)
    if errors:
        report['errors'] = sorted(errors, key=lambda e: e['model'])
    if args.json_out == '-':
        print(json.dumps(report, indent=2, sort_keys=False))
    else:
        print(format_human_report(report, show_uncovered=args.show_uncovered), end='')
        out_path = os.path.realpath(args.json_out or os.path.join(root, 'out', 'coverage.json'))
        os.makedirs(os.path.dirname(out_path), exist_ok=True)
        to_write = merge_coverage_report(out_path, report) if (not args.json_out and not args.all) else report
        with open(out_path, 'w', encoding='utf-8') as f:
            json.dump(to_write, f, indent=2, sort_keys=False)
            f.write('\n')
    return 0


if __name__ == '__main__':
    raise SystemExit(main())

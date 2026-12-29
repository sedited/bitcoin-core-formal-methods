import os
import re
import sys

_TOOLS_DIR = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
if _TOOLS_DIR not in sys.path:
    sys.path.insert(0, _TOOLS_DIR)

import repo

FILE = 'configs.meta.tsv'
FIELDS = ['config', 'kind', 'mut', 'fix', 'witness', 'bound', 'prop', 'module']
OFF = {'FALSE', '"none"', '0', '{}', '<<>>'}


def _defs(path):
    if not os.path.isfile(path):
        return {}, ''
    with open(path) as f:
        s = f.read()
    m = re.search(r'^EXTENDS\s+(\w+)', s, re.M)
    return dict(re.findall(r'^(\w+) == (.+)$', s, re.M)), m.group(1) if m else ''


def _cfg(path):
    sec, consts, props, temporal = '', {}, [], []
    with open(path) as f:
        for line in f:
            words = line.split()
            if not words:
                continue
            if not line[0].isspace() and words[0].isupper():
                sec, words = words[0], words[1:]
            if sec.startswith('CONSTANT'):
                x = re.match(r'(\w+)\s*(=|<-)\s*(.+)$', ' '.join(words))
                if x:
                    consts[x.group(1)] = (x.group(2), x.group(3))
            elif sec.startswith(('INVARIANT', 'PROPERT')):
                props += words
                temporal += words if sec.startswith('PROPERT') else []
    return consts, props, temporal


def link_rows(specs):
    rows = {}
    model_dir = os.path.dirname(os.path.normpath(specs))
    for _, name, kind, _, extra, _ in repo.iter_configs_txt(model_dir):
        if name is not None:
            rows.setdefault(name, []).append((kind, [s.split('=', 1)[1] for s in extra if re.match(r'\w+_(MUT|CAL)=', s)]))
    return rows


def describe(specs, name, rows=None):
    consts, props, temporal = _cfg(os.path.join(specs, name + '.cfg'))
    defs, module = _defs(os.path.join(specs, 'MC_' + name + '.tla'))
    vals = {k: v if op == '=' else defs.get(v) for k, (op, v) in consts.items()}
    mut = [vals['Mut'].strip('"')] if vals.get('Mut') not in OFF | {None} else []
    mut += [k for k, v in vals.items() if re.match(r'Mut[A-Z0-9]', k) and v == 'TRUE']
    fix = [k if v == 'TRUE' else '%s=%s' % (k, v.strip('"')) for k, v in vals.items()
           if re.match(r'(Fix|FIX)', k) and v is not None and v not in OFF]
    kinds = (rows or {}).get(name, [])
    kind = 'link' if any(k == 'link' for k, _ in kinds) else 'cal' if kinds else ''
    if kind:
        mut = [m for _, ms in kinds for m in ms] or mut
    return dict(config=name, kind=kind, mut=','.join(mut), fix=','.join(fix),
                witness=','.join(p for p in props if re.match(r'W[A-Z0-9_]', p)), bound='',
                prop=temporal[0] if len(temporal) == 1 else '', module=module)


def bounds(*maps):
    out = {}
    for m in maps:
        for k, v in m.items():
            out.setdefault(k, []).extend(re.split(r'[/:]', x)[0] for x in (v.split(',') if isinstance(v, str) else v))
    return {k: ','.join(dict.fromkeys(v)) for k, v in out.items()}


def write(specs, **over):
    over = {k: v for k, v in over.items() if v}
    rows = link_rows(specs)
    out = []
    for f in sorted(os.listdir(specs)):
        if f.endswith('.cfg'):
            d = describe(specs, f[:-4], rows)
            for k, m in over.items():
                if d['config'] in m:
                    v = m[d['config']]
                    d[k] = v if isinstance(v, str) else ','.join(v)
            out.append('\t'.join(d[k] for k in FIELDS))
    with open(os.path.join(specs, FILE), 'w') as f:
        f.write('\t'.join(FIELDS) + '\n' + ''.join(l + '\n' for l in out))


def read(specs):
    path = os.path.join(specs, FILE)
    if not os.path.isfile(path):
        return {}
    with open(path) as f:
        lines = f.read().splitlines()
    return {r[0]: dict(zip(FIELDS, r)) for r in (l.split('\t') for l in lines[1:]) if r}


LINKED = ('link', 'cal', 'link_cal', 'fix_cal')
WORD = {'cal': 'cal', 'fix_cal': 'fixcal', 'equivalent': 'equiv', 'mutant': 'catch'}
VIOLATION = {'temporal': 'liveness', 'deadlock': 'deadlock', 'assert': 'assert'}


def _strip(w):
    return re.sub(r'^((WNo|WReached|Wit|Reach_)(?=[A-Z0-9])|(W_?|No|Never|Not)(?=[A-Z]))', '', w)


def shows(d, verdict, name=''):
    d = d or {}
    k, mut, fix, bound = d.get('kind', ''), d.get('mut', ''), d.get('fix', ''), d.get('bound', '')
    prop = name or d.get('prop') or VIOLATION.get(verdict, verdict)
    if not verdict:
        return 'no expectation'
    if verdict == 'skip':
        return 'skip'
    if k == 'link_cal':
        return 'link; cal ' + mut
    if k == 'link':
        return 'link'
    if k in WORD:
        return '%s %s' % (WORD[k], fix if k == 'fix_cal' and fix else mut)
    if k == 'unreachable':
        return 'unreach ' + _strip(d.get('witness', ''))
    if k in ('bug', 'design', 'old_bug'):
        return k.replace('_', ' ') + ' ' + prop
    if k == 'fix_violates':
        return 'fix %s fails %s' % (fix, prop)
    if bound and k != 'fix':
        return 'bound %s fix %s' % (bound, fix) if fix else 'bound ' + bound
    if verdict == 'pass':
        return 'fix ' + fix if fix else 'pass'
    if name and name in d.get('witness', '').split(','):
        return 'reach ' + _strip(name)
    if mut:
        return 'catch ' + mut
    return 'bug ' + prop


def happened(verdict, detail=''):
    if verdict == 'pass':
        return 'pass'
    if verdict in ('capped', 'error'):
        return ('%s %s' % (verdict, detail)).strip()
    return 'fails ' + (detail or VIOLATION.get(verdict, verdict))


def fmt_cfg(spec, consts, invs=(), props=(), deadlock=False, type_inv='TypeOK', indent='  ', sym=None, extra_cfg=()):
    lines = ['SPECIFICATION %s' % spec, 'CONSTANTS']
    lines.extend(indent + c for c in consts)
    all_invs = ([type_inv] if type_inv else []) + list(invs)
    if all_invs:
        lines.append('INVARIANTS')
        lines.extend(indent + i for i in all_invs)
    if props:
        lines.append('PROPERTIES')
        lines.extend(indent + p for p in props)
    if sym:
        lines.append('SYMMETRY %s' % sym)
    lines.extend(extra_cfg)
    if deadlock is not None:
        lines.append('CHECK_DEADLOCK %s' % ('TRUE' if deadlock else 'FALSE'))
    return '\n'.join(lines) + '\n'


def emit_cfg(d, name, spec, consts, invs=(), props=(), deadlock=False, type_inv='TypeOK', indent='  ', sym=None, extra_cfg=()):
    with open(os.path.join(d, name + '.cfg'), 'w') as f:
        f.write(fmt_cfg(spec, consts, invs, props, deadlock, type_inv, indent, sym, extra_cfg))


def emit_mc(d, name, mod, defs, spec='Spec', invs=(), props=(), extra_tla='', deadlock=False,
            type_inv='TypeOK', tlc=False, sym=None, extra_consts=()):
    ext = '%s, TLC' % mod if tlc else mod
    with open(os.path.join(d, 'MC_' + name + '.tla'), 'w') as f:
        f.write('---- MODULE MC_%s ----\nEXTENDS %s\n' % (name, ext))
        for k, v in defs.items():
            f.write('MC_%s == %s\n' % (k, v))
        if extra_tla:
            if isinstance(extra_tla, str):
                f.write(extra_tla if extra_tla.endswith('\n') else extra_tla + '\n')
            else:
                for line in extra_tla:
                    f.write(line + '\n')
        f.write('====\n')
    consts = ['%s <- MC_%s' % (k, k) for k in defs] + list(extra_consts)
    emit_cfg(d, name, spec, consts, invs, props, deadlock, type_inv, '  ', sym)


def link_tla(acts, defs=(), init='Init', vars_name='vars'):
    return list(defs) + ['LinkNext == %s' % ' \\/ '.join(acts), 'LinkSpec == %s /\\ [][LinkNext]_%s' % (init, vars_name)]


def tla_val(v):
    if isinstance(v, bool):
        return 'TRUE' if v else 'FALSE'
    if isinstance(v, str):
        return '"%s"' % v
    if isinstance(v, tuple):
        return '{' + ', '.join(tla_val(x) for x in v) + '}'
    return str(v)


def run(d, cfgs, emit_fn=None, mod=None, type_inv='TypeOK', deadlock=False, tlc=False,
        max_map=None, meta_all_only=False, **meta_kw):
    if max_map is not None and sys.argv[1:2] == ['--max']:
        print(max_map[sys.argv[2]])
        return
    args = sys.argv[1:]
    want = args or list(cfgs)
    out = []
    for name in want:
        c = cfgs[name]
        if emit_fn is not None:
            r = emit_fn(name, c)
            out.append(r if isinstance(r, str) else 'MC_%s:%s' % (name, name))
        elif isinstance(c, tuple) and len(c) == 2 and isinstance(c[1], str):
            with open(os.path.join(d, name + '.cfg'), 'w') as f:
                f.write(c[1])
            out.append('%s:%s' % (c[0], name))
        else:
            emit_mc(
                d, name,
                mod=c.get('mod', mod),
                defs=c['defs'],
                spec=c.get('spec', 'LiveSpec' if c.get('live') else 'Spec'),
                invs=c.get('invs', ()),
                props=c.get('props', ()),
                deadlock=c.get('deadlock', deadlock),
                type_inv=c.get('type_ok', c.get('typeok', type_inv)),
                tlc=tlc,
            )
            out.append('MC_%s:%s' % (name, name))
    print(' '.join(out))
    if not (meta_all_only and args):
        write(d, **meta_kw)


if __name__ == '__main__':
    print(read(sys.argv[1]).get(sys.argv[2], {}).get(sys.argv[3], ''))

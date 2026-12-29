import os
import re
import sys

_TOOLS_DIR = os.path.dirname(os.path.abspath(__file__))
if _TOOLS_DIR not in sys.path:
    sys.path.insert(0, _TOOLS_DIR)

import repo

KEYS = {'SPECIFICATION', 'INIT', 'NEXT', 'INVARIANT', 'INVARIANTS', 'PROPERTY', 'PROPERTIES', 'CONSTANT', 'CONSTANTS',
        'CONSTRAINT', 'CONSTRAINTS', 'ACTION_CONSTRAINT', 'ACTION_CONSTRAINTS', 'SYMMETRY', 'VIEW', 'CHECK_DEADLOCK',
        'ALIAS', 'POSTCONDITION'}


def strip(t):
    return repo.strip_tla_comments(t)


def module_info(path):
    with open(path) as f:
        t = strip(f.read())
    ext = []
    m = re.search(r'^\s*EXTENDS\s+([^\n]+)', t, re.M)
    if m:
        ext = [x.strip() for x in m.group(1).split(',') if x.strip()]
    consts = set()
    for m in re.finditer(r'^\s*CONSTANTS?\b(.*?)(?=^\s*(?:VARIABLES?|ASSUME|[A-Za-z_][\w]*\s*(?:\(|==)|-{4,}|={4,})|\Z)', t, re.M | re.S):
        for name in re.findall(r'([A-Za-z_]\w*)(?:\s*\([^)]*\))?\s*(?:,|$)', m.group(1), re.M):
            consts.add(name)
    defs = set(re.findall(r'^\s*([A-Za-z_]\w*)\s*(?:\([^)]*\))?\s*==', t, re.M))
    defs |= set(re.findall(r'^\s*([A-Za-z_]\w*)\s*\[[^\]]*\]\s*==', t, re.M))
    insts = re.findall(r'^\s*(?:LOCAL\s+)?INSTANCE\s+([A-Za-z_]\w*)', t, re.M)
    return ext, consts, defs, insts


def closure(mods, name, seen=None):
    seen = set() if seen is None else seen
    if name in seen or name not in mods:
        return set(), set(), seen
    seen.add(name)
    ext, c, d, insts = mods[name]
    c, d = set(c), set(d)
    for e in ext:
        c2, d2, _ = closure(mods, e, seen)
        c |= c2
        d |= d2
    for im in insts:
        _, d2, _ = closure(mods, im, seen)
        d |= d2
    return c, d, seen


def cfg_info(path):
    with open(path) as f:
        t = re.sub(r'\\\*.*', '', f.read())
    words = t.split()
    assigned, used = set(), set()
    sec = None
    i = 0
    while i < len(words):
        w = words[i]
        if w in KEYS:
            sec = w
            i += 1
            continue
        if sec in ('CONSTANT', 'CONSTANTS'):
            m = re.match(r'([A-Za-z_]\w*)', w)
            if m and i + 1 < len(words) and words[i + 1] in ('=', '<-'):
                assigned.add(m.group(1))
                if words[i + 1] == '<-' and i + 2 < len(words):
                    r = re.match(r'([A-Za-z_]\w*)', words[i + 2])
                    if r:
                        used.add(r.group(1))
                i += 3
                continue
        elif sec and sec not in ('CHECK_DEADLOCK',):
            m = re.match(r'([A-Za-z_]\w*)$', w)
            if m:
                used.add(w)
        i += 1
    return assigned, used


def lib_dirs(root=None):
    return repo.library_dirs(
        repo.ROOT if root is None else root,
        extra=os.environ.get('TLA_LIBRARY', ''),
        existing_only=True,
    )


def load_lib_mods(root=None):
    out = []
    for d in lib_dirs(root):
        dm = {}
        for f in os.listdir(d):
            if f.endswith('.tla') and not f.startswith('MC_'):
                dm[f[:-4]] = module_info(os.path.join(d, f))
        out.append((os.path.realpath(d), dm))
    return out


def load_spec_mods(specs):
    return {f[:-4]: module_info(os.path.join(specs, f)) for f in os.listdir(specs) if f.endswith('.tla')}


def meta_module(specs, name, meta=None):
    if meta is not None:
        return meta.get(name, {}).get('module', '')
    check_dir = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'check')
    if not os.path.isfile(os.path.join(check_dir, 'cfgmeta.py')):
        return ''
    if check_dir not in sys.path:
        sys.path.insert(0, check_dir)
    import cfgmeta
    return cfgmeta.read(specs).get(name, {}).get('module', '')


def pick(specs, cfg, lib_mods=None, spec_mods=None, meta=None):
    name = os.path.basename(cfg)[:-4]
    for m in (name, 'MC_' + name):
        if os.path.isfile(os.path.join(specs, m + '.tla')):
            return [m]
    mm = meta_module(specs, name, meta)
    if mm and os.path.isfile(os.path.join(specs, mm + '.tla')):
        return [mm]
    mods = load_spec_mods(specs) if spec_mods is None else spec_mods
    all_mods = {}
    specs_real = os.path.realpath(specs)
    if lib_mods is None:
        lib_mods = load_lib_mods()
    if isinstance(lib_mods, dict):
        all_mods.update(lib_mods)
    else:
        for d_real, dm in reversed(lib_mods):
            if d_real == specs_real:
                continue
            all_mods.update(dm)
    all_mods.update(mods)
    assigned, used = cfg_info(cfg)
    scored = []
    for m in mods:
        c, d, _ = closure(all_mods, m)
        if assigned <= c and used <= (d | c):
            scored.append((len(c - assigned), m))
    if not scored:
        return []
    best = min(k for k, _ in scored)
    out = [m for k, m in scored if k == best]
    if len(out) > 1:
        pre = [m for m in out if name.startswith(m + '_')]
        if pre:
            return [max(pre, key=len)]
        out = [m for m in out if not any(o != m and o in closure(all_mods, m)[2] for o in out)]
    if len(out) > 1:
        head = name.split('_')[0]
        dig = re.search(r'(\d+)$', head)
        num = [m for m in out if re.search(r'(\d+)$', m) and dig and re.search(r'(\d+)$', m).group(1) == dig.group(1)]
        plain = [m for m in out if not re.search(r'\d$', m)]
        out = num if num else (plain if not dig and len(plain) == 1 else out)
    return out

if __name__ == '__main__':
    specs, cfg = sys.argv[1], sys.argv[2]
    r = pick(specs, cfg)
    print(' '.join(r))

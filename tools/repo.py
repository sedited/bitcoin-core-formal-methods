import os
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parent.parent


def core_src(root=ROOT):
    if os.environ.get('BITCOIN_SRC'):
        return Path(os.environ['BITCOIN_SRC'])
    return core_dir(root) / 'src'


def core_dir(root=ROOT):
    if os.environ.get('BITCOIN_CORE'):
        return Path(os.environ['BITCOIN_CORE'])
    if os.environ.get('BITCOIN_SRC'):
        return Path(os.environ['BITCOIN_SRC']).parent
    return Path(root).parent / 'bitcoin'


def core_build(root=ROOT):
    if os.environ.get('BITCOIN_BUILD'):
        return Path(os.environ['BITCOIN_BUILD'])
    return core_dir(root) / 'build-links'


def rel(path):
    return os.path.relpath(Path(path).resolve(), ROOT)


TLA_TREES = ('components', 'models')
SCOPE_KINDS = ('proved', 'linked')
ENV_VAR_RE = re.compile(r'^[A-Za-z_][A-Za-z0-9_]*=.*$')
TLA_STRIP_RE = re.compile(r'"((?:\\[\s\S]|[^"\\])*)(?:(")|(\\\Z)|\Z)|\\\*[^\n]*|\(\*')
TLA_BLOCK_RE = re.compile(r'\(\*|\*\)')
TLA_STR_ESC_RE = re.compile(r'\\[\s\S]|[^\n]')
TLA_MODULE_RE = re.compile(r'-{4,}\s*MODULE\s+[A-Za-z_][A-Za-z0-9_]*\s*-{4,}')
TLA_END_RE = re.compile(r'^[ \t]*={4,}[ \t]*$', re.MULTILINE)
LEAN_STRIP_RE = re.compile(
    r"(?<![A-Za-z0-9_'])'(?:\\(?:x[0-9A-Fa-f]{2}|u[0-9A-Fa-f]{4}|.)|[^'\\\n])'|\"(?:\\[\s\S]|[^\"\\])*(?:\"|\\\Z|\Z)|--[^\n]*|/-"
)
LEAN_BLOCK_RE = re.compile(r'/-|-/')


def library_dirs(root=ROOT, extra=None, existing_only=False):
    root = Path(root)
    comps = root / 'components'
    specs = [c / 'specs' for c in sorted(comps.iterdir()) if (c / 'specs').is_dir()] if comps.is_dir() else []
    cands = [root / 'lib', *specs]
    dirs = [str(d) for d in cands if not existing_only or d.is_dir()]
    if extra is not None:
        for d in extra.split(':'):
            if d and d not in dirs and (not existing_only or os.path.isdir(d)):
                dirs.append(d)
    return dirs


def tla_library(root=ROOT, extra=None):
    raw = os.environ.get('TLA_LIBRARY', '') if extra is None else extra
    return ':'.join(library_dirs(root, extra=raw))


def normalize_src_path(raw):
    p = raw.strip().replace('\\', '/')
    while p.startswith('./'):
        p = p[2:]
    if p.startswith('src/'):
        p = p[4:]
    return p


def iter_scope_rows(scope_path, skip_comments=False, errors='strict'):
    with open(scope_path, encoding='utf-8', errors=errors) as f:
        for lineno, raw in enumerate(f, 1):
            line = raw.strip()
            if not line or (skip_comments and line.startswith('#')):
                continue
            parts = line.split()
            kind = parts[0]
            if kind in SCOPE_KINDS and len(parts) >= 2:
                yield lineno, kind, parts[1], parts[2:], line
            else:
                yield lineno, None, '', [], line


def parse_scope_map(scope_path, normalize=False):
    files = {}
    for _, kind, raw_file, syms, _ in iter_scope_rows(scope_path):
        if kind is None:
            continue
        rel_file = normalize_src_path(raw_file) if normalize else raw_file.replace('\\', '/')
        if not syms:
            files[rel_file] = None
        elif files.get(rel_file, set()) is not None:
            files.setdefault(rel_file, set()).update(syms)
    return files


def iter_configs_txt(model_dir, errors='strict'):
    cfg_path = os.path.join(model_dir, 'link', 'configs.txt')
    if not os.path.isfile(cfg_path):
        return
    with open(cfg_path, encoding='utf-8', errors=errors) as f:
        for lineno, raw in enumerate(f, 1):
            parts = raw.split()
            if not parts:
                continue
            if len(parts) < 3:
                yield lineno, None, None, None, [], raw.strip()
            else:
                yield lineno, parts[0], parts[1], parts[2], parts[3:], raw.strip()


def parse_link_configs(model_dir, include_cal=False):
    allowed_kinds = ('link', 'cal') if include_cal else ('link',)
    rows = []
    seen = set()
    for _, name, kind, expected, extra, _ in iter_configs_txt(model_dir):
        if name is None or kind not in allowed_kinds or expected != 'match' or name in seen:
            continue
        seen.add(name)
        extra_env = {}
        for tok in extra:
            if ENV_VAR_RE.match(tok):
                k, v = tok.split('=', 1)
                extra_env[k] = v
        rows.append((name, extra_env))
    return rows


def blank_keep_nl(s):
    return '\n'.join(' ' * len(p) for p in s.split('\n')) if '\n' in s else ' ' * len(s)


def scan_nested_block(text, start, block_pat, open_tok):
    depth = 1
    j = start
    while depth > 0:
        bm = block_pat.search(text, j)
        if bm is None:
            return len(text)
        depth += 1 if bm.group(0) == open_tok else -1
        j = bm.end()
    return j


def _strip_nested_comments(text, pat, block_pat, open_tok, blank_str=False, keep_quotes=False, lean_interp=False):
    out = []
    last = 0
    pos = 0
    while True:
        m = pat.search(text, pos)
        if m is None:
            break
        i = m.start()
        if text[i] == '"':
            if not blank_str:
                pos = m.end()
                continue
            out.append(text[last:i])
            if keep_quotes:
                inner = m.group(1)
                b = (
                    TLA_STR_ESC_RE.sub(lambda mm: '  ' if len(mm.group(0)) == 2 else ' ', inner)
                    if '\\' in inner
                    else blank_keep_nl(inner)
                )
                tail = '"' if m.group(2) is not None else (' ' if m.group(3) is not None else '')
                out.append('"' + b + tail)
            elif lean_interp and i >= 2 and text.startswith('s!', i - 2):
                out.append(re.sub(r'(\{[^{}"]*\})|[^\n]', lambda x: x.group(1) or ' ', m.group(0)))
            else:
                out.append(blank_keep_nl(m.group(0)))
            pos = last = m.end()
        elif text[i] == "'":
            if not blank_str:
                pos = m.end()
                continue
            out.append(text[last:i])
            out.append(' ' * (m.end() - i))
            pos = last = m.end()
        elif text.startswith(open_tok, i):
            out.append(text[last:i])
            j = scan_nested_block(text, m.end(), block_pat, open_tok)
            out.append(blank_keep_nl(text[i:j]))
            pos = last = j
        else:
            out.append(text[last:i])
            out.append(' ' * (m.end() - i))
            pos = last = m.end()
    if last == 0:
        return text
    out.append(text[last:])
    return ''.join(out)


def strip_tla_comments(text, module_only=False, blank_strings=False):
    if module_only:
        m_mod = TLA_MODULE_RE.search(text)
        if m_mod:
            text = text[m_mod.end():]
            m_end = TLA_END_RE.search(text)
            if m_end:
                text = text[:m_end.start()]
    return _strip_nested_comments(
        text, TLA_STRIP_RE, TLA_BLOCK_RE, '(*', blank_str=blank_strings, keep_quotes=blank_strings
    )


def strip_lean_comments(text, blank_strings=False):
    return _strip_nested_comments(
        text, LEAN_STRIP_RE, LEAN_BLOCK_RE, '/-', blank_str=blank_strings, lean_interp=blank_strings
    )


def targets(root=ROOT):
    root = str(root)
    found = []
    for tree in TLA_TREES:
        base = os.path.join(root, tree)
        for name in sorted(os.listdir(base)) if os.path.isdir(base) else []:
            if os.path.isfile(os.path.join(base, name, 'cfgs.py')):
                found.append(('tla', name, os.path.join(base, name), os.path.join(base, name)))
    base = os.path.join(root, 'lean')
    for name in sorted(os.listdir(base)) if os.path.isdir(base) else []:
        for sub in (os.path.join(base, name, 'lean'), os.path.join(base, name)):
            if os.path.isfile(os.path.join(sub, 'lakefile.toml')) or os.path.isfile(os.path.join(sub, 'lakefile.lean')):
                found.append(('lean', name, sub, os.path.join(base, name)))
                break
    return found


def model_dir(name, root=ROOT):
    name = name.rstrip('/')
    direct = os.path.join(str(root), name)
    if '/' in name and os.path.isdir(direct):
        return direct
    for _, n, _, base in targets(root):
        if n == name:
            return base
    for tree in (*TLA_TREES, 'lean'):
        cand = os.path.join(str(root), tree, name)
        if os.path.isdir(cand):
            return cand
    return os.path.join(str(root), 'models', name)

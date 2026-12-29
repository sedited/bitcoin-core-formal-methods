#!/usr/bin/env python3
import argparse
import bisect
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tomllib

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

import repo

LAYERS = ('lean', 'components', 'models')
OWNED_KINDS = VALID_KINDS = repo.SCOPE_KINDS
SKIP_DIRS = {'.lake', 'out', '.git', '__pycache__'}
CPP_EXTS = {'.cpp', '.cc', '.cxx', '.c', '.h', '.hpp', '.hxx'}
CPP_HEADER_EXTS = {'.h', '.hpp', '.hxx'}
CPP_INCLUDE_RE = re.compile(r'^\s*#\s*include\s*([<"])([^>"]+)[>"]')

CPP_NON_FUNC_KEYWORDS = {
    'if',
    'for',
    'while',
    'switch',
    'catch',
    'return',
    'sizeof',
    'alignof',
    'decltype',
    'static_assert',
    'noexcept',
    'throw',
    'delete',
    'new',
    'case',
    'else',
    'do',
    'try',
    'namespace',
    'class',
    'struct',
    'union',
    'enum',
    'typedef',
    'using',
    'template',
    'typename',
    'requires',
    'concept',
    'extern',
    'assert',
    'Assume',
    'Assert',
    'CHECK_NONFATAL',
    'LOCK',
    'LOCK2',
    'TRY_LOCK',
    'WITH_LOCK',
    'GUARDED_BY',
    'EXCLUSIVE_LOCKS_REQUIRED',
    'LOCKS_EXCLUDED',
    'NO_THREAD_SAFETY_ANALYSIS',
    'CLANG_DIAGNOSTIC_IGNORE',
    'STRPRINTF',
    'LogPrintf',
    'LogDebug',
    'LogWarning',
    'LogError',
    'LogInfo',
    'LogTrace',
}

OPERATOR_SIG_RE = re.compile(
    r'((?:[A-Za-z_][A-Za-z0-9_]*(?:<[^<>]*>)?::)*'
    r'operator\s*(?:\(\)|\[\]|<<=|>>=|<=|>=|==|!=|<=>|&&|\|\||->\*|->|'
    r'\+\+|--|\+=|-=|\*=|/=|%=|&=|\|=|\^=|<<|>>|[+\-*/%^&|~!=<>]))\s*\('
)

TLA_INSTANCE_RE = re.compile(r'\b(?:LOCAL\s+)?INSTANCE\s+([A-Za-z_][A-Za-z0-9_]*)')
TLA_EXTENDS_RE = re.compile(
    r'\bEXTENDS\s+([A-Za-z_][A-Za-z0-9_]*(?:\s*,\s*[A-Za-z_][A-Za-z0-9_]*)*)'
)
LEAN_REQUIRE_RE = re.compile(
    r'\brequire\s+(?:«([^»]+)»|([A-Za-z_][A-Za-z0-9_.\-]*))\s+from\s+"([^"]+)"'
)
HUNK_HEADER_RE = re.compile(r'^@@\s+-(\d+)(?:,(\d+))?\s+\+(\d+)(?:,(\d+))?\s+@@(.*)$')
DIFF_GIT_RE = re.compile(r'^diff --git a/(.+?) b/(.+)$')
CPP_TYPE_DECL_RE = re.compile(r'^(?:class|struct|union|enum(?:\s+(?:class|struct))?)\b')
CPP_NS_RE = re.compile(r'^\s*(?:inline\s+)?namespace\b(.*)$', re.S)
CPP_USING_RE = re.compile(r'^\s*using\s+([A-Za-z_][A-Za-z0-9_]*)\s*=')
CPP_SERIALIZE_METHODS_RE = re.compile(r'\bSERIALIZE_METHODS\s*\(\s*([A-Za-z_][A-Za-z0-9_]*)\s*,')
CPP_DECL_SKIP_WORDS = {
    'return', 'if', 'else', 'for', 'while', 'switch', 'case', 'default', 'do', 'try', 'catch',
    'typedef', 'using', 'namespace', 'class', 'struct', 'union', 'enum', 'friend', 'public',
    'private', 'protected', 'static_assert', 'template', 'typename', 'requires', 'concept',
    'const', 'constexpr', 'static', 'inline', 'extern', 'mutable', 'volatile', 'virtual',
    'explicit', 'override', 'final', 'noexcept', 'auto', 'void', 'bool', 'char', 'short',
    'int', 'long', 'signed', 'unsigned', 'float', 'double', 'constinit', 'thread_local',
    'delete', 'new', 'throw', 'operator',
}
CPP_STMT_START_WORDS = {
    'return', 'throw', 'delete', 'goto', 'co_return', 'co_await', 'co_yield',
    'case', 'else', 'friend', 'using', 'typedef', 'namespace', 'class', 'struct',
    'enum', 'union',
}
CPP_LOCK_ATTR_RE = re.compile(
    r'\b(?:GUARDED_BY|PT_GUARDED_BY|ACQUIRED_AFTER|ACQUIRED_BEFORE|EXCLUSIVE_LOCKS_REQUIRED|'
    r'SHARED_LOCKS_REQUIRED|LOCKS_EXCLUDED|LOCK_RETURNED|NO_THREAD_SAFETY_ANALYSIS|'
    r'LIFETIMEBOUND|ATTR_WARN_UNUSED_RESULT)\b.*$',
    re.S,
)
CPP_CONST_LEADING_QUALS = {'inline', 'extern', 'static', 'constexpr', 'const', 'constinit', 'thread_local'}
CPP_CONST_REQ_QUALS = {'constexpr', 'const', 'static'}
CPP_STRIP_RE = re.compile(r'//[^\n]*|/\*|R"([^ ()\\\t\r\n]{0,16})\(|"(?:\\[\s\S]|[^"\\])*(?:"|\\\Z|\Z)|\'')
CPP_SQ_RE = re.compile(r"'(?:\\[\s\S]|[^'\\])*(?:'|\\\Z|\Z)")
CPP_STMT_DELIM_RE = re.compile(r'[;{}]')
DELIM_RES = {
    ('{', '}'): re.compile(r'[{}]'),
    ('(', ')'): re.compile(r'[()]'),
    ('<', '>'): re.compile(r'[<>]'),
}
HEX_DIGITS = '0123456789abcdefABCDEF'

_blank_keep_nl = repo.blank_keep_nl


def _sym_suffixes(s):
    out = [s]
    pos = s.find('::')
    while pos != -1:
        out.append(s[pos + 2:])
        pos = s.find('::', pos + 1)
    return out


class _SymbolEntries(list):
    def __init__(self, items):
        super().__init__(items)
        self._lookup = None

    def get_lookup(self):
        if self._lookup is None:
            raw_exact = set()
            raw_sufs = set()
            nt_exact = set()
            nt_sufs = set()
            has_wild = False
            for entry in self:
                d = entry[2]
                if d == '*':
                    has_wild = True
                raw_exact.add(d)
                raw_sufs.update(_sym_suffixes(d))
                d_nt = strip_template_args(d)
                nt_exact.add(d_nt)
                nt_sufs.update(_sym_suffixes(d_nt))
            self._lookup = (has_wild, raw_exact, raw_sufs, nt_exact, nt_sufs)
        return self._lookup


normalize_src_path = repo.normalize_src_path


def strip_template_args(sym):
    if '<' not in sym:
        return sym
    if 'operator' in sym:
        idx = sym.find('operator')
        head = strip_template_args(sym[:idx])
        return head + sym[idx:]
    out = []
    depth = 0
    for ch in sym:
        if ch == '<':
            depth += 1
        elif ch == '>' and depth > 0:
            depth -= 1
        elif depth == 0:
            out.append(ch)
    return ''.join(out)


def symbol_matches(declared, query):
    if declared == '*' or query == '*':
        return True
    if declared == query:
        return True
    if declared.endswith('::' + query) or query.endswith('::' + declared):
        return True
    if query.startswith(declared + '::') or f'::{declared}::' in query:
        return True
    d_nt = strip_template_args(declared)
    q_nt = strip_template_args(query)
    if d_nt == q_nt:
        return True
    if d_nt.endswith('::' + q_nt) or q_nt.endswith('::' + d_nt):
        return True
    if q_nt.startswith(d_nt + '::') or f'::{d_nt}::' in q_nt:
        return True
    return False


def discover_targets(root):
    root_path = Path(root)
    targets = []
    for layer in LAYERS:
        layer_dir = root_path / layer
        if not layer_dir.is_dir():
            continue
        for entry in sorted(layer_dir.iterdir(), key=lambda p: p.name):
            if not entry.is_dir() or entry.name.startswith('.') or entry.name in SKIP_DIRS:
                continue
            has_marker = (
                (entry / 'scope').is_file()
                or (entry / 'specs').is_dir()
                or (entry / 'lean').is_dir()
                or (entry / 'lakefile.toml').is_file()
                or (entry / 'lakefile.lean').is_file()
            )
            if has_marker:
                targets.append(f'{layer}/{entry.name}')
    return targets


def parse_scope_file(path):
    owned = []
    seen_owned = set()
    for lineno, kind, raw_file, syms, line in repo.iter_scope_rows(path, skip_comments=True):
        if kind is None:
            raise ValueError(f'{path}:{lineno}: invalid scope line: {line}')
        cpp_file = normalize_src_path(raw_file)
        for sym in (syms or ['*']):
            key = (cpp_file, sym, kind)
            if key not in seen_owned:
                seen_owned.add(key)
                owned.append({'file': cpp_file, 'symbol': sym, 'kind': kind})
    owned.sort(key=lambda e: (e['file'], e['symbol'], e['kind']))
    return owned


def strip_tla_comments(text):
    return repo.strip_tla_comments(text, module_only=True, blank_strings=True)


def strip_lean_comments(text):
    return repo.strip_lean_comments(text, blank_strings=False)


def parse_tla_deps(text):
    clean = strip_tla_comments(text)
    instances = []
    for m in TLA_INSTANCE_RE.finditer(clean):
        instances.append(m.group(1))
    extends = []
    for m in TLA_EXTENDS_RE.finditer(clean):
        for tok in m.group(1).split(','):
            name = tok.strip()
            if name:
                extends.append(name)
    return instances, extends


def parse_lakefile(path):
    p = Path(path)
    text = p.read_text(encoding='utf-8')
    reqs = []
    if p.suffix == '.toml':
        data = tomllib.loads(text)
        raw_reqs = data.get('require', [])
        if isinstance(raw_reqs, dict):
            raw_reqs = [raw_reqs]
        for entry in raw_reqs:
            if isinstance(entry, dict) and isinstance(entry.get('path'), str):
                reqs.append((str(entry.get('name', '')), entry['path']))
    elif p.suffix == '.lean':
        clean = strip_lean_comments(text)
        for m in LEAN_REQUIRE_RE.finditer(clean):
            req_name = m.group(1) or m.group(2) or ''
            reqs.append((req_name, m.group(3)))
    return reqs


def iter_tla_files(specs_dir):
    results = []
    for dirpath, dirnames, filenames in os.walk(specs_dir):
        dirnames[:] = sorted(d for d in dirnames if d not in SKIP_DIRS and not d.startswith('.'))
        for fn in sorted(filenames):
            if fn.endswith('.tla'):
                results.append(Path(dirpath) / fn)
    return results


def find_target_lakefiles(target_dir):
    found = []
    for candidate in (
        target_dir / 'lakefile.toml',
        target_dir / 'lakefile.lean',
        target_dir / 'lean' / 'lakefile.toml',
        target_dir / 'lean' / 'lakefile.lean',
    ):
        if candidate.is_file():
            found.append(candidate)
    return found


def resolve_target_for_path(root_resolved, target_set, resolved_path):
    try:
        rel = resolved_path.relative_to(root_resolved).as_posix()
    except ValueError:
        return None
    if rel in target_set:
        return rel
    if rel.endswith('/lean') and rel[:-5] in target_set:
        return rel[:-5]
    parts = rel.split('/')
    if len(parts) >= 2:
        cand = f'{parts[0]}/{parts[1]}'
        if cand in target_set:
            return cand
    return None


def build_graph(root):
    root_path = Path(root).resolve()
    target_ids = discover_targets(root_path)
    target_set = set(target_ids)

    targets = {}
    interfaces = {}
    all_tla_modules = {}
    owners_map = {}

    for tid in target_ids:
        layer, name = tid.split('/', 1)
        tdir = root_path / tid
        scope_path = tdir / 'scope'
        if scope_path.is_file():
            owned = parse_scope_file(scope_path)
        else:
            owned = []

        for entry in owned:
            key = f"{entry['file']}:{entry['symbol']}"
            owners_map.setdefault(key, set()).add(tid)

        target_interfaces = []
        specs_dir = tdir / 'specs'
        if specs_dir.is_dir():
            for tla_path in iter_tla_files(specs_dir):
                mod_name = tla_path.stem
                all_tla_modules.setdefault(mod_name, set()).add(tid)
                if mod_name.endswith('_If'):
                    interfaces[mod_name] = tid
                    target_interfaces.append(mod_name)

        lakefiles = find_target_lakefiles(tdir)
        lean_pkgs = sorted({lf.parent.relative_to(root_path).as_posix() for lf in lakefiles})

        targets[tid] = {
            'layer': layer,
            'name': name,
            'owned_symbols': owned,
            'interfaces': sorted(set(target_interfaces)),
            'lean_packages': lean_pkgs,
        }

    lib_dir = root_path / 'lib'
    lib_tla_files = {}
    if lib_dir.is_dir():
        for tla_path in iter_tla_files(lib_dir):
            mod_name = tla_path.stem
            lib_tid = f'lib/{mod_name}'
            all_tla_modules.setdefault(mod_name, set()).add(lib_tid)
            lib_tla_files[lib_tid] = tla_path
            targets[lib_tid] = {
                'layer': 'lib',
                'name': mod_name,
                'owned_symbols': [],
                'interfaces': [],
                'lean_packages': [],
            }

    tla_edge_set = set()
    tla_edges = []
    tla_sources = []
    for lib_tid, tla_path in sorted(lib_tla_files.items()):
        tla_sources.append((lib_tid, [tla_path]))
    for tid in target_ids:
        specs_dir = root_path / tid / 'specs'
        if specs_dir.is_dir():
            tla_sources.append((tid, iter_tla_files(specs_dir)))
    for tid, tla_list in tla_sources:
        for tla_path in tla_list:
            rel_file = tla_path.relative_to(root_path).as_posix()
            instances, extends = parse_tla_deps(tla_path.read_text(encoding='utf-8', errors='replace'))
            for kind, mods in (('INSTANCE', instances), ('EXTENDS', extends)):
                for mod_name in mods:
                    exporters = []
                    if mod_name in interfaces:
                        exporters = [interfaces[mod_name]]
                    elif mod_name in all_tla_modules:
                        cands = all_tla_modules[mod_name]
                        if tid not in cands:
                            exporters = sorted(cands)
                    for exporter in exporters:
                        if exporter == tid:
                            continue
                        ekey = (exporter, tid, mod_name, kind, rel_file)
                        if ekey not in tla_edge_set:
                            tla_edge_set.add(ekey)
                            tla_edges.append({
                                'from': exporter,
                                'to': tid,
                                'module': mod_name,
                                'kind': kind,
                                'file': rel_file,
                            })

    lake_edge_set = set()
    lake_edges = []
    for tid in target_ids:
        tdir = root_path / tid
        for lf in find_target_lakefiles(tdir):
            rel_lf = lf.relative_to(root_path).as_posix()
            for req_name, raw_path in parse_lakefile(lf):
                resolved = (lf.parent / raw_path).resolve()
                dep_target = resolve_target_for_path(root_path, target_set, resolved)
                if dep_target and dep_target != tid:
                    ekey = (dep_target, tid, req_name, raw_path, rel_lf)
                    if ekey not in lake_edge_set:
                        lake_edge_set.add(ekey)
                        lake_edges.append({
                            'from': dep_target,
                            'to': tid,
                            'require': req_name,
                            'path': raw_path,
                            'file': rel_lf,
                        })

    tla_edges.sort(key=lambda e: (e['from'], e['to'], e['module'], e['kind'], e['file']))
    lake_edges.sort(key=lambda e: (e['from'], e['to'], e['require'], e['path'], e['file']))
    sorted_interfaces = {k: interfaces[k] for k in sorted(interfaces)}
    sorted_owners = {k: sorted(v) for k, v in sorted(owners_map.items())}

    return {
        'targets': {k: targets[k] for k in sorted(targets)},
        'interfaces': sorted_interfaces,
        'tla_edges': tla_edges,
        'lake_edges': lake_edges,
        'owners': sorted_owners,
    }


def split_file_symbol(item):
    n = len(item)
    for i, ch in enumerate(item):
        if ch != ':':
            continue
        prev_colon = i > 0 and item[i - 1] == ':'
        next_colon = i + 1 < n and item[i + 1] == ':'
        if not prev_colon and not next_colon:
            return item[:i], item[i + 1:]
    return None, None


def resolve_core_src(core_src=None, root=None):
    p = Path(core_src) if core_src else repo.core_src(root or repo.ROOT)
    if core_src and (p / 'src').is_dir():
        p = p / 'src'
    return p.resolve() if p.is_dir() else None


def parse_cpp_includes(file_path, core_src_path):
    try:
        text = file_path.read_text(encoding='utf-8', errors='replace')
    except OSError:
        return []
    mp_inc = core_src_path / 'ipc' / 'libmultiprocess' / 'include'
    leveldb_root = core_src_path / 'leveldb'
    leveldb_inc = leveldb_root / 'include'
    univalue_inc = core_src_path / 'univalue' / 'include'
    secp_root = core_src_path / 'secp256k1'
    secp_inc = secp_root / 'include'
    secp_src = secp_root / 'src'
    minisketch_root = core_src_path / 'minisketch'
    minisketch_inc = minisketch_root / 'include'
    minisketch_src = minisketch_root / 'src'
    resolved_file = file_path.resolve()

    def is_under(root_dir):
        if not root_dir.is_dir():
            return False
        try:
            resolved_file.relative_to(root_dir.resolve())
            return True
        except ValueError:
            return False

    base_roots = (
        core_src_path,
        mp_inc,
        univalue_inc,
        secp_inc,
        secp_src,
        minisketch_inc,
        leveldb_inc,
        leveldb_root,
    )
    if is_under(leveldb_root):
        search_roots = (leveldb_root, leveldb_inc) + base_roots
    elif is_under(secp_root):
        search_roots = (secp_src, secp_inc) + base_roots
    elif is_under(minisketch_root):
        search_roots = (minisketch_src, minisketch_inc) + base_roots
    else:
        search_roots = base_roots
    search_roots = tuple(dict.fromkeys(search_roots))

    found = []
    seen = set()
    for line in text.splitlines():
        m = CPP_INCLUDE_RE.match(line)
        if not m:
            continue
        delim, inc_name = m.group(1), m.group(2).strip()
        if not inc_name:
            continue
        if delim == '"':
            candidates = (file_path.parent / inc_name,) + tuple(r / inc_name for r in search_roots)
        else:
            candidates = tuple(r / inc_name for r in search_roots) + (file_path.parent / inc_name,)
        for cand in candidates:
            if cand.is_file():
                resolved = cand.resolve()
                try:
                    rel = resolved.relative_to(core_src_path).as_posix()
                except ValueError:
                    continue
                if rel not in seen:
                    seen.add(rel)
                    found.append(rel)
                break
    return found


def collect_header_includers(graph, core_src_path):
    if core_src_path is None or not core_src_path.is_dir():
        return {}
    scoped_files = set()
    for meta in graph['targets'].values():
        for entry in meta['owned_symbols']:
            scoped_files.add(entry['file'])

    direct_cache = {}
    reverse_map = {}

    def direct_includes(rel_path):
        if rel_path not in direct_cache:
            fpath = core_src_path / rel_path
            direct_cache[rel_path] = parse_cpp_includes(fpath, core_src_path) if fpath.is_file() else []
        return direct_cache[rel_path]

    for sfile in sorted(scoped_files):
        if not (core_src_path / sfile).is_file():
            continue
        visited = set()
        stack = list(direct_includes(sfile))
        while stack:
            inc = stack.pop()
            if inc in visited:
                continue
            visited.add(inc)
            reverse_map.setdefault(inc, set()).add(sfile)
            for sub in direct_includes(inc):
                if sub not in visited:
                    stack.append(sub)

    return reverse_map


def targets_for_file(graph, norm_file):
    hits = set()
    for tid, meta in graph['targets'].items():
        if any(entry['file'] == norm_file for entry in meta['owned_symbols']):
            hits.add(tid)
    return hits


def match_item_hits(graph, item, reverse_includes=None):
    targets = graph['targets']
    cleaned = item.strip().replace('\\', '/').rstrip('/')
    while cleaned.startswith('./'):
        cleaned = cleaned[2:]
    if not cleaned:
        return set(), set()

    if cleaned in targets:
        return {cleaned}, set()

    if cleaned.startswith('lib/') and cleaned.endswith('.tla') and cleaned[:-4] in targets:
        return {cleaned[:-4]}, set()

    if cleaned.endswith('.tla') and '/' not in cleaned and f'lib/{cleaned[:-4]}' in targets:
        return {f'lib/{cleaned[:-4]}'}, set()

    by_name = {tid for tid, meta in targets.items() if meta['name'] == cleaned}
    if by_name:
        return by_name, set()

    raw_file, sym = split_file_symbol(cleaned)
    if raw_file is not None and sym:
        norm_file = normalize_src_path(raw_file)
        direct_hits = set()
        for tid, meta in targets.items():
            for entry in meta['owned_symbols']:
                if entry['file'] == norm_file and symbol_matches(entry['symbol'], sym):
                    direct_hits.add(tid)
                    break
        if not direct_hits:
            file_owners = targets_for_file(graph, norm_file)
            if file_owners:
                direct_hits.update(file_owners)
        extra_hits = set()
        if reverse_includes and norm_file in reverse_includes:
            extra_hits.update(targets_for_file(graph, norm_file) - direct_hits)
            for inc_file in reverse_includes[norm_file]:
                extra_hits.update(targets_for_file(graph, inc_file) - direct_hits)
        return direct_hits, extra_hits

    norm_file = normalize_src_path(cleaned)
    direct_hits = set()
    for tid, meta in targets.items():
        if any(entry['file'] == norm_file for entry in meta['owned_symbols']):
            direct_hits.add(tid)
    extra_hits = set()
    if reverse_includes and norm_file in reverse_includes:
        for inc_file in reverse_includes[norm_file]:
            extra_hits.update(targets_for_file(graph, inc_file) - direct_hits)
    return direct_hits, extra_hits


def item_references_header(item):
    cleaned = item.strip().replace('\\', '/').rstrip('/')
    raw_file, sym = split_file_symbol(cleaned)
    path_part = raw_file if (raw_file is not None and sym) else cleaned
    return Path(normalize_src_path(path_part)).suffix.lower() in CPP_HEADER_EXTS


def query_affected(graph, items, core_src=None, root=None):
    reverse_includes = None
    if any(item_references_header(it) for it in items):
        core_src_path = resolve_core_src(core_src, root)
        if core_src_path is not None:
            reverse_includes = collect_header_includers(graph, core_src_path)
        else:
            print(
                'warning: header include propagation skipped (set --core, BITCOIN_SRC, or BITCOIN_CORE)',
                file=sys.stderr,
            )

    direct = set()
    extra = set()
    for item in items:
        d_hits, e_hits = match_item_hits(graph, item, reverse_includes=reverse_includes)
        direct.update(d_hits)
        extra.update(e_hits)

    adj = {}
    for edge in graph['tla_edges']:
        adj.setdefault(edge['from'], set()).add(edge['to'])
    for edge in graph['lake_edges']:
        adj.setdefault(edge['from'], set()).add(edge['to'])

    seeds = direct | extra
    visited = set(seeds)
    queue = list(sorted(seeds))
    while queue:
        cur = queue.pop(0)
        for nxt in sorted(adj.get(cur, ())):
            if nxt not in visited:
                visited.add(nxt)
                queue.append(nxt)

    return {
        'queries': list(items),
        'direct': sorted(direct),
        'transitive': sorted(visited - direct),
        'affected': sorted(visited),
    }


def extract_trailing_qualified_ident(prefix):
    s = prefix.rstrip()
    if not s:
        return None
    end = len(s)
    i = end - 1
    if s[i] == '>':
        depth = 1
        i -= 1
        while i >= 0 and depth > 0:
            if s[i] == '>':
                depth += 1
            elif s[i] == '<':
                depth -= 1
            i -= 1
        if depth != 0:
            return None
        end = i + 1
    ident_end = i
    while i >= 0 and (s[i].isalnum() or s[i] == '_'):
        i -= 1
    if i == ident_end:
        return None
    if i >= 0 and s[i] == '~':
        i -= 1
    start = i + 1
    while start >= 2 and s[start - 2:start] == '::':
        j = start - 3
        if j >= 0 and s[j] == '>':
            depth = 1
            j -= 1
            while j >= 0 and depth > 0:
                if s[j] == '>':
                    depth += 1
                elif s[j] == '<':
                    depth -= 1
                j -= 1
            if depth != 0:
                break
        k = j
        while k >= 0 and (s[k].isalnum() or s[k] == '_'):
            k -= 1
        if k == j:
            break
        start = k + 1
    return s[start:end]


def has_top_level_equals(prefix):
    depth = 0
    for ch in prefix:
        if ch == '<':
            depth += 1
        elif ch == '>' and depth > 0:
            depth -= 1
        elif ch == '=' and depth == 0:
            return True
    return False


def parse_cpp_hunk_symbol(context):
    s = context.strip()
    if not s or s.startswith('#') or s.endswith(';') or '(' not in s:
        return None
    s = re.sub(r'\[\[[^\]]*\]\]', ' ', s).replace('(anonymous namespace)::', '').strip()
    m_op = OPERATOR_SIG_RE.search(s)
    if m_op:
        return re.sub(r'operator\s+', 'operator', m_op.group(1))
    prefix = s.split('(', 1)[0].strip()
    if not prefix or has_top_level_equals(prefix):
        return None
    cand = extract_trailing_qualified_ident(prefix)
    if not cand:
        return None
    base = cand.rsplit('::', 1)[-1]
    if base in CPP_NON_FUNC_KEYWORDS:
        return None
    return cand


def strip_cpp_code(text):
    out = []
    last = 0
    pos = 0
    n = len(text)
    while True:
        m = CPP_STRIP_RE.search(text, pos)
        if m is None:
            break
        i = m.start()
        c0 = text[i]
        if c0 == '/':
            out.append(text[last:i])
            if text[i + 1] == '/':
                out.append(' ' * (m.end() - i))
                pos = last = m.end()
            else:
                end = text.find('*/', m.end())
                j = end + 2 if end != -1 else n
                out.append(_blank_keep_nl(text[i:j]))
                pos = last = j
        elif c0 == 'R':
            if i > 0 and (text[i - 1].isalnum() or text[i - 1] == '_'):
                pos = i + 1
                continue
            end_seq = ')' + m.group(1) + '"'
            end = text.find(end_seq, m.end())
            j = end + len(end_seq) if end != -1 else n
            out.append(text[last:i])
            out.append(_blank_keep_nl(text[i:j]))
            pos = last = j
        elif c0 == '"':
            out.append(text[last:i])
            out.append(_blank_keep_nl(m.group(0)))
            pos = last = m.end()
        else:
            prev_c = text[i - 1] if i > 0 else ''
            nx = text[i + 1] if i + 1 < n else ''
            if prev_c in HEX_DIGITS and nx in HEX_DIGITS:
                if not (i >= 2 and text[i - 2:i] == 'u8' and (i == 2 or not (text[i - 3].isalnum() or text[i - 3] == '_'))):
                    pos = i + 1
                    continue
            sm = CPP_SQ_RE.match(text, i)
            out.append(text[last:i])
            out.append(_blank_keep_nl(sm.group(0)))
            pos = last = sm.end()
    if last == 0:
        return text
    out.append(text[last:])
    return ''.join(out)


def blank_cpp_preproc(clean):
    lines = clean.splitlines(keepends=True)
    out = []
    cont = False
    for ln in lines:
        if cont or ln.lstrip().startswith('#'):
            nl = '\n' if ln.endswith('\n') else ''
            body = ln[:-1] if nl else ln
            cont = body.rstrip().endswith('\\')
            out.append(' ' * len(body) + nl)
        else:
            out.append(ln)
    return ''.join(out)


def find_matching_delim(text, idx, open_c, close_c):
    pat = DELIM_RES.get((open_c, close_c))
    if pat is None:
        pat = re.compile(f'[{re.escape(open_c)}{re.escape(close_c)}]')
    depth = 0
    for m in pat.finditer(text, idx):
        depth += 1 if m.group(0) == open_c else -1
        if depth == 0:
            return m.start()
    return -1


def skip_ctor_init_list(text, pos):
    n = len(text)
    i = pos
    while i < n:
        c = text[i]
        if c.isspace() or c == ',':
            i += 1
            continue
        if c == '(':
            end_p = find_matching_delim(text, i, '(', ')')
            if end_p < 0:
                return -1
            i = end_p + 1
            continue
        if c == '<':
            end_a = find_matching_delim(text, i, '<', '>')
            if end_a < 0:
                return -1
            i = end_a + 1
            continue
        if c == '{':
            prev_i = i - 1
            while prev_i >= pos and text[prev_i].isspace():
                prev_i -= 1
            if prev_i >= pos and (text[prev_i].isalnum() or text[prev_i] in '_>'):
                end_b = find_matching_delim(text, i, '{', '}')
                if end_b < 0:
                    return -1
                i = end_b + 1
                continue
            return i
        if c == ';':
            return -1
        i += 1
    return -1


def strip_cpp_for_braces(text):
    return strip_cpp_code(text)


def build_line_offsets(text):
    offs = [0]
    pos = text.find('\n')
    while pos != -1:
        offs.append(pos + 1)
        pos = text.find('\n', pos + 1)
    return offs


def pos_to_line(offs, pos):
    return bisect.bisect_right(offs, pos)


def find_top_level_char(s, target):
    p = 0
    a = 0
    b = 0
    for i, ch in enumerate(s):
        if p == 0 and a == 0 and b == 0 and ch == target:
            return i
        if ch == '(':
            p += 1
        elif ch == ')':
            p = max(0, p - 1)
        elif ch == '<':
            a += 1
        elif ch == '>':
            a = max(0, a - 1)
        elif ch == '[':
            b += 1
        elif ch == ']':
            b = max(0, b - 1)
    return -1


def strip_cpp_attrs_and_labels(s):
    s = re.sub(r'\[\[[^\]]*\]\]', ' ', s)
    s = re.sub(r'^\s*(?:(?:public|private|protected)\s*:\s*)+', '', s)
    return s.strip()


def strip_leading_template(s):
    s = s.strip()
    while s.startswith('template'):
        rest = s[8:].lstrip()
        if not rest.startswith('<'):
            break
        end_a = find_matching_delim(rest, 0, '<', '>')
        if end_a < 0:
            break
        s = rest[end_a + 1:].lstrip()
        if s.startswith('requires'):
            nl = s.find('\n')
            if nl >= 0:
                s = s[nl + 1:].lstrip()
    return s


def qualify_cpp_sym(scope_stack, sym):
    if not sym:
        return sym
    if sym.startswith('::'):
        return sym[2:]
    prefix_parts = [nm for _, nm in scope_stack if nm]
    if not prefix_parts:
        return sym
    prefix = '::'.join(prefix_parts)
    if sym.startswith(prefix + '::'):
        return sym
    if '::' in sym:
        first = sym.split('::', 1)[0]
        if first in prefix_parts:
            idx = prefix_parts.index(first)
            head = '::'.join(prefix_parts[:idx])
            return f'{head}::{sym}' if head else sym
    return f'{prefix}::{sym}'


def parse_cpp_func_name_from_hdr(hdr):
    s = strip_leading_template(strip_cpp_attrs_and_labels(hdr))
    if not s:
        return None
    s = re.sub(r'\b__attribute__\s*\(\([^)]*\)\)', ' ', s)
    m_op = OPERATOR_SIG_RE.search(s)
    if m_op:
        return re.sub(r'operator\s+', 'operator', m_op.group(1))
    p_idx = find_top_level_char(s, '(')
    if p_idx < 0:
        return None
    pre = s[:p_idx].strip()
    if not pre or has_top_level_equals(pre):
        return None
    cand = extract_trailing_qualified_ident(pre)
    if not cand:
        return None
    base = cand.rsplit('::', 1)[-1]
    if base in CPP_NON_FUNC_KEYWORDS:
        return None
    return cand


def parse_cpp_var_name_from_stmt(stmt):
    s = strip_leading_template(strip_cpp_attrs_and_labels(stmt))
    if not s:
        return None
    eq_idx = find_top_level_char(s, '=')
    if eq_idx >= 0:
        s = s[:eq_idx].strip()
    s = CPP_LOCK_ATTR_RE.sub('', s).strip()
    while s.endswith(']'):
        d = 0
        j = len(s) - 1
        matched = False
        while j >= 0:
            if s[j] == ']':
                d += 1
            elif s[j] == '[':
                d -= 1
                if d == 0:
                    s = s[:j].rstrip()
                    matched = True
                    break
            j -= 1
        if not matched:
            break
    if not s or '(' in s:
        return None
    cand = extract_trailing_qualified_ident(s)
    if not cand:
        return None
    base = cand.rsplit('::', 1)[-1]
    if base in CPP_DECL_SKIP_WORDS or base in CPP_NON_FUNC_KEYWORDS:
        return None
    before = s[:-len(cand)].strip()
    if not before:
        return None
    first_tok = re.match(r'[A-Za-z_][A-Za-z0-9_]*', before)
    if first_tok and first_tok.group(0) in CPP_STMT_START_WORDS:
        return None
    return cand


def index_cpp_symbols_text(raw, is_header=False):
    offs = build_line_offsets(raw)
    clean = strip_cpp_code(raw)
    entries = []
    for m in re.finditer(r'^[ \t]*#[ \t]*define[ \t]+([A-Za-z_][A-Za-z0-9_]*)', clean, re.M):
        sl = pos_to_line(offs, m.start())
        el = sl
        pos = m.end()
        while True:
            nl = raw.find('\n', pos)
            if nl == -1:
                break
            if raw[pos:nl].rstrip().endswith('\\'):
                el += 1
                pos = nl + 1
            else:
                break
        entries.append((sl, el, m.group(1), 'macro'))

    code = blank_cpp_preproc(clean)
    i = 0
    stmt_start = 0
    scope_stack = []

    while True:
        m_ch = CPP_STMT_DELIM_RE.search(code, i)
        if m_ch is None:
            break
        i = m_ch.start()
        ch = m_ch.group(0)
        if '(' in code[stmt_start:i]:
            open_p = -1
            p_depth = 0
            for pm in DELIM_RES[('(', ')')].finditer(code, stmt_start, i):
                if pm.group(0) == '(':
                    if p_depth == 0:
                        open_p = pm.start()
                    p_depth += 1
                elif p_depth > 0:
                    p_depth -= 1
                    if p_depth == 0:
                        open_p = -1
            if open_p >= 0:
                close_p = find_matching_delim(code, open_p, '(', ')')
                if close_p > i:
                    i = close_p + 1
                    continue
        if ch == '{':
            stmt = code[stmt_start:i]
            stmt_s = stmt.strip()
            nz = stmt_start + (len(stmt) - len(stmt.lstrip())) if stmt_s else i
            sl = pos_to_line(offs, nz)

            m_ns = CPP_NS_RE.match(strip_cpp_attrs_and_labels(stmt_s))
            if m_ns and '(' not in stmt_s and '=' not in stmt_s:
                ns_rest = m_ns.group(1).strip()
                ns_nm = ns_rest if re.match(r'^[A-Za-z_][A-Za-z0-9_:]*$', ns_rest) else ''
                scope_stack.append(('ns', ns_nm))
                i += 1
                stmt_start = i
                continue

            if re.match(r'^\s*extern\b', stmt_s) and '(' not in stmt_s and '=' not in stmt_s:
                scope_stack.append(('ns', ''))
                i += 1
                stmt_start = i
                continue

            m_sm = CPP_SERIALIZE_METHODS_RE.search(stmt_s)
            if m_sm:
                end_i = find_matching_delim(code, i, '{', '}')
                if end_i < 0:
                    break
                cls_nm = m_sm.group(1)
                qsym = qualify_cpp_sym(scope_stack, 'SerializationOp')
                if not qsym.endswith(cls_nm + '::SerializationOp'):
                    qsym = f'{cls_nm}::SerializationOp'
                entries.append((sl, pos_to_line(offs, end_i), qsym, 'func'))
                i = end_i + 1
                stmt_start = i
                continue

            s_no_tpl = strip_leading_template(strip_cpp_attrs_and_labels(stmt_s))
            m_td = CPP_TYPE_DECL_RE.match(s_no_tpl)
            if m_td and find_top_level_char(s_no_tpl, '=') < 0 and find_top_level_char(s_no_tpl, '(') < 0:
                kw = m_td.group(0)
                rest_td = s_no_tpl[m_td.end():].strip()
                rest_td = re.sub(r'\[\[[^\]]*\]\]', ' ', rest_td).strip()
                cpos = re.search(r'(?<!:):(?!:)', rest_td)
                head_td = rest_td[:cpos.start()].strip() if cpos else rest_td
                head_td = re.sub(r'\bfinal\b', '', head_td).strip()
                tname = extract_trailing_qualified_ident(head_td) or ''
                if tname:
                    entries.append((sl, sl, qualify_cpp_sym(scope_stack, tname), 'type'))
                if kw.startswith('enum') and 'class' not in kw and 'struct' not in kw:
                    scope_stack.append(('enum', ''))
                else:
                    scope_stack.append(('type', tname))
                i += 1
                stmt_start = i
                continue

            in_enum = bool(scope_stack and scope_stack[-1][0] == 'enum')
            m_op_hdr = None if in_enum else OPERATOR_SIG_RE.search(stmt_s)
            if not m_op_hdr:
                eq_idx = find_top_level_char(stmt_s, '=')
                p_idx = find_top_level_char(stmt_s, '(')
                if in_enum or (eq_idx >= 0 and (p_idx < 0 or eq_idx < p_idx)) or p_idx < 0:
                    end_i = find_matching_delim(code, i, '{', '}')
                    if end_i < 0:
                        break
                    if not in_enum:
                        vname = parse_cpp_var_name_from_stmt(stmt_s)
                        if vname:
                            entries.append((sl, pos_to_line(offs, end_i), qualify_cpp_sym(scope_stack, vname), 'var'))
                    i = end_i + 1
                    stmt_start = i
                    continue

            if m_op_hdr:
                op_abs = code.find(m_op_hdr.group(0), stmt_start, i)
                p_abs = (op_abs + len(m_op_hdr.group(0)) - 1) if op_abs >= 0 else code.find('(', stmt_start, i)
            else:
                p_abs = code.find('(', stmt_start, i)
            p_close = find_matching_delim(code, p_abs, '(', ')') if p_abs >= 0 else -1
            body_start = i
            if p_close > 0:
                after_p = code[p_close + 1:i]
                colon_m = re.search(r'(?<!:):(?!:)', after_p)
                if colon_m:
                    bs = skip_ctor_init_list(code, p_close + 1 + colon_m.end())
                    if bs >= 0:
                        body_start = bs
            end_i = find_matching_delim(code, body_start, '{', '}')
            if end_i < 0:
                break
            fn_sym = parse_cpp_func_name_from_hdr(stmt_s)
            if fn_sym:
                m_lbl = re.match(r'^[\s]*(?:(?:public|private|protected)\s*:\s*)+', stmt)
                sig_off = stmt_start + (m_lbl.end() if m_lbl else (len(stmt) - len(stmt.lstrip())))
                sig_sl = pos_to_line(offs, sig_off)
                entries.append((sig_sl, pos_to_line(offs, end_i), qualify_cpp_sym(scope_stack, fn_sym), 'func'))
            i = end_i + 1
            stmt_start = i
            continue

        if ch == ';':
            stmt = code[stmt_start:i]
            stmt_s = stmt.strip()
            if stmt_s and not (scope_stack and scope_stack[-1][0] == 'enum'):
                m_lbl = re.match(r'^[\s]*(?:(?:public|private|protected)\s*:\s*)+', stmt)
                sig_off = stmt_start + (m_lbl.end() if m_lbl else (len(stmt) - len(stmt.lstrip())))
                sl = pos_to_line(offs, sig_off)
                el = pos_to_line(offs, i)
                s_clean = strip_cpp_attrs_and_labels(stmt_s)
                m_using = CPP_USING_RE.match(s_clean)
                if m_using:
                    entries.append((sl, el, qualify_cpp_sym(scope_stack, m_using.group(1)), 'type'))
                elif re.search(r'=\s*(?:default|delete)\s*$', s_clean):
                    fn_sym = parse_cpp_func_name_from_hdr(s_clean)
                    if fn_sym:
                        entries.append((sl, el, qualify_cpp_sym(scope_stack, fn_sym), 'func'))
                elif OPERATOR_SIG_RE.search(s_clean):
                    if is_header:
                        fn_sym = parse_cpp_func_name_from_hdr(s_clean)
                        if fn_sym:
                            entries.append((sl, el, qualify_cpp_sym(scope_stack, fn_sym), 'decl'))
                else:
                    s_no_lock = CPP_LOCK_ATTR_RE.sub('', s_clean).strip()
                    eq_idx = find_top_level_char(s_no_lock, '=')
                    p_idx = find_top_level_char(s_no_lock, '(')
                    if p_idx >= 0 and (eq_idx < 0 or p_idx < eq_idx):
                        if is_header:
                            fn_sym = parse_cpp_func_name_from_hdr(s_clean)
                            if fn_sym:
                                entries.append((sl, el, qualify_cpp_sym(scope_stack, fn_sym), 'decl'))
                    else:
                        vname = parse_cpp_var_name_from_stmt(s_clean)
                        if vname:
                            entries.append((sl, el, qualify_cpp_sym(scope_stack, vname), 'var'))
            i += 1
            stmt_start = i
            continue

        if ch == '}':
            if scope_stack:
                scope_stack.pop()
            i += 1
            stmt_start = i
            continue

    return _SymbolEntries(entries)


def index_cpp_symbols(file_path):
    p = Path(file_path)
    raw = p.read_text(encoding='utf-8', errors='replace')
    return index_cpp_symbols_text(raw, is_header=p.suffix.lower() in CPP_HEADER_EXTS)


def cpp_file_has_symbol(entries, sym):
    if isinstance(entries, _SymbolEntries):
        if sym == '*':
            return bool(entries)
        has_wild, raw_exact, raw_sufs, nt_exact, nt_sufs = entries.get_lookup()
        if has_wild:
            return True
        if sym in raw_sufs or any(qs in raw_exact for qs in _sym_suffixes(sym)):
            return True
        q_nt = strip_template_args(sym)
        if q_nt in nt_sufs or any(qs in nt_exact for qs in _sym_suffixes(q_nt)):
            return True
        return False
    if sym == '*':
        return bool(entries)
    q_nt = strip_template_args(sym)
    for entry in entries:
        d = entry[2]
        if d == '*' or d == sym or d.endswith('::' + sym) or sym.endswith('::' + d):
            return True
        d_nt = strip_template_args(d)
        if d_nt == q_nt or d_nt.endswith('::' + q_nt) or q_nt.endswith('::' + d_nt):
            return True
    return False


def parse_cpp_const_decl_line(raw_line):
    if not raw_line or raw_line[0].isspace():
        return None
    clean = strip_cpp_code(raw_line).strip()
    if not clean or clean.startswith('#'):
        return None
    s = re.sub(r'\[\[[^\]]*\]\]', ' ', clean).strip()
    tokens = re.findall(r'[A-Za-z_][A-Za-z0-9_]*', s)
    if len(tokens) < 2:
        return None
    leading = []
    for tok in tokens:
        if tok in CPP_CONST_LEADING_QUALS:
            leading.append(tok)
        else:
            break
    if not leading or not (set(leading) & CPP_CONST_REQ_QUALS):
        return None
    split_pos = len(s)
    for delim in ('=', '{', ';'):
        idx = find_top_level_char(s, delim)
        if 0 <= idx < split_pos:
            split_pos = idx
    p_idx = find_top_level_char(s, '(')
    if 0 <= p_idx < split_pos:
        return None
    return parse_cpp_var_name_from_stmt(s[:split_pos])


def extract_cpp_hunk_line_symbols(hunk_lines, prefixes=('+', '-')):
    found = set()
    for ln in hunk_lines:
        if not ln or ln[0] not in prefixes:
            continue
        raw = ln[1:]
        clean = strip_cpp_code(raw)
        if is_cpp_func_def_line(clean):
            sym = parse_cpp_hunk_symbol(clean)
            if sym:
                prefix = clean.split('(', 1)[0].strip()
                before = prefix[:-len(sym)].strip() if prefix.endswith(sym) else prefix
                first_tok = re.match(r'[A-Za-z_][A-Za-z0-9_]*', before)
                if not (first_tok and first_tok.group(0) in CPP_STMT_START_WORDS):
                    is_col0_qual = (not raw[:1].isspace()) and ('::' in sym)
                    parts = sym.split('::')
                    is_ctor_dtor = (
                        len(parts) >= 2 and (parts[-1] == parts[-2] or parts[-1].startswith('~'))
                    ) or sym.startswith('~')
                    if before or is_col0_qual or is_ctor_dtor or 'operator' in sym:
                        found.add(sym)
                        continue
        csym = parse_cpp_const_decl_line(raw)
        if csym:
            found.add(csym)
    return found


def is_cpp_func_def_line(raw_line):
    sym = parse_cpp_hunk_symbol(raw_line)
    if sym is None:
        return False
    prefix = raw_line.split('(', 1)[0].strip()
    if '.' in prefix or '->' in prefix:
        return False
    if '::' in sym:
        return True
    tokens = re.findall(r'[A-Za-z_][A-Za-z0-9_]*', strip_template_args(prefix))
    return len(tokens) >= 2


def hunk_crosses_function_boundary(hunk_lines):
    if not hunk_lines:
        return False
    old_lines = [ln[1:] for ln in hunk_lines if ln.startswith((' ', '-'))]
    new_lines = [ln[1:] for ln in hunk_lines if ln.startswith((' ', '+'))]
    for stream in (old_lines, new_lines):
        if not stream:
            continue
        clean_lines = strip_cpp_for_braces('\n'.join(stream)).splitlines()
        depth = 0
        saw_boundary_close = False
        saw_complete_block = False
        for raw_ln, clean_ln in zip(stream, clean_lines):
            is_ctrl_close = bool(re.match(r'^\s*\}\s*(?:else\b|catch\b|while\b)', clean_ln))
            is_col0_close = raw_ln.startswith('}') and not is_ctrl_close
            stripped = clean_ln.strip()
            if saw_boundary_close and ('{' in clean_ln or (stripped and not re.match(r'^\}+\s*;?$', stripped))):
                return True
            if saw_complete_block and is_cpp_func_def_line(raw_ln):
                return True
            if is_col0_close:
                saw_boundary_close = True
            for ch in clean_ln:
                if ch == '{':
                    depth += 1
                elif ch == '}':
                    depth -= 1
                    if depth < 0 and not is_ctrl_close:
                        saw_boundary_close = True
                    if depth == 0:
                        saw_complete_block = True
            if saw_boundary_close and '{' in clean_ln and not is_ctrl_close:
                return True
    return False


def parse_core_diff(diff_text, changed_files, core_src=None, file_reader=None):
    file_symbols = {}
    file_level = set()
    seen_hunk = set()
    cur_rel = None
    cur_is_cpp = False
    cur_hunk_sym = None
    cur_hunk_new_start = 0
    cur_hunk_new_count = 0
    cur_hunk_lines = []
    in_hunk = False
    core_src_path = Path(core_src) if core_src else None
    idx_cache = {}

    def get_file_index(rel):
        if rel not in idx_cache:
            if file_reader is not None:
                raw = file_reader(rel)
                if raw is not None:
                    idx_cache[rel] = index_cpp_symbols_text(
                        raw, is_header=Path(rel).suffix.lower() in CPP_HEADER_EXTS
                    )
                else:
                    idx_cache[rel] = None
            elif core_src_path is not None:
                fpath = core_src_path / rel
                idx_cache[rel] = index_cpp_symbols(fpath) if fpath.is_file() else None
            else:
                idx_cache[rel] = None
        return idx_cache[rel]

    def flush_hunk():
        nonlocal cur_hunk_sym, cur_hunk_new_start, cur_hunk_new_count, cur_hunk_lines, in_hunk
        if not in_hunk or cur_rel is None:
            cur_hunk_sym = None
            cur_hunk_new_start = 0
            cur_hunk_new_count = 0
            cur_hunk_lines = []
            in_hunk = False
            return
        entries = get_file_index(cur_rel)
        if entries is not None:
            matched = set()
            unmapped = False
            if cur_hunk_new_count > 0:
                changed_lines = range(cur_hunk_new_start, cur_hunk_new_start + cur_hunk_new_count)
            else:
                changed_lines = [cur_hunk_new_start] if cur_hunk_new_start > 0 else []
            for ln in changed_lines:
                hits = [e[2] for e in entries if e[3] != 'type' and e[0] <= ln <= e[1]]
                if hits:
                    matched.update(hits)
                else:
                    unmapped = True
            matched.update(extract_cpp_hunk_line_symbols(cur_hunk_lines, prefixes=('-',)))
            if unmapped or not matched:
                file_level.add(cur_rel)
            else:
                file_symbols.setdefault(cur_rel, set()).update(matched)
        elif cur_hunk_sym is None or hunk_crosses_function_boundary(cur_hunk_lines):
            file_level.add(cur_rel)
        else:
            syms = file_symbols.setdefault(cur_rel, set())
            syms.add(cur_hunk_sym)
            syms.update(extract_cpp_hunk_line_symbols(cur_hunk_lines))
        cur_hunk_sym = None
        cur_hunk_new_start = 0
        cur_hunk_new_count = 0
        cur_hunk_lines = []
        in_hunk = False

    for line in diff_text.splitlines():
        m_diff = DIFF_GIT_RE.match(line)
        if m_diff:
            flush_hunk()
            old_path, raw_path = m_diff.group(1), m_diff.group(2)
            if old_path != raw_path and old_path.startswith('src/'):
                file_level.add(old_path[4:])
            if raw_path.startswith('src/'):
                cur_rel = raw_path[4:]
                cur_is_cpp = Path(cur_rel).suffix.lower() in CPP_EXTS
            else:
                cur_rel = None
                cur_is_cpp = False
            continue
        if cur_rel is None or not cur_is_cpp:
            continue
        m_hunk = HUNK_HEADER_RE.match(line)
        if m_hunk:
            flush_hunk()
            seen_hunk.add(cur_rel)
            cur_hunk_new_start = int(m_hunk.group(3))
            cur_hunk_new_count = int(m_hunk.group(4)) if m_hunk.group(4) is not None else 1
            cur_hunk_sym = parse_cpp_hunk_symbol(m_hunk.group(5))
            cur_hunk_lines = []
            in_hunk = True
            continue
        if in_hunk and line.startswith((' ', '+', '-')) and not line.startswith(('+++ ', '--- ')):
            cur_hunk_lines.append(line)

    flush_hunk()

    all_src_rels = set()
    for raw in changed_files:
        p = raw.strip().replace('\\', '/')
        if p.startswith('src/'):
            all_src_rels.add(p[4:])
    all_src_rels.update(file_level)

    queries = []
    seen_q = set()
    for rel in sorted(all_src_rels):
        if rel in file_level or rel not in seen_hunk or not file_symbols.get(rel):
            if rel not in seen_q:
                seen_q.add(rel)
                queries.append(rel)
        else:
            for sym in sorted(file_symbols[rel]):
                q = f'{rel}:{sym}'
                if q not in seen_q:
                    seen_q.add(q)
                    queries.append(q)
    return queries


def normalize_git_range(core_dir, git_range):
    raw = git_range.strip()
    if not raw:
        raise RuntimeError('empty git range')
    if '..' in raw:
        return raw
    p_parent = subprocess.run(
        ['git', '-C', str(core_dir), 'rev-parse', '--verify', '--quiet', f'{raw}^'],
        capture_output=True,
        text=True,
        check=False,
    )
    if p_parent.returncode == 0:
        return f'{raw}^..{raw}'
    p_commit = subprocess.run(
        ['git', '-C', str(core_dir), 'rev-parse', '--verify', '--quiet', f'{raw}^{{commit}}'],
        capture_output=True,
        text=True,
        check=False,
    )
    if p_commit.returncode == 0:
        p_empty = subprocess.run(
            ['git', '-C', str(core_dir), 'hash-object', '-t', 'tree', '/dev/null'],
            capture_output=True,
            text=True,
            check=True,
        )
        return f'{p_empty.stdout.strip()}..{raw}'
    raise RuntimeError(f'invalid git commit or range: {raw}')


def range_end_rev(git_range):
    for sep in ('...', '..'):
        if sep in git_range:
            return git_range.split(sep, 1)[1] or 'HEAD'
    return None


def run_core_diff(core_dir, git_range):
    core_path = Path(core_dir)
    if not core_path.is_dir():
        raise RuntimeError(f'Bitcoin Core directory not found: {core_path}')
    resolved_range = normalize_git_range(core_path, git_range)
    p_names = subprocess.run(
        ['git', '-C', str(core_path), 'diff', '--name-only', resolved_range],
        capture_output=True,
        text=True,
        check=False,
    )
    if p_names.returncode != 0:
        raise RuntimeError(p_names.stderr.strip() or f'git diff --name-only failed ({p_names.returncode})')
    changed_files = [ln.strip() for ln in p_names.stdout.splitlines() if ln.strip()]

    p_diff = subprocess.run(
        ['git', '-C', str(core_path), 'diff', '-U0', resolved_range],
        capture_output=True,
        text=True,
        check=False,
    )
    if p_diff.returncode != 0:
        raise RuntimeError(p_diff.stderr.strip() or f'git diff -U0 failed ({p_diff.returncode})')
    end_rev = range_end_rev(resolved_range)

    def read_at_end(rel):
        p_show = subprocess.run(
            ['git', '-C', str(core_path), 'show', f'{end_rev}:src/{rel}'],
            capture_output=True,
            check=False,
        )
        if p_show.returncode != 0:
            return None
        return p_show.stdout.decode('utf-8', errors='replace')

    queries = parse_core_diff(
        p_diff.stdout,
        changed_files,
        core_src=core_path / 'src',
        file_reader=read_at_end if end_rev else None,
    )
    return changed_files, queries


def validate_cli_items(graph, items, core_src=None, root=None):
    if not items:
        return
    targets = graph['targets']
    root_path = Path(root).resolve() if root else default_repo_root()
    core_src_path = resolve_core_src(core_src, root_path)
    idx_cache = {}
    for item in items:
        cleaned = item.strip().replace('\\', '/').rstrip('/')
        while cleaned.startswith('./'):
            cleaned = cleaned[2:]
        if not cleaned:
            raise ValueError('empty query item')
        if cleaned in targets:
            continue
        if cleaned.startswith('lib/') and cleaned.endswith('.tla') and cleaned[:-4] in targets:
            continue
        if cleaned.endswith('.tla') and '/' not in cleaned and f'lib/{cleaned[:-4]}' in targets:
            continue
        if any(meta['name'] == cleaned for meta in targets.values()):
            continue
        raw_file, sym = split_file_symbol(cleaned)
        if raw_file is not None and sym:
            norm_file = normalize_src_path(raw_file)
            in_graph = bool(targets_for_file(graph, norm_file))
            fpath = (core_src_path / norm_file) if core_src_path is not None else None
            if core_src_path is not None:
                if not fpath.is_file() and not in_graph:
                    raise ValueError(f'unknown file: {raw_file}')
                if sym != '*':
                    scoped_hit = any(
                        entry['file'] == norm_file and symbol_matches(entry['symbol'], sym)
                        for meta in targets.values()
                        for entry in meta['owned_symbols']
                    )
                    if not scoped_hit and fpath.is_file():
                        if norm_file not in idx_cache:
                            idx_cache[norm_file] = index_cpp_symbols(fpath)
                        entries = idx_cache[norm_file]
                        if not cpp_file_has_symbol(entries, sym):
                            raise ValueError(f"unknown symbol '{sym}' in {norm_file}")
            elif not in_graph and Path(norm_file).suffix.lower() not in CPP_EXTS:
                raise ValueError(f'unknown file: {raw_file}')
            continue
        norm_file = normalize_src_path(cleaned)
        if targets_for_file(graph, norm_file) or (root_path / cleaned).is_file():
            continue
        if core_src_path is not None:
            if (core_src_path / norm_file).is_file() or (core_src_path.parent / cleaned).is_file():
                continue
        elif Path(norm_file).suffix.lower() in CPP_EXTS:
            continue
        if '..' in cleaned or re.fullmatch(r'[0-9a-fA-F]{7,40}', cleaned):
            raise ValueError(f'unknown target or file: {item} (use --core-diff for commits/ranges)')
        raise ValueError(f'unknown target or file: {item}')


def format_graph_text(graph):
    lines = [
        f"targets: {len(graph['targets'])}",
        f"interfaces: {len(graph['interfaces'])}",
        f"tla_edges: {len(graph['tla_edges'])}",
        f"lake_edges: {len(graph['lake_edges'])}",
        f"owners: {len(graph['owners'])}",
    ]
    return '\n'.join(lines)


def format_affected_text(result):
    lines = []
    if not result['direct'] and not result['transitive']:
        return '(none)'
    lines.append('direct:')
    if result['direct']:
        for t in result['direct']:
            lines.append(f'  {t}')
    else:
        lines.append('  (none)')
    lines.append('transitive:')
    if result['transitive']:
        for t in result['transitive']:
            lines.append(f'  {t}')
    else:
        lines.append('  (none)')
    return '\n'.join(lines)


def default_repo_root():
    return Path(__file__).resolve().parent.parent


def build_arg_parser():
    parser = argparse.ArgumentParser(prog='dep_graph.py')
    parser.add_argument('--root', default=None)
    parser.add_argument('--format', choices=('text', 'json'), default='text')
    parser.add_argument('--affected', action='extend', nargs='+', default=[])
    parser.add_argument('--core-diff', default=None)
    parser.add_argument('--core', default=None)
    parser.add_argument('items', nargs='*')
    return parser


def main(argv=None):
    parser = build_arg_parser()
    args = parser.parse_args(argv)
    root = Path(args.root).resolve() if args.root else default_repo_root()
    fmt = args.format

    graph = build_graph(root)
    cli_items = list(args.affected) + list(args.items)
    try:
        validate_cli_items(graph, cli_items, core_src=args.core, root=root)
    except ValueError as exc:
        print(f'error: {exc}', file=sys.stderr)
        return 1
    query_items = list(cli_items)
    core_diff_info = None

    if args.core_diff is not None:
        core_dir = args.core or str(repo.core_dir(root))
        try:
            changed_files, diff_queries = run_core_diff(core_dir, args.core_diff)
        except RuntimeError as exc:
            print(f'error: {exc}', file=sys.stderr)
            return 1
        query_items.extend(diff_queries)
        core_diff_info = {
            'range': args.core_diff,
            'changed_files': changed_files,
            'queries': diff_queries,
        }

    if query_items or core_diff_info is not None:
        result = query_affected(graph, query_items, core_src=args.core, root=root)
        if core_diff_info is not None:
            result['core_diff'] = core_diff_info
        if fmt == 'json':
            print(json.dumps(result, indent=2, sort_keys=True))
        else:
            print(format_affected_text(result))
        return 0

    if fmt == 'json':
        print(json.dumps(graph, indent=2, sort_keys=True))
    else:
        print(format_graph_text(graph))
    return 0


if __name__ == '__main__':
    raise SystemExit(main())

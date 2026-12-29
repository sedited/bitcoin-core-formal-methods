import argparse
import concurrent.futures
import glob
import hashlib
import json
import os
import re
import shlex
import shutil
import signal
import subprocess
import sys
import tempfile
import threading
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

import repo

CPP_INCLUDE_RE = re.compile(r'^\s*#\s*include\s*([<"])([^>"]+)[>"]')
CPP_SRC_EXTS = ('.cpp', '.cc', '.cxx', '.c')
CPP_SCAN_SKIP_DIRS = {
    'test', 'bench', 'qt', 'fuzz', 'secp256k1', 'univalue', 'leveldb', 'minisketch', 'crc32c', '.git',
}
CPP_MAIN_RE = re.compile(r'\bint\s+main\s*\(')


def parse_cpp_includes_in_file(fpath, core_src):
    try:
        with open(fpath, encoding='utf-8', errors='replace') as f:
            text = f.read()
    except OSError:
        return []
    core_real = os.path.realpath(core_src)
    parent = os.path.dirname(os.path.realpath(fpath))
    mp_inc = os.path.join(core_real, 'ipc', 'libmultiprocess', 'include')
    found = []
    seen = set()
    for ln in text.splitlines():
        m = CPP_INCLUDE_RE.match(ln)
        if not m:
            continue
        delim, inc = m.group(1), m.group(2).strip()
        if not inc:
            continue
        if delim == '"':
            cands = (os.path.join(parent, inc), os.path.join(core_real, inc), os.path.join(mp_inc, inc))
        else:
            cands = (os.path.join(core_real, inc), os.path.join(mp_inc, inc), os.path.join(parent, inc))
        for cand in cands:
            if os.path.isfile(cand):
                rc = os.path.realpath(cand)
                try:
                    rel = os.path.relpath(rc, core_real).replace('\\', '/')
                except ValueError:
                    continue
                if rel.startswith('..'):
                    continue
                if rel not in seen:
                    seen.add(rel)
                    found.append(rel)
                break
    return found


def file_includes_header(rel_src, target_header, core_src, cache):
    visited = set()
    stack = [rel_src]
    while stack:
        cur = stack.pop()
        if cur in visited:
            continue
        visited.add(cur)
        if cur not in cache:
            full = os.path.join(core_src, cur)
            cache[cur] = parse_cpp_includes_in_file(full, core_src) if os.path.isfile(full) else []
        for inc in cache[cur]:
            if inc == target_header:
                return True
            if inc not in visited:
                stack.append(inc)
    return False


def companion_cpp_candidates(rel_header, core_src):
    stem, _ = os.path.splitext(rel_header)
    out = []
    for ext in CPP_SRC_EXTS:
        cand = stem + ext
        if os.path.isfile(os.path.join(core_src, cand)):
            out.append(cand)
    return out


def collect_model_candidate_srcs(rel_header, core_src, model_dir):
    cands = set(companion_cpp_candidates(rel_header, core_src))
    if not model_dir or not os.path.isdir(model_dir):
        return cands
    scope_path = os.path.join(model_dir, 'scope')
    if os.path.isfile(scope_path):
        with open(scope_path, encoding='utf-8', errors='replace') as f:
            for raw in f:
                parts = raw.split()
                if len(parts) >= 2 and parts[1].endswith(CPP_SRC_EXTS):
                    rel = parts[1].replace('\\', '/')
                    if os.path.isfile(os.path.join(core_src, rel)):
                        cands.add(rel)
    build_sh = os.path.join(model_dir, 'link', 'fuzz_tlac_build.sh')
    if os.path.isfile(build_sh):
        with open(build_sh, encoding='utf-8', errors='replace') as f:
            txt = f.read()
        for m in re.finditer(r'([A-Za-z0-9_./-]+\.(?:cpp|cc|cxx|c))\b', txt):
            rel = m.group(1).replace('\\', '/')
            if os.path.isfile(os.path.join(core_src, rel)):
                cands.add(rel)
    link_dir = os.path.join(model_dir, 'link')
    if os.path.isdir(link_dir):
        for fn in sorted(os.listdir(link_dir)):
            if not fn.endswith(('.cpp', '.cc', '.cxx', '.c', '.h', '.hpp')):
                continue
            fpath = os.path.join(link_dir, fn)
            if not os.path.isfile(fpath):
                continue
            for inc in parse_cpp_includes_in_file(fpath, core_src):
                top = inc.split('/', 1)[0]
                if top in CPP_SCAN_SKIP_DIRS:
                    continue
                cands.update(companion_cpp_candidates(inc, core_src))
    return cands


def scan_core_candidate_srcs(core_src):
    cands = []
    core_real = os.path.realpath(core_src)
    for dp, dns, fns in os.walk(core_real):
        dns[:] = sorted(d for d in dns if d not in CPP_SCAN_SKIP_DIRS and not d.startswith('build'))
        for fn in sorted(fns):
            if not fn.endswith(CPP_SRC_EXTS):
                continue
            if fn.startswith('bitcoin') and dp == core_real:
                continue
            fpath = os.path.join(dp, fn)
            try:
                with open(fpath, encoding='utf-8', errors='replace') as f:
                    txt = f.read()
            except OSError:
                continue
            if CPP_MAIN_RE.search(txt):
                continue
            rel = os.path.relpath(fpath, core_real).replace('\\', '/')
            cands.append(rel)
    return cands


def harness_includes_header(model_dir, target, core_src, cache):
    link_dir = os.path.join(model_dir, 'link') if model_dir else ''
    if not link_dir or not os.path.isdir(link_dir):
        return False
    for fn in sorted(os.listdir(link_dir)):
        fpath = os.path.join(link_dir, fn)
        if not fn.endswith(('.cpp', '.cc', '.cxx', '.c', '.h', '.hpp')) or not os.path.isfile(fpath):
            continue
        for inc in parse_cpp_includes_in_file(fpath, core_src):
            if inc == target or file_includes_header(inc, target, core_src, cache):
                return True
    return False


def discover_header_dependents(rel_header, core_src, model_dir=None, hardcoded=None):
    target = rel_header.replace('\\', '/')
    deps = set(hardcoded or ())
    if not core_src or not os.path.isdir(core_src):
        return sorted(deps)
    cache = {}
    model_cands = collect_model_candidate_srcs(target, core_src, model_dir)
    for cand in sorted(model_cands):
        if file_includes_header(cand, target, core_src, cache):
            deps.add(cand)
    if model_dir is not None and (deps or harness_includes_header(model_dir, target, core_src, cache)):
        return sorted(deps)
    for cand in scan_core_candidate_srcs(core_src):
        if cand in deps:
            continue
        if file_includes_header(cand, target, core_src, cache):
            deps.add(cand)
    return sorted(deps)


def run_killpg(cmd, env=None, text=False, timeout=None, check=False):
    p = subprocess.Popen(
        cmd,
        env=env,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=text,
        start_new_session=True,
    )
    try:
        out, err = p.communicate(timeout=timeout)
    except BaseException:
        try:
            os.killpg(p.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass
        p.communicate()
        raise
    finally:
        try:
            os.killpg(p.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass
    if check and p.returncode != 0:
        raise subprocess.CalledProcessError(p.returncode, cmd, output=out, stderr=err)
    return subprocess.CompletedProcess(cmd, p.returncode, out, err)


def parse_scope(scope_path):
    return repo.parse_scope_map(scope_path)


_STRIP_CPP_RE = re.compile(
    r'//[^\n]*|/\*[\s\S]*?\*/|"(?:\\.|[^"\\\n])*"|(?<![A-Za-z0-9])\'(?:\\.|[^\'\\\n])*\'?'
)
_FILE_TEXT_CACHE = {}


def _blank_keep_newlines(m):
    s = m.group(0)
    if '\n' not in s:
        return ' ' * len(s)
    return ''.join('\n' if ch == '\n' else ' ' for ch in s)


def strip_comments_keep_lines(text):
    return _STRIP_CPP_RE.sub(_blank_keep_newlines, text)


def _read_cached_source(full_path):
    st = os.stat(full_path)
    key = (full_path, st.st_mtime_ns, st.st_size)
    cached = _FILE_TEXT_CACHE.get(key)
    if cached is not None:
        return cached
    with open(full_path, encoding='utf-8') as f:
        text = f.read()
    lines = text.splitlines()
    clean = strip_comments_keep_lines(text)
    clean_lines = clean.splitlines()
    val = (text, lines, clean, clean_lines)
    if len(_FILE_TEXT_CACHE) > 256:
        _FILE_TEXT_CACHE.clear()
    _FILE_TEXT_CACHE[key] = val
    return val


_SCOPE_CLASS_RE = re.compile(
    r'^(?:template\s*<[^;]*>\s*)?(class|struct|union)\s+'
    r'(?:(?:\[\[[^\]]*\]\]|alignas\s*\([^)]*\)|[A-Z][A-Z0-9_]+(?:\s*\([^)]*\))?)\s+)*'
    r'([A-Za-z_][A-Za-z0-9_:]*)'
    r'(?:\s+final)?(?:\s*:(?!:)[^{;]*)?\s*(?:\{|$)'
)
_SCOPE_NS_RE = re.compile(
    r'^(?:inline\s+)?namespace(?:\s+inline)?(?:\s+([A-Za-z_][A-Za-z0-9_:]*))?\s*(?:\{|$)'
)
_SCOPE_EXTERN_RE = re.compile(r'^extern\s*(?:\{|$)')
_DECL_BAD_PREV_KW = frozenset((
    'return', 'new', 'delete', 'case', 'throw', 'sizeof', 'decltype', 'alignof',
    'co_return', 'co_await', 'if', 'while', 'for', 'switch', 'else', 'catch',
))
_LOG_CALL_RE = re.compile(
    r'\b(?:LogPrintf|LogPrint|LogDebug|LogInfo|LogWarning|LogError|LogTrace|LogPrintLevel)\s*\('
)
_SKIP_LINE_TOKENS = (
    'assert(', 'Assert(', 'Assume(', 'static_assert(', 'VERIFY_CHECK(', 'ARG_CHECK(',
)


def _skip_balanced(text, pos, open_ch, close_ch, limit):
    depth = 0
    i = pos
    while i < limit:
        ch = text[i]
        if ch == open_ch:
            depth += 1
        elif ch == close_ch:
            depth -= 1
            if depth == 0:
                return i
        i += 1
    return -1


def _find_fn_body_open_brace(clean, lparen_pos, max_pos):
    rparen = _skip_balanced(clean, lparen_pos, '(', ')', max_pos)
    if rparen < 0:
        return -1
    i = rparen + 1
    while i < max_pos:
        ch = clean[i]
        if ch.isspace():
            i += 1
            continue
        if ch == ';':
            return -1
        if ch == '=':
            return -1
        if ch == '{':
            return i
        if ch == '(':
            end = _skip_balanced(clean, i, '(', ')', max_pos)
            if end < 0:
                return -1
            i = end + 1
            continue
        if ch == '[':
            end = _skip_balanced(clean, i, '[', ']', max_pos)
            if end < 0:
                return -1
            i = end + 1
            continue
        if ch == '<':
            end = _skip_balanced(clean, i, '<', '>', max_pos)
            if end < 0:
                return -1
            i = end + 1
            continue
        if ch == ':' and (i + 1 >= max_pos or clean[i + 1] != ':'):
            i += 1
            while i < max_pos:
                while i < max_pos and clean[i].isspace():
                    i += 1
                if i >= max_pos or clean[i] == ';':
                    return -1
                while i < max_pos and (clean[i].isalnum() or clean[i] in '_:.'):
                    i += 1
                while i < max_pos and clean[i].isspace():
                    i += 1
                if i < max_pos and clean[i] == '<':
                    end = _skip_balanced(clean, i, '<', '>', max_pos)
                    if end < 0:
                        return -1
                    i = end + 1
                    while i < max_pos and clean[i].isspace():
                        i += 1
                if i >= max_pos or clean[i] not in '({':
                    return -1
                if clean[i] == '(':
                    end = _skip_balanced(clean, i, '(', ')', max_pos)
                else:
                    end = _skip_balanced(clean, i, '{', '}', max_pos)
                if end < 0:
                    return -1
                i = end + 1
                while i < max_pos and clean[i].isspace():
                    i += 1
                if i < max_pos and clean[i] == ',':
                    i += 1
                    continue
                break
            continue
        if ch == ':' and i + 1 < max_pos and clean[i + 1] == ':':
            i += 2
            continue
        if ch == '-' and i + 1 < max_pos and clean[i + 1] == '>':
            i += 2
            continue
        if ch.isalnum() or ch in '_*&!':
            i += 1
            continue
        return -1
    return -1


def _match_scoped_fn_name(fulls, explicit_quals, scope_stack):
    enclosing_quals = []
    enclosing_classes = []
    for _, kind, names in scope_stack:
        enclosing_quals.extend(names)
        if kind == 'class':
            enclosing_classes.extend(names)
    eff_quals = enclosing_quals + explicit_quals

    def req_parts(full):
        clean_full = re.sub(r'<[^<>]*>', '', full)
        return [p for p in clean_full.split('::')[:-1] if p]

    if explicit_quals:
        for full in fulls:
            rp = req_parts(full)
            if rp and eff_quals[-len(rp):] == rp:
                return full
        for full in fulls:
            rp = req_parts(full)
            if rp and explicit_quals[-1] == rp[-1]:
                return full
        return None

    if enclosing_classes:
        for full in fulls:
            rp = req_parts(full)
            if rp and eff_quals[-len(rp):] == rp:
                return full
        for full in fulls:
            rp = req_parts(full)
            if rp and enclosing_classes[-1] == rp[-1]:
                return full
        return None

    for full in fulls:
        rp = req_parts(full)
        if rp and enclosing_quals[-len(rp):] == rp:
            return full
    for full in fulls:
        rp = req_parts(full)
        if not rp:
            return full
    return None


def _is_valid_decl_prefix(head, start_idx):
    prefix = head[:start_idx].rstrip()
    if not prefix:
        return True
    last = prefix[-1]
    if last in '.=(,!?;':
        return False
    if last == ':' and not prefix.endswith('::'):
        return False
    if prefix.endswith('->') or prefix.endswith('&&') or prefix.endswith('||'):
        return False
    m_kw = re.search(r'([A-Za-z_][A-Za-z0-9_]*)$', prefix)
    if m_kw and m_kw.group(1) in _DECL_BAD_PREV_KW:
        return False
    return True


def find_scoped_fn_ranges(text, scoped_fns, clean=None):
    if clean is None:
        clean = strip_comments_keep_lines(text)
    lines = clean.splitlines()
    if scoped_fns is None:
        return [(0, len(lines) + 1, '*')]
    clean_joined = '\n'.join(lines)
    n = len(lines)
    line_starts = []
    pos = 0
    for ln in lines:
        line_starts.append(pos)
        pos += len(ln) + 1

    short_map = {}
    for fn in sorted(scoped_fns):
        short = fn.split('::')[-1]
        short_map.setdefault(short, []).append(fn)

    short_pats = {}
    for short in short_map:
        lead = r'(?<![\w~])' if (short[0].isalnum() or short[0] in '_~') else r'(?<!\w)'
        short_pats[short] = re.compile(
            r'(?:((?:[A-Za-z_][A-Za-z0-9_]*(?:<[^<>]*>)?::)+))?' + lead + re.escape(short) + r'\s*\('
        )

    def offset_to_line(off):
        lo, hi = 0, n - 1
        while lo <= hi:
            mid = (lo + hi) // 2
            if line_starts[mid] <= off:
                lo = mid + 1
            else:
                hi = mid - 1
        return hi

    def update_depth_for_line(line_str, brace_depth, scope_stack, pending_scope):
        for ch in line_str:
            if ch == '{':
                brace_depth += 1
                if pending_scope is not None:
                    scope_stack.append((brace_depth, pending_scope[0], pending_scope[1]))
                    pending_scope = None
            elif ch == '}':
                brace_depth = max(0, brace_depth - 1)
                while scope_stack and brace_depth < scope_stack[-1][0]:
                    scope_stack.pop()
            elif ch == ';' and pending_scope is not None:
                pending_scope = None
        return brace_depth, pending_scope

    ranges = []
    brace_depth = 0
    scope_stack = []
    pending_scope = None
    i = 0
    while i < n:
        line = lines[i]
        stripped = line.strip()
        expected_depth = scope_stack[-1][0] if scope_stack else 0

        if not stripped or stripped.startswith('#'):
            i += 1
            continue

        if brace_depth == expected_depth and pending_scope is None:
            m_cls = _SCOPE_CLASS_RE.match(stripped)
            if m_cls:
                kind = 'class'
                names = [p for p in m_cls.group(2).split('::') if p]
                pending_scope = (kind, names)
                brace_depth, pending_scope = update_depth_for_line(line, brace_depth, scope_stack, pending_scope)
                i += 1
                continue
            m_ns = _SCOPE_NS_RE.match(stripped)
            if m_ns:
                names = [p for p in (m_ns.group(1) or '').split('::') if p]
                pending_scope = ('ns', names)
                brace_depth, pending_scope = update_depth_for_line(line, brace_depth, scope_stack, pending_scope)
                i += 1
                continue
            if _SCOPE_EXTERN_RE.match(stripped):
                pending_scope = ('ns', [])
                brace_depth, pending_scope = update_depth_for_line(line, brace_depth, scope_stack, pending_scope)
                i += 1
                continue

        if brace_depth != expected_depth or pending_scope is not None:
            brace_depth, pending_scope = update_depth_for_line(line, brace_depth, scope_stack, pending_scope)
            i += 1
            continue

        if stripped.startswith(('return ', 'if ', 'if(', 'else', 'for ', 'for(', 'while ', 'while(', 'switch ', 'switch(', 'case ', 'using ', 'typedef ', 'static_assert')):
            brace_depth, pending_scope = update_depth_for_line(line, brace_depth, scope_stack, pending_scope)
            i += 1
            continue

        head = line.split('{', 1)[0]
        best = None
        for short, fulls in short_map.items():
            if short not in head:
                continue
            for m in short_pats[short].finditer(head):
                if not _is_valid_decl_prefix(head, m.start()):
                    continue
                raw_q = m.group(1) or ''
                explicit_quals = [re.sub(r'<[^<>]*>', '', p) for p in raw_q.split('::') if p]
                matched = _match_scoped_fn_name(fulls, explicit_quals, scope_stack)
                if matched:
                    cand = (m.start(), m.end() - 1, matched)
                    if best is None or cand[0] < best[0]:
                        best = cand
                    break

        if best is None:
            brace_depth, pending_scope = update_depth_for_line(line, brace_depth, scope_stack, pending_scope)
            i += 1
            continue

        _, lparen_col, matched_fn = best
        lparen_off = line_starts[i] + lparen_col
        scan_end_line = min(n - 1, i + 60)
        max_pos = line_starts[scan_end_line] + len(lines[scan_end_line])
        open_brace_off = _find_fn_body_open_brace(clean_joined, lparen_off, max_pos)
        if open_brace_off < 0:
            brace_depth, pending_scope = update_depth_for_line(line, brace_depth, scope_stack, pending_scope)
            i += 1
            continue

        close_brace_off = _skip_balanced(clean_joined, open_brace_off, '{', '}', len(clean_joined))
        if close_brace_off < 0:
            brace_depth, pending_scope = update_depth_for_line(line, brace_depth, scope_stack, pending_scope)
            i += 1
            continue

        open_ln = offset_to_line(open_brace_off)
        close_ln = offset_to_line(close_brace_off)
        ranges.append((open_ln + 1, close_ln + 1, matched_fn))
        tail_after = clean_joined[close_brace_off + 1:line_starts[close_ln] + len(lines[close_ln])]
        brace_depth, pending_scope = update_depth_for_line(tail_after, brace_depth, scope_stack, pending_scope)
        i = close_ln + 1

    return ranges


_IF_HEAD_RE = re.compile(r'\b(?:else\s+)?if\s*\(')
_IF_CONSTEXPR_RE = re.compile(r'\bif\s+constexpr\b')
_WHILE_HEAD_RE = re.compile(r'\bwhile\s*\(')
_BRACE_INIT_DECL_RE = re.compile(
    r'^(?:const\s+|volatile\s+)*(?:auto\b|[A-Za-z_][A-Za-z0-9_:<>]*)(?:[\s*&]+(?:const\s+)?)+[A-Za-z_][A-Za-z0-9_]*\s*\{'
)
_BOOL_LITERAL_ASSIGN_RE = re.compile(r'(=\s*|\{\s*)(true|false)(\s*;|\s*\}\s*;)')
_PUNISH_HINT_RE = re.compile(r'\b(?:fDisconnect|m_should_discourage|discourage|misbehav)', re.IGNORECASE)
_ARITH_OFF1_RE = re.compile(r'(?<=[\w\)\]]) ([+\-]) 1(?![\w.])')
_TEMPLATE_ANGLE_PREFIX_RE = re.compile(
    r'\b(?:static_cast|reinterpret_cast|const_cast|dynamic_cast|bit_cast|template)\s*$'
)
_MULTILINE_CALL_START_RE = re.compile(r'^\s*(!\s*)?[A-Za-z_][A-Za-z0-9_:.\->]*\s*\(')


def _find_top_level_char(text, target):
    p = b = s = 0
    for idx, ch in enumerate(text):
        if p == 0 and b == 0 and s == 0 and ch == target:
            return idx
        if ch == '(':
            p += 1
        elif ch == ')':
            p = max(0, p - 1)
        elif ch == '{':
            b += 1
        elif ch == '}':
            b = max(0, b - 1)
        elif ch == '[':
            s += 1
        elif ch == ']':
            s = max(0, s - 1)
    return -1


def _has_top_level_assign(text):
    p = b = s = 0
    n = len(text)
    for idx, ch in enumerate(text):
        if ch == '(':
            p += 1
        elif ch == ')':
            p = max(0, p - 1)
        elif ch == '{':
            b += 1
        elif ch == '}':
            b = max(0, b - 1)
        elif ch == '[':
            s += 1
        elif ch == ']':
            s = max(0, s - 1)
        elif p == 0 and b == 0 and s == 0 and ch == '=':
            prev = text[idx - 1] if idx > 0 else ''
            nxt = text[idx + 1] if idx + 1 < n else ''
            if prev not in ('=', '!', '<', '>') and nxt != '=':
                return True
    return False


def _is_decl_condition(inner_masked):
    st = inner_masked.strip()
    if not st:
        return False
    if _has_top_level_assign(st):
        return True
    return bool(_BRACE_INIT_DECL_RE.match(st))


def _can_strip_leading_bang(inner_masked):
    st = inner_masked.strip()
    if not st.startswith('!') or st.startswith('!='):
        return False
    rest = st[1:].lstrip()
    if not rest:
        return False
    p = b = s = 0
    n = len(rest)
    i = 0
    while i < n:
        ch = rest[i]
        nxt = rest[i + 1] if i + 1 < n else ''
        if ch == '(':
            p += 1
        elif ch == ')':
            p = max(0, p - 1)
        elif ch == '{':
            b += 1
        elif ch == '}':
            b = max(0, b - 1)
        elif ch == '[':
            s += 1
        elif ch == ']':
            s = max(0, s - 1)
        elif p == 0 and b == 0 and s == 0:
            if ch == '-' and nxt == '>':
                i += 2
                continue
            if ch == ':' and nxt == ':':
                i += 2
                continue
            if (ch == '+' and nxt == '+') or (ch == '-' and nxt == '-'):
                i += 2
                continue
            if ch in '&|^?:,=<>+-*/%':
                return False
        i += 1
    return p == 0 and b == 0 and s == 0


def _negate_cond_expr(expr_raw, expr_masked):
    lead_len = len(expr_raw) - len(expr_raw.lstrip())
    trail_len = len(expr_raw) - len(expr_raw.rstrip())
    core_raw = expr_raw[lead_len:len(expr_raw) - trail_len if trail_len else len(expr_raw)]
    core_masked = expr_masked[lead_len:len(expr_masked) - trail_len if trail_len else len(expr_masked)]
    lead = expr_raw[:lead_len]
    trail = expr_raw[len(expr_raw) - trail_len:] if trail_len else ''
    if _can_strip_leading_bang(core_masked):
        bang_idx = core_raw.find('!')
        if bang_idx >= 0:
            return lead + core_raw[:bang_idx] + core_raw[bang_idx + 1:].lstrip() + trail
    return f'{lead}!({core_raw}){trail}'


def _is_safe_angle_rel(masked, pos, op):
    if re.search(r'\btemplate\s*<', masked):
        return False
    before = masked[:pos]
    if op == ' < ' and _TEMPLATE_ANGLE_PREFIX_RE.search(before):
        return False
    angle = 0
    p = b = s = 0
    for idx, ch in enumerate(before):
        if ch == '(':
            p += 1
            angle = 0
        elif ch == ')':
            p = max(0, p - 1)
            angle = 0
        elif ch == '{':
            b += 1
            angle = 0
        elif ch == '}':
            b = max(0, b - 1)
            angle = 0
        elif ch == '[':
            s += 1
        elif ch == ']':
            s = max(0, s - 1)
        elif ch == '<':
            nxt = before[idx + 1] if idx + 1 < len(before) else ''
            prev = before[idx - 1] if idx > 0 else ''
            if nxt not in ('<', '=') and prev not in ('<', ' '):
                angle += 1
        elif ch == '>':
            prev = before[idx - 1] if idx > 0 else ''
            nxt = before[idx + 1] if idx + 1 < len(before) else ''
            if prev not in ('-', '>', '=') and nxt not in ('>', '='):
                if angle > 0:
                    angle -= 1
    if op == ' > ' and angle > 0:
        return False
    return True


def _find_ternary_cond_span(masked):
    n = len(masked)
    for q_idx in range(n):
        if masked[q_idx] != '?':
            continue
        p = b = s = 0
        has_colon = False
        for j in range(q_idx + 1, n):
            ch = masked[j]
            if ch == '(':
                p += 1
            elif ch == ')':
                if p == 0:
                    break
                p -= 1
            elif ch == '{':
                b += 1
            elif ch == '}':
                if b == 0:
                    break
                b -= 1
            elif ch == '[':
                s += 1
            elif ch == ']':
                if s == 0:
                    break
                s -= 1
            elif ch == ';' and p == 0 and b == 0 and s == 0:
                break
            elif ch == ':' and p == 0 and b == 0 and s == 0:
                prev = masked[j - 1] if j > 0 else ''
                nxt = masked[j + 1] if j + 1 < n else ''
                if prev != ':' and nxt != ':':
                    has_colon = True
                    break
        if not has_colon:
            continue
        p = b = s = 0
        start = 0
        for j in range(q_idx - 1, -1, -1):
            ch = masked[j]
            if ch == ')':
                p += 1
            elif ch == '(':
                if p == 0:
                    start = j + 1
                    break
                p -= 1
            elif ch == '}':
                b += 1
            elif ch == '{':
                if b == 0:
                    start = j + 1
                    break
                b -= 1
            elif ch == ']':
                s += 1
            elif ch == '[':
                if s == 0:
                    start = j + 1
                    break
                s -= 1
            elif p == 0 and b == 0 and s == 0:
                if ch in ',;?:':
                    if ch == ':' and ((j > 0 and masked[j - 1] == ':') or (j + 1 < n and masked[j + 1] == ':')):
                        continue
                    start = j + 1
                    break
                if ch == '=':
                    prev = masked[j - 1] if j > 0 else ''
                    nxt = masked[j + 1] if j + 1 < n else ''
                    if prev not in ('=', '!', '<', '>') and nxt != '=':
                        start = j + 1
                        break
        cond = masked[start:q_idx]
        m_ret = re.match(r'^(\s*return\s+)', cond)
        if m_ret:
            start += m_ret.end()
        cond = masked[start:q_idx].strip()
        if not cond or ';' in cond or _has_top_level_assign(cond):
            continue
        if cond.endswith(('&&', '||', '+', '-', '*', '/', '%', '&', '|', '^')):
            continue
        return (start, q_idx)
    return None


def _update_log_depth(masked, log_depth):
    if log_depth > 0:
        for ch in masked:
            if ch == '(':
                log_depth += 1
            elif ch == ')':
                log_depth -= 1
                if log_depth <= 0:
                    return 0
        return log_depth
    m = _LOG_CALL_RE.search(masked)
    if not m:
        return 0
    depth = 0
    for ch in masked[m.end() - 1:]:
        if ch == '(':
            depth += 1
        elif ch == ')':
            depth -= 1
            if depth <= 0:
                return 0
    return depth


def _iter_fn_body_slices(raw_lines, clean_lines, start_ln, end_ln):
    if start_ln == end_ln:
        ln = start_ln
        raw = raw_lines[ln - 1]
        masked = clean_lines[ln - 1]
        lb = masked.find('{')
        rb = masked.rfind('}')
        if lb >= 0 and rb > lb + 1:
            yield ln, raw, masked, lb + 1, rb
        return
    for ln in range(start_ln + 1, end_ln):
        raw = raw_lines[ln - 1]
        masked = clean_lines[ln - 1]
        yield ln, raw, masked, 0, len(raw)


def _find_cond_end_line(clean_lines, start_ln, lparen_col, max_ln):
    depth = 0
    for ln in range(start_ln, max_ln + 1):
        s = clean_lines[ln - 1]
        col_start = lparen_col if ln == start_ln else 0
        for idx in range(col_start, len(s)):
            ch = s[idx]
            if ch == '(':
                depth += 1
            elif ch == ')':
                depth -= 1
                if depth == 0:
                    return ln, idx
    return start_ln, -1


def extract_mutants_for_file(rel_file, full_path, scoped_fns):
    text, lines, clean, clean_lines = _read_cached_source(full_path)
    ranges = find_scoped_fn_ranges(text, scoped_fns, clean=clean)
    mutants = []
    seen = set()

    def add_mut(ln, fn_name, cat, orig_line, new_line):
        if orig_line == new_line:
            return
        key = (rel_file, ln, new_line)
        if key in seen:
            return
        seen.add(key)
        mutants.append({
            'file': rel_file,
            'line': ln,
            'fn': fn_name,
            'cat': cat,
            'orig': orig_line.strip(),
            'mut': new_line.strip(),
            'new_line': new_line,
        })

    for start_ln, end_ln, fn_name in ranges:
        log_depth = 0
        cond_end_ln = 0
        for ln, raw, full_masked, lo, hi in _iter_fn_body_slices(lines, clean_lines, start_ln, end_ln):
            sub_raw = raw[lo:hi]
            sub_masked = full_masked[lo:hi]
            st = sub_masked.strip()

            was_in_log = log_depth > 0
            log_depth = _update_log_depth(sub_masked, log_depth)
            if was_in_log or _LOG_CALL_RE.search(sub_masked):
                continue

            if not st or st.startswith('#') or any(tok in st for tok in _SKIP_LINE_TOKENS) or st.startswith(('for (', 'for(')):
                continue

            if _IF_CONSTEXPR_RE.search(sub_masked):
                continue

            def replace_span(s_off, e_off, rep):
                return raw[:lo + s_off] + rep + raw[lo + e_off:]

            m_if = _IF_HEAD_RE.search(sub_masked)
            m_while = _WHILE_HEAD_RE.search(sub_masked) if not m_if else None
            m_ctrl = m_if or m_while
            if m_ctrl and start_ln < end_ln:
                c_end_ln, _ = _find_cond_end_line(clean_lines, ln, lo + m_ctrl.end() - 1, end_ln - 1)
                if c_end_ln > cond_end_ln:
                    cond_end_ln = c_end_ln

            branch_mutated = False

            m_flag_ne = re.search(r'\(flags\s*&\s*(SCRIPT_VERIFY_[A-Z0-9_]+)\)\s*!=\s*0', sub_masked)
            if m_flag_ne:
                s, e = m_flag_ne.span()
                rep = f'(flags & {m_flag_ne.group(1)}) == 0'
                add_mut(ln, fn_name, 'flag', raw, replace_span(s, e, rep))
                continue

            m_flag_eq = re.search(r'\(flags\s*&\s*(SCRIPT_VERIFY_[A-Z0-9_]+)\)\s*==\s*0', sub_masked)
            if m_flag_eq:
                s, e = m_flag_eq.span()
                rep = f'(flags & {m_flag_eq.group(1)}) != 0'
                add_mut(ln, fn_name, 'flag', raw, replace_span(s, e, rep))
                continue

            m_flag_if = re.search(r'if\s*\(\s*flags\s*&\s*(SCRIPT_VERIFY_[A-Z0-9_]+)\s*\)', sub_masked)
            if m_flag_if:
                s, e = m_flag_if.span()
                rep = f'if (!(flags & {m_flag_if.group(1)}))'
                add_mut(ln, fn_name, 'flag', raw, replace_span(s, e, rep))
                continue

            m_err = re.search(r'\breturn\s+set_error\s*\(\s*serror\s*,\s*SCRIPT_ERR_[A-Z0-9_]+\s*\)\s*;', sub_masked)
            if m_err:
                s, e = m_err.span()
                add_mut(ln, fn_name, 'ret', raw, replace_span(s, e, 'return set_success(serror);'))

            m_ret_f = re.search(r'\breturn\s+false\s*;', sub_masked)
            if m_ret_f:
                s, e = m_ret_f.span()
                add_mut(ln, fn_name, 'ret', raw, replace_span(s, e, 'return true;'))
            else:
                m_ret_t = re.search(r'\breturn\s+true\s*;', sub_masked)
                if m_ret_t:
                    s, e = m_ret_t.span()
                    add_mut(ln, fn_name, 'ret', raw, replace_span(s, e, 'return false;'))

            m_and = re.search(r' &&(?=\s|$)', sub_masked)
            if m_and:
                s, e = m_and.span()
                add_mut(ln, fn_name, 'logic', raw, replace_span(s, e, ' ||'))
                branch_mutated = True
            m_or = re.search(r' \|\|(?=\s|$)', sub_masked)
            if m_or:
                s, e = m_or.span()
                add_mut(ln, fn_name, 'logic', raw, replace_span(s, e, ' &&'))
                branch_mutated = True

            is_cond_ctx = (
                bool(m_ctrl)
                or ln <= cond_end_ln
                or st.startswith('return ')
                or ('?' in sub_masked and ':' in sub_masked)
                or bool(re.match(r'^(?:const\s+)?bool\b', st))
                or ('=' in sub_masked and any(op in sub_masked for op in (' == ', ' != ', ' <= ', ' >= ')))
            )
            if is_cond_ctx and not re.search(r'\btemplate\s*<', sub_masked):
                rel_ops = (
                    (' <= ', ' < ', False),
                    (' < ', ' <= ', True),
                    (' >= ', ' > ', False),
                    (' > ', ' >= ', True),
                    (' == ', ' != ', False),
                    (' != ', ' == ', False),
                )
                for a, b, need_angle_check in rel_ops:
                    pos = sub_masked.find(a)
                    while pos >= 0:
                        if not need_angle_check or _is_safe_angle_rel(sub_masked, pos, a):
                            add_mut(ln, fn_name, 'rel', raw, replace_span(pos, pos + len(a), b))
                            branch_mutated = True
                            break
                        pos = sub_masked.find(a, pos + len(a))
                    if branch_mutated and any(m['line'] == ln and m['cat'] == 'rel' for m in mutants[-2:]):
                        break

            if m_ctrl and not branch_mutated:
                lparen = m_ctrl.end() - 1
                rparen = _skip_balanced(sub_masked, lparen, '(', ')', len(sub_masked))
                if rparen > lparen + 1:
                    inner_masked = sub_masked[lparen + 1:rparen]
                    inner_raw = sub_raw[lparen + 1:rparen]
                    semi_pos = _find_top_level_char(inner_masked, ';')
                    if semi_pos >= 0:
                        if m_if:
                            cond_m = inner_masked[semi_pos + 1:]
                            cond_r = inner_raw[semi_pos + 1:]
                            if cond_m.strip() and not _is_decl_condition(cond_m):
                                new_cond = _negate_cond_expr(cond_r, cond_m)
                                add_mut(ln, fn_name, 'cond_neg', raw, replace_span(lparen + 1 + semi_pos + 1, rparen, new_cond))
                                branch_mutated = True
                    elif _is_decl_condition(inner_masked):
                        if m_if:
                            add_mut(ln, fn_name, 'cond_neg', raw, replace_span(lparen + 1, rparen, inner_raw.rstrip() + '; false'))
                            branch_mutated = True
                    else:
                        new_cond = _negate_cond_expr(inner_raw, inner_masked)
                        add_mut(ln, fn_name, 'cond_neg', raw, replace_span(lparen + 1, rparen, new_cond))
                        branch_mutated = True
                elif rparen < 0 and m_if and start_ln < end_ln:
                    c_end_ln, c_end_col = _find_cond_end_line(clean_lines, ln, lo + lparen, end_ln - 1)
                    if c_end_col >= 0 and c_end_ln > ln:
                        cond_block = '\n'.join(
                            clean_lines[k - 1][lo + lparen + 1:] if k == ln
                            else (clean_lines[k - 1][:c_end_col] if k == c_end_ln else clean_lines[k - 1])
                            for k in range(ln, c_end_ln + 1)
                        )
                        has_inner_op = any(op in cond_block for op in (' && ', ' || ', ' <= ', ' < ', ' >= ', ' > ', ' == ', ' != '))
                        if not has_inner_op and _find_top_level_char(cond_block, ';') < 0 and not _is_decl_condition(cond_block):
                            after_lp = sub_masked[lparen + 1:]
                            m_call = _MULTILINE_CALL_START_RE.match(after_lp)
                            if m_call:
                                if m_call.group(1):
                                    bang_rel = after_lp.find('!')
                                    add_mut(ln, fn_name, 'cond_neg', raw, replace_span(lparen + 1 + bang_rel, lparen + 1 + bang_rel + 1, ''))
                                else:
                                    ws_len = len(after_lp) - len(after_lp.lstrip())
                                    add_mut(ln, fn_name, 'cond_neg', raw, replace_span(lparen + 1 + ws_len, lparen + 1 + ws_len, '!'))
                                branch_mutated = True

            if not branch_mutated and '?' in sub_masked and ':' in sub_masked:
                tspan = _find_ternary_cond_span(sub_masked)
                if tspan is not None:
                    ts, te = tspan
                    new_cond = _negate_cond_expr(sub_raw[ts:te], sub_masked[ts:te])
                    add_mut(ln, fn_name, 'cond_neg', raw, replace_span(ts, te, new_cond))

            if 'constexpr' not in sub_masked:
                m_bval = _BOOL_LITERAL_ASSIGN_RE.search(sub_masked)
                if m_bval:
                    val = m_bval.group(2)
                    flip = 'false' if val == 'true' else 'true'
                    s, e = m_bval.span(2)
                    bcat = 'punish' if _PUNISH_HINT_RE.search(sub_masked) else 'bool_val'
                    add_mut(ln, fn_name, bcat, raw, replace_span(s, e, flip))

            if 'constexpr' not in sub_masked and not st.startswith('case ') and not re.search(r'\btemplate\s*<', sub_masked):
                m_off = _ARITH_OFF1_RE.search(sub_masked)
                if m_off:
                    before_tok = sub_masked[:m_off.start()].rstrip()
                    if not re.search(r'\breturn$', before_tok):
                        op_ch = m_off.group(1)
                        flip_op = '-' if op_ch == '+' else '+'
                        s, e = m_off.span(1)
                        add_mut(ln, fn_name, 'arith_bound', raw, replace_span(s, e, flip_op))

    return mutants


def compute_extraction_branch_coverage(rel_file, full_path, scoped_fns, mutants):
    text, lines, clean, clean_lines = _read_cached_source(full_path)
    ranges = find_scoped_fn_ranges(text, scoped_fns, clean=clean)
    mut_lines = {m['line'] for m in mutants if m['file'] == rel_file}

    total = 0
    covered = 0
    by_fn = {}
    uncovered = []

    for start_ln, end_ln, fn_name in ranges:
        log_depth = 0
        fn_stat = by_fn.setdefault(fn_name, {'total': 0, 'covered': 0})
        for ln, raw, full_masked, lo, hi in _iter_fn_body_slices(lines, clean_lines, start_ln, end_ln):
            sub_masked = full_masked[lo:hi]
            st = sub_masked.strip()

            was_in_log = log_depth > 0
            log_depth = _update_log_depth(sub_masked, log_depth)
            if was_in_log or _LOG_CALL_RE.search(sub_masked):
                continue

            if not st or st.startswith('#') or any(tok in st for tok in _SKIP_LINE_TOKENS):
                continue

            if _IF_CONSTEXPR_RE.search(sub_masked):
                continue

            m_ctrl = _IF_HEAD_RE.search(sub_masked) or _WHILE_HEAD_RE.search(sub_masked)
            if not m_ctrl:
                continue

            c_end_ln = ln
            if start_ln < end_ln:
                c_end_ln, _ = _find_cond_end_line(clean_lines, ln, lo + m_ctrl.end() - 1, end_ln - 1)
            total += 1
            fn_stat['total'] += 1
            if any(k in mut_lines for k in range(ln, c_end_ln + 1)):
                covered += 1
                fn_stat['covered'] += 1
            else:
                uncovered.append({'line': ln, 'fn': fn_name, 'code': raw.strip()})

    for fn_name, st in by_fn.items():
        st['coverage_pct'] = round((100.0 * st['covered'] / st['total']) if st['total'] else 100.0, 1)

    return {
        'file': rel_file,
        'total_branches': total,
        'covered_branches': covered,
        'coverage_pct': round((100.0 * covered / total) if total else 100.0, 1),
        'by_fn': by_fn,
        'uncovered': uncovered,
    }


def compute_operator_telemetry(results):
    by_op = {}
    for _, mut, status, info in results:
        cat = mut['cat']
        d = by_op.setdefault(cat, {
            'total': 0,
            'killed': 0,
            'survived': 0,
            'build_fail': 0,
            'timeout': 0,
            'not_linked': 0,
        })
        d['total'] += 1
        if status == 'BUILD_ERR':
            d['build_fail'] += 1
        elif status == 'NOT_LINKED':
            d['not_linked'] += 1
        elif status == 'SURVIVED':
            d['survived'] += 1
        elif status == 'TIMEOUT':
            d['killed'] += 1
            d['timeout'] += 1
        else:
            d['killed'] += 1
            if isinstance(info, str) and info.endswith(':timeout'):
                d['timeout'] += 1
    out = {}
    for cat in sorted(by_op.keys()):
        d = by_op[cat]
        valid = d['killed'] + d['survived']
        d['kill_rate'] = round((100.0 * d['killed'] / valid) if valid else 0.0, 1)
        d['equiv_or_survivor_rate'] = round((100.0 * d['survived'] / valid) if valid else 0.0, 1)
        out[cat] = d
    return out


def extract_model_mutants(
    root,
    core_src,
    model,
    filter_file='',
    has_configs=False,
    scope_files=None,
    resolved=None,
):
    if resolved is not None:
        backend, target_model, model_dir = resolved
    else:
        backend, target_model, model_dir = select_mutation_backend(root, model, has_configs)
    if scope_files is None:
        scope_path = os.path.join(model_dir, 'scope')
        if not os.path.isfile(scope_path):
            raise FileNotFoundError(f'missing scope file: {scope_path}')
        scope_files = parse_scope(scope_path)
    all_muts = []
    cov_by_file = {}
    total_branches = 0
    covered_branches = 0
    for rel_file, fns in sorted(scope_files.items()):
        if filter_file and rel_file != filter_file:
            continue
        full_path = os.path.join(core_src, rel_file)
        if not os.path.isfile(full_path):
            continue
        file_muts = extract_mutants_for_file(rel_file, full_path, fns)
        all_muts.extend(file_muts)
        cov = compute_extraction_branch_coverage(rel_file, full_path, fns, file_muts)
        cov_by_file[rel_file] = cov
        total_branches += cov['total_branches']
        covered_branches += cov['covered_branches']
    branch_cov = {
        'total_branches': total_branches,
        'covered_branches': covered_branches,
        'coverage_pct': round((100.0 * covered_branches / total_branches) if total_branches else 100.0, 1),
        'by_file': cov_by_file,
    }
    return backend, target_model, model_dir, all_muts, branch_cov


def sample_mutants(mutants, limit):
    if limit <= 0 or len(mutants) <= limit:
        return mutants
    by_bucket = {}
    for m in mutants:
        by_bucket.setdefault((m['file'], m['cat']), []).append(m)
    keys = sorted(by_bucket.keys())
    selected = []
    idx = {k: 0 for k in keys}
    while len(selected) < limit:
        progressed = False
        for k in keys:
            arr = by_bucket[k]
            if idx[k] < len(arr):
                selected.append(arr[idx[k]])
                idx[k] += 1
                progressed = True
                if len(selected) >= limit:
                    break
        if not progressed:
            break
    return selected


def write_mutated_file(src_path, dst_path, mut):
    os.makedirs(os.path.dirname(dst_path), exist_ok=True)
    with open(src_path, encoding='utf-8') as sf:
        lines = sf.read().splitlines()
    lines[mut['line'] - 1] = mut['new_line']
    with open(dst_path, 'w', encoding='utf-8') as df:
        df.write('\n'.join(lines) + '\n')



def order_tla_configs(configs, t_ref=None):
    if not t_ref:
        return list(configs)
    indexed = list(enumerate(configs))
    indexed.sort(key=lambda it: (t_ref.get(it[1], float('inf')), it[0]))
    return [c for _, c in indexed]


def default_configs_from_txt(model_dir):
    return [name for name, _ in repo.parse_link_configs(model_dir)]


def link_config_envs_from_txt(model_dir):
    return dict(repo.parse_link_configs(model_dir))


TLA_REF_TIMEOUT = 360
TLA_ROW_TIMEOUT_MIN = 20
TLA_ROW_TIMEOUT_MAX = 600
TLA_ROW_TIMEOUT_MULT = 12
TLA_ROW_TIMEOUT_PAD = 15

LEAN_REPLAY_TIMEOUT_MIN = 20
LEAN_REPLAY_TIMEOUT_MAX = 600
LEAN_REPLAY_TIMEOUT_MULT = 10
LEAN_REPLAY_TIMEOUT_PAD = 15


def tla_bfs_jobs(workers, nproc=None):
    env_val = os.environ.get('TLAC_BFS_JOBS', '').strip()
    if env_val:
        try:
            return max(1, int(env_val))
        except ValueError:
            pass
    cpus = int(nproc) if nproc is not None else (os.cpu_count() or 1)
    w = max(1, int(workers or 1))
    return max(1, min(16, (cpus + w - 1) // w))


def tla_row_timeout(t_ref_sec):
    t = max(0.0, float(t_ref_sec))
    return min(TLA_ROW_TIMEOUT_MAX, max(TLA_ROW_TIMEOUT_MIN, int(t * TLA_ROW_TIMEOUT_MULT) + TLA_ROW_TIMEOUT_PAD))


def lean_replay_row_timeout(t_ref_sec, fallback=60):
    if t_ref_sec is None:
        return fallback
    t = max(0.0, float(t_ref_sec))
    return min(
        LEAN_REPLAY_TIMEOUT_MAX,
        max(LEAN_REPLAY_TIMEOUT_MIN, int(t * LEAN_REPLAY_TIMEOUT_MULT) + LEAN_REPLAY_TIMEOUT_PAD),
    )


def has_fuzz_tlac(root, model):
    link_dir = os.path.join(repo.model_dir(model, root), 'link')
    return os.path.isfile(os.path.join(link_dir, 'fuzz_tlac_build.sh'))


def discover_models(root):
    entries = []
    seen = set()
    for base in ('lean', 'components', 'models'):
        bdir = os.path.join(root, base)
        if not os.path.isdir(bdir):
            continue
        for name in sorted(os.listdir(bdir)):
            if name in seen:
                continue
            mdir = os.path.join(bdir, name)
            if not os.path.isfile(os.path.join(mdir, 'scope')):
                continue
            if lean_fuzz_info(root, name):
                kind = 'lean+fuzz_tlac' if has_fuzz_tlac(root, name) else 'lean'
            elif has_fuzz_tlac(root, name):
                kind = 'fuzz_tlac'
            else:
                continue
            seen.add(name)
            entries.append((name, kind, f'{base}/{name}'))
    return sorted(entries)


def parse_bfs_summary(out, allow_truncated=False):
    lines = [ln for ln in out.splitlines() if ln.startswith('tlac-bfs-link:')]
    chosen = None
    for ln in reversed(lines):
        mb = re.search(r'\bbehaviours=(\d+)\b', ln)
        mm = re.search(r'\bmismatches=(\d+)\b', ln)
        if mb and mm:
            chosen = (ln, int(mb.group(1)), int(mm.group(1)))
            break
    if chosen is None:
        return None
    ln, behaviours, mismatches = chosen
    m_trunc = re.search(r'\btruncated=(\d+)\b', ln)
    if not allow_truncated and m_trunc and int(m_trunc.group(1)) != 0:
        return None
    m_skip = re.search(r'\bskipped=(\d+)\b', ln)
    if m_skip and behaviours <= int(m_skip.group(1)):
        return None
    m_cmp = re.search(r'\bcompared=(\d+)\b', ln)
    if m_cmp and int(m_cmp.group(1)) == 0:
        return None
    if behaviours < 1:
        return None
    return behaviours, mismatches


def prepare_fuzz_tlac_reference(model, root, core_src, core_build, work_dir, cfg_list, jobs=None, progress_stream=None, print_lock=None):
    stream = progress_stream if progress_stream is not None else sys.stdout
    d = repo.model_dir(model, root)
    ref_dir = os.path.join(work_dir, 'ref')
    tlac_out = os.path.join(ref_dir, 'tlac_out')
    os.makedirs(tlac_out, exist_ok=True)
    configs = cfg_list if cfg_list else default_configs_from_txt(d)
    if not configs:
        raise RuntimeError(f'no configs selected for {model}')
    cfg_envs = link_config_envs_from_txt(d)
    cfgs_py = os.path.join(d, 'cfgs.py')
    if os.path.isfile(cfgs_py):
        subprocess.run([sys.executable, '-I', cfgs_py], stdout=subprocess.DEVNULL, check=True)

    base_cxx = os.environ.get('CXX', 'clang++')
    rpath_ldflags = runtime_rpath_ldflags(core_build, base_cxx, os.environ.get('LDFLAGS', ''))

    t_ref = {}
    max_w = jobs if jobs is not None else (os.cpu_count() or 1)
    ref_workers = max(1, min(len(configs), max_w))
    ref_bfs_jobs = tla_bfs_jobs(ref_workers)
    mut_bfs_jobs = tla_bfs_jobs(max_w)

    def prep_one_cfg(c):
        cfg_tmp = os.path.join(ref_dir, f'tmp_{c}')
        os.makedirs(cfg_tmp, exist_ok=True)
        env = os.environ.copy()
        env.setdefault('CCACHE_NOHASHDIR', '1')
        if rpath_ldflags:
            env['LDFLAGS'] = rpath_ldflags
        env['TMPDIR'] = cfg_tmp
        env['BITCOIN_CORE'] = os.path.dirname(core_src)
        env['BITCOIN_SRC'] = core_src
        env['BITCOIN_BUILD'] = core_build
        env['TLAC_FUZZ_OUT'] = ref_dir
        env['TLAC_FUZZ_TLA_OUT'] = tlac_out
        env['LINK_CFGS_READY'] = '1'
        env['TLAC_BFS_MAX_MISMATCHES'] = '1'
        b_env = env.copy()
        b_env['FUZZ_TLAC_BUILD_ONLY'] = '1'
        tb0 = time.monotonic()
        b = run_killpg(
            ['bash', os.path.join(root, 'tools', 'fuzz_tlac.sh'), 'bfs', model, c],
            env=b_env,
            text=True,
            timeout=TLA_REF_TIMEOUT,
        )
        bt = time.monotonic() - tb0
        blines = [ln.strip() for ln in b.stdout.splitlines() if ln.strip()]
        ref_bin = blines[-1] if blines else ''
        if b.returncode != 0 or not ref_bin or not os.path.isfile(ref_bin):
            raise RuntimeError(f'clean {model} fuzz_tlac reference build failed on {c}: rc={b.returncode}')
        r_env = env.copy()
        r_env['TLAC_MODE'] = 'bfs'
        r_env.setdefault('TLAC_BFS_JOBS', str(ref_bfs_jobs))
        row_env = cfg_envs.get(c, {})
        r_env.update(row_env)
        allow_trunc = row_env.get('TLAC_BFS_ALLOW_TRUNCATED') == '1'
        t0 = time.monotonic()
        r = run_killpg(
            [ref_bin],
            env=r_env,
            text=True,
            timeout=TLA_REF_TIMEOUT,
        )
        dt = time.monotonic() - t0
        out = r.stdout + '\n' + r.stderr
        parsed = parse_bfs_summary(out, allow_truncated=allow_trunc)
        if r.returncode != 0 or not parsed or parsed[0] < 1 or parsed[1] != 0:
            raise RuntimeError(f'clean {model} fuzz_tlac reference failed on {c}: rc={r.returncode} summary={parsed}')
        msg = f'  ref {c}: {dt:.2f}s (build {bt:.1f}s)'
        if print_lock is not None:
            with print_lock:
                print(msg, file=stream, flush=True)
        else:
            print(msg, file=stream, flush=True)
        return c, dt

    with concurrent.futures.ThreadPoolExecutor(max_workers=ref_workers) as rex:
        futs = [rex.submit(prep_one_cfg, c) for c in configs]
        for fut in concurrent.futures.as_completed(futs):
            c, dt = fut.result()
            t_ref[c] = dt

    return {
        'ref_dir': ref_dir,
        'tlac_out': tlac_out,
        'configs': configs,
        'cfg_envs': cfg_envs,
        't_ref': t_ref,
        'ldflags': rpath_ldflags,
        'bfs_jobs': mut_bfs_jobs,
    }


def run_fuzz_tlac_mutant(model, idx, mut, root, core_src, core_build, work_dir, ref):
    d = repo.model_dir(model, root)
    job_dir = os.path.join(work_dir, f'm_{idx:04d}')
    if os.path.exists(job_dir):
        shutil.rmtree(job_dir)
    tree_dir = os.path.join(job_dir, 'tree')
    mut_tmp = os.path.join(job_dir, 'tmp')
    os.makedirs(mut_tmp, exist_ok=True)
    rel_file = mut['file']
    write_mutated_file(os.path.join(core_src, rel_file), os.path.join(tree_dir, rel_file), mut)

    if rel_file.endswith(CPP_SRC_EXTS):
        extra_srcs = [rel_file]
    else:
        extra_srcs = discover_header_dependents(rel_file, core_src, model_dir=d)

    rpath_ldflags = ref.get('ldflags')
    if rpath_ldflags is None:
        base_cxx = os.environ.get('CXX', 'clang++')
        rpath_ldflags = runtime_rpath_ldflags(core_build, base_cxx, os.environ.get('LDFLAGS', ''))

    env = os.environ.copy()
    env.setdefault('CCACHE_NOHASHDIR', '1')
    if rpath_ldflags:
        env['LDFLAGS'] = rpath_ldflags
    env['TMPDIR'] = mut_tmp
    env['BITCOIN_CORE'] = os.path.dirname(core_src)
    env['BITCOIN_SRC'] = core_src
    env['BITCOIN_BUILD'] = core_build
    env['CORE_TREE'] = tree_dir
    env['TLAC_FUZZ_OUT'] = job_dir
    env['TLAC_FUZZ_TLA_OUT'] = ref['tlac_out']
    env['LINK_CFGS_READY'] = '1'
    env['TLAC_BFS_MAX_MISMATCHES'] = '1'
    if extra_srcs:
        env['TLAC_FUZZ_EXTRA_SRCS'] = ' '.join(extra_srcs)

    cfg_envs = ref.get('cfg_envs')
    if cfg_envs is None:
        cfg_envs = link_config_envs_from_txt(d)
    try:
        for c in order_tla_configs(ref['configs'], ref.get('t_ref')):
            b_env = env.copy()
            b_env['FUZZ_TLAC_BUILD_ONLY'] = '1'
            b = run_killpg(
                ['bash', os.path.join(root, 'tools', 'fuzz_tlac.sh'), 'bfs', model, c],
                env=b_env,
                text=True,
                timeout=180,
            )
            if b.returncode != 0:
                return (idx, mut, 'BUILD_ERR', '')
            lines = [ln.strip() for ln in b.stdout.splitlines() if ln.strip()]
            mbin = lines[-1] if lines else ''
            if not mbin or not os.path.isfile(mbin):
                return (idx, mut, 'BUILD_ERR', '')
            r_env = env.copy()
            r_env['TLAC_MODE'] = 'bfs'
            r_env.setdefault('TLAC_BFS_JOBS', str(ref.get('bfs_jobs') or tla_bfs_jobs(1)))
            row_env = cfg_envs.get(c, {})
            r_env.update(row_env)
            allow_trunc = row_env.get('TLAC_BFS_ALLOW_TRUNCATED') == '1'
            tlim = tla_row_timeout(ref['t_ref'][c])
            try:
                rr = run_killpg([mbin], env=r_env, text=True, timeout=tlim)
            except subprocess.TimeoutExpired:
                return (idx, mut, 'KILLED', f'{c}:timeout')
            out = rr.stdout + '\n' + rr.stderr
            parsed = parse_bfs_summary(out, allow_truncated=allow_trunc)
            if rr.returncode != 0 or not parsed or parsed[0] < 1 or parsed[1] != 0:
                if parsed and parsed[1] != 0:
                    return (idx, mut, 'KILLED', f'{c}:mismatches={parsed[1]}')
                return (idx, mut, 'KILLED', f'{c}:rc={rr.returncode}')
        return (idx, mut, 'SURVIVED', '')
    finally:
        shutil.rmtree(job_dir, ignore_errors=True)


LEAN_FUZZ_UNAVAILABLE = 'is not implemented in this build'


LEAN_FUZZ_SRC_INCLUDE_RE = re.compile(r'^\s*#\s*include\s*[<"]([^>"]+\.(?:cpp|cc|cxx))[>"]', re.M)


def lean_fuzz_included_srcs(fpath):
    if not os.path.isfile(fpath):
        return []
    with open(fpath, encoding='utf-8', errors='replace') as f:
        text = f.read()
    out = []
    for inc in LEAN_FUZZ_SRC_INCLUDE_RE.findall(text):
        inc = os.path.normpath(inc).replace('\\', '/')
        if inc not in out:
            out.append(inc)
    return out


def lean_fuzz_info(root, pkg):
    pkg_dir = os.path.join(root, 'lean', pkg)
    link_dir = os.path.join(pkg_dir, 'link')
    build_sh = os.path.join(link_dir, 'fuzz_build.sh')
    if not os.path.isfile(build_sh):
        return None
    with open(build_sh, encoding='utf-8') as f:
        text = f.read()

    def var(name):
        m = re.search(rf'^{name}=\(?([^)\n]*)\)?$', text, re.M)
        return m.group(1).split() if m else []

    modes = []
    rows = {}
    cfg = os.path.join(link_dir, 'configs.txt')
    if os.path.isfile(cfg):
        with open(cfg, encoding='utf-8') as f:
            for ln in f:
                m = re.search(r'\bFUZZ_MODE=(\S+)', ln)
                if m and ln.split()[1:2] == ['link']:
                    rows.setdefault(ln.split()[0], m.group(1))
                    if m.group(1) not in modes:
                        modes.append(m.group(1))
    core_srcs = var('FUZZ_CORE_SRCS')
    for srcs in sorted(glob.glob(os.path.join(link_dir, 'fuzz', '*.srcs'))):
        with open(srcs, encoding='utf-8') as f:
            for ln in f:
                if ln.strip() and ln.strip() not in core_srcs:
                    core_srcs.append(ln.strip())
    fuzz_dir = os.path.join(link_dir, 'fuzz')
    harness = os.path.join(link_dir, 'fuzz_lean.cpp')
    shared_incs = lean_fuzz_included_srcs(harness)
    for fpath in sorted(glob.glob(os.path.join(fuzz_dir, '*.h'))):
        shared_incs.extend(s for s in lean_fuzz_included_srcs(fpath) if s not in shared_incs)
    area_pairs = []
    areas_def = os.path.join(fuzz_dir, 'areas.def')
    if os.path.isfile(areas_def):
        with open(areas_def, encoding='utf-8') as f:
            area_pairs = re.findall(r'^[A-Z_]+\(([A-Za-z0-9_]+),\s*([A-Za-z0-9_]+)\)', f.read(), re.M)
    areas = [row for row, _ in area_pairs]
    m_def = re.search(r'\bsrcs=\(([^)]*)\)', text)
    default_srcs = m_def.group(1).split() if m_def else list(core_srcs)
    row_srcs = {}
    cpp_rows = []
    for row, aid in area_pairs:
        srcs = list(shared_incs)
        cpp_path = os.path.join(fuzz_dir, f'{aid}.cpp')
        c_path = os.path.join(fuzz_dir, f'{aid}.c')
        if os.path.isfile(cpp_path):
            cpp_rows.append(row)
            listed = default_srcs
            srcs_path = os.path.join(fuzz_dir, f'{aid}.srcs')
            if os.path.isfile(srcs_path):
                with open(srcs_path, encoding='utf-8') as f:
                    listed = [ln.strip() for ln in f if ln.strip()]
            srcs.extend(listed)
            srcs.extend(lean_fuzz_included_srcs(cpp_path))
        elif os.path.isfile(c_path):
            srcs.extend(lean_fuzz_included_srcs(c_path))
        row_srcs[row] = sorted(set(srcs))
    for fpath in sorted(glob.glob(os.path.join(fuzz_dir, '*.c')) + glob.glob(os.path.join(fuzz_dir, '*.cpp'))):
        shared_incs.extend(s for s in lean_fuzz_included_srcs(fpath) if s not in shared_incs)
    for inc in shared_incs:
        if inc not in core_srcs:
            core_srcs.append(inc)
    row_secs = {}
    if os.path.isfile(cfg):
        with open(cfg, encoding='utf-8') as f:
            for ln in f:
                m_mode = re.search(r'\bFUZZ_MODE=(\S+)', ln)
                m_secs = re.search(r'\bFUZZ_LINK_SECS=(\d+)', ln)
                if m_mode and m_secs:
                    row_secs.setdefault(m_mode.group(1), int(m_secs.group(1)))
    htxt = ''
    if os.path.isfile(harness):
        with open(harness, encoding='utf-8', errors='replace') as f:
            htxt = f.read()
    if 'return -1;' in htxt:
        replay = 'filter'
    elif modes:
        replay = 'env'
    else:
        replay = 'prefix'
    return {
        'pkg_dir': pkg_dir,
        'build_sh': build_sh,
        'prefix': var('FUZZ_ENV_PREFIX')[0],
        'core_srcs': core_srcs,
        'vendor_dirs': sorted(set(re.findall(r'\$T/([A-Za-z0-9_]+)/src/', text))),
        'areas': areas,
        'row_srcs': row_srcs,
        'cpp_rows': cpp_rows,
        'row_secs': row_secs,
        'modes': modes,
        'rows': rows,
        'replay': replay,
    }


def lean_fuzz_build(info, out_dir, tree_dir=None, san_flags=None, skip_lean=False, timeout=None, areas=None, build_jobs=None):
    env = os.environ.copy()
    pre = info['prefix']
    if build_jobs and 'LEAN_FUZZ_JOBS' not in env:
        env['LEAN_FUZZ_JOBS'] = str(build_jobs)
    env[f'{pre}_FUZZ_OUT'] = out_dir
    if areas:
        env[f'{pre}_AREAS'] = ','.join(areas)
    if tree_dir:
        env[f'{pre}_TREE'] = tree_dir
    if san_flags is not None:
        env[f'{pre}_SAN_FLAGS'] = san_flags
    if skip_lean:
        env[f'{pre}_SKIP_LEAN'] = '1'
    r = run_killpg(['bash', info['build_sh']], env=env, text=True, timeout=timeout)
    if r.returncode != 0:
        raise RuntimeError(f'fuzz_build.sh failed for {info["pkg_dir"]} (rc={r.returncode}):\n{(r.stderr or "")[-1200:]}')
    return (r.stdout or '').strip().splitlines()[-1]

def select_mutation_backend(root, model, has_configs=False):
    if model.startswith('lean/'):
        sub = model.split('/', 1)[1]
        if lean_fuzz_info(root, sub):
            return ('lean_fuzz', sub, os.path.join(root, 'lean', sub))
        raise ValueError(f'unsupported model for mutation testing: {model}')
    if model.startswith(('components/', 'models/')):
        tdir = os.path.join(root, model)
        if os.path.isfile(os.path.join(tdir, 'link', 'fuzz_tlac_build.sh')):
            return ('fuzz_tlac', model.split('/', 1)[1], tdir)
        raise ValueError(f'unsupported model for mutation testing: {model}')
    if lean_fuzz_info(root, model):
        if has_fuzz_tlac(root, model):
            tla_dir = repo.model_dir(model, root)
            tla_scope = os.path.join(tla_dir, 'scope')
            if has_configs or (os.path.isfile(tla_scope) and parse_scope(tla_scope)):
                return ('fuzz_tlac', model, tla_dir)
        return ('lean_fuzz', model, os.path.join(root, 'lean', model))
    if has_fuzz_tlac(root, model):
        return ('fuzz_tlac', model, repo.model_dir(model, root))
    raise ValueError(f'unsupported model for mutation testing: {model}')


def lean_fuzz_vendor_dir(info, rel_file):
    top = rel_file.split('/', 1)[0]
    return top if '/' in rel_file and top in info.get('vendor_dirs', ()) else None


def lean_fuzz_affected(info, rel_file):
    if lean_fuzz_vendor_dir(info, rel_file):
        return True
    return rel_file in info['core_srcs'] if rel_file.endswith(CPP_SRC_EXTS) else True


def lean_fuzz_rows(info, rel_file):
    row_srcs = info.get('row_srcs')
    if not row_srcs:
        return ['*'] if lean_fuzz_affected(info, rel_file) else []
    if lean_fuzz_vendor_dir(info, rel_file):
        return list(row_srcs)
    if rel_file.endswith(CPP_SRC_EXTS):
        return [r for r, srcs in row_srcs.items() if rel_file in srcs]
    return [r for r in row_srcs if r in info.get('cpp_rows', ())]


def summarize_fuzz_kill(tag, rc, out, err):
    text = (err or '') + '\n' + (out or '')
    markers = ('MISMATCH', 'ERROR: AddressSanitizer', 'ERROR: UndefinedBehaviorSanitizer', 'ERROR: libFuzzer', 'runtime error:', 'Assertion', 'Assumption', 'CHECK_NONFATAL')
    for ln in text.splitlines():
        st = ln.strip()
        if any(mk in st for mk in markers):
            return f'{tag}:{st[:80]}'
    return f'{tag}:rc({rc})'


def detect_nix_rpaths(cxx):
    dirs = []
    seen = set()

    def add(path):
        if path and os.path.isdir(path) and path not in seen:
            seen.add(path)
            dirs.append(path)

    cxx_bin = shutil.which(cxx) or cxx
    nix_dir = os.path.join(os.path.dirname(os.path.dirname(cxx_bin)), 'nix-support')
    if os.path.isfile(os.path.join(nix_dir, 'dynamic-linker')):
        orig_libc = os.path.join(nix_dir, 'orig-libc')
        if os.path.isfile(orig_libc):
            with open(orig_libc, encoding='utf-8') as f:
                add(os.path.join(f.read().strip(), 'lib'))
        for fn in ('cc-ldflags', 'libcxx-ldflags', 'libc-ldflags'):
            fp = os.path.join(nix_dir, fn)
            if os.path.isfile(fp):
                with open(fp, encoding='utf-8') as f:
                    toks = f.read().split()
                for tok in toks:
                    if tok.startswith('-L'):
                        add(tok[2:])
        for tok in shlex.split(os.environ.get('NIX_LDFLAGS', '')):
            if tok.startswith('-L'):
                add(tok[2:])
    return dirs


def detect_runtime_lib_dirs(core_build, base_cxx=''):
    dirs = []
    seen = set()

    def add_dir(path):
        if not path:
            return
        real = os.path.realpath(path)
        if os.path.isdir(real) and real not in seen:
            seen.add(real)
            dirs.append(real)

    cmake_cache = os.path.join(core_build, 'CMakeCache.txt') if core_build else ''
    if cmake_cache and os.path.isfile(cmake_cache):
        try:
            with open(cmake_cache, encoding='utf-8', errors='replace') as f:
                text = f.read()
            for m in re.finditer(r'(/nix/store/[^\s:;="\'()]+/lib(?:64)?)(?=/|[\s:;="\'()]|$)', text):
                if 'glibc-' not in m.group(1):
                    add_dir(m.group(1))
        except OSError:
            pass

    for sys_dir in ('/usr/lib/x86_64-linux-gnu', '/lib/x86_64-linux-gnu'):
        add_dir(sys_dir)

    return dirs


def runtime_rpath_ldflags(core_build, base_cxx='', base_ldflags=''):
    toks = shlex.split(base_ldflags) if base_ldflags else []
    nix_dirs = detect_nix_rpaths(base_cxx) if base_cxx else []
    rt_dirs = detect_runtime_lib_dirs(core_build, base_cxx)
    dirs = []
    seen = set()
    for d in nix_dirs + rt_dirs:
        if d not in seen:
            seen.add(d)
            dirs.append(d)
    if dirs:
        if '-Wl,--disable-new-dtags' not in toks:
            toks.append('-Wl,--disable-new-dtags')
        for d in dirs:
            fl = f'-Wl,-rpath,{d}'
            if fl not in toks:
                toks.append(fl)
    return ' '.join(shlex.quote(t) for t in toks)


LEAN_REPLAY_SAN = '-fsanitize=fuzzer'
LEAN_WARM_MIN_RUNS = 4000
LEAN_WARM_MAX_SECS = 60
LEAN_MUT_FUZZ_RUNS = 2000
LEAN_MUT_FUZZ_MIN_SECS = 2
LEAN_MUT_FUZZ_MAX_SECS = 10
LEAN_MUT_FUZZ_SEED = 7
LEAN_MUT_BUILD_JOBS = 4
LEAN_STAGE_SPLIT = 6
LEAN_FUZZ_DONE_RE = re.compile(r'^Done (\d+) runs in (\d+) second', re.M)
LEAN_CORPUS_CACHE_SCHEMA = 'mutate-corpus-v1'
LEAN_CORPUS_CODE_EXTS = ('.c', '.h', '.cpp', '.cc', '.cxx', '.hpp')


def lean_fuzz_corpus_cache_dir(root, pkg):
    return os.path.join(root, 'out', 'mutate_corpus', pkg)


def lean_fuzz_corpus_mode_key(m_name):
    if m_name is None:
        return '_default'
    return re.sub(r'[^A-Za-z0-9_.-]+', '_', m_name)


def _hash_file_into(h, tag, path):
    h.update(f'F\0{tag}\0'.encode('utf-8'))
    if not os.path.isfile(path):
        h.update(b'M\0')
        return
    h.update(b'P\0')
    with open(path, 'rb') as f:
        while True:
            chunk = f.read(65536)
            if not chunk:
                break
            h.update(chunk)
    h.update(b'\0')


def _hash_tree_into(h, tag_prefix, base_dir, exts=None, extra_names=(), skip_dirs=('.lake', '__pycache__', '.git')):
    if not os.path.isdir(base_dir):
        return
    for dp, dns, fns in os.walk(base_dir):
        dns[:] = sorted(d for d in dns if d not in skip_dirs)
        for fn in sorted(fns):
            if exts is not None and not fn.endswith(exts) and fn not in extra_names:
                continue
            fp = os.path.join(dp, fn)
            rel = os.path.relpath(fp, base_dir).replace('\\', '/')
            _hash_file_into(h, f'{tag_prefix}/{rel}', fp)


def _git_head_sha(path):
    if not path or not os.path.isdir(path):
        return ''
    try:
        r = subprocess.run(
            ['git', '-C', path, 'rev-parse', 'HEAD'],
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
        )
    except (OSError, subprocess.SubprocessError):
        return ''
    return r.stdout.strip() if r.returncode == 0 else ''


def lean_fuzz_corpus_base_fingerprint(root, pkg, info, core_src):
    h = hashlib.sha256()
    h.update(f'{LEAN_CORPUS_CACHE_SCHEMA}\0{pkg}\0'.encode('utf-8'))
    h.update(f'core_head\0{_git_head_sha(core_src)}\0'.encode('utf-8'))

    pkg_dir = info.get('pkg_dir') or os.path.join(root, 'lean', pkg)
    link_dir = os.path.join(pkg_dir, 'link')
    lean_dir = os.path.join(pkg_dir, 'lean')

    core_files = set(info.get('core_srcs', ()))
    scope_path = os.path.join(pkg_dir, 'scope')
    if os.path.isfile(scope_path):
        core_files.update(parse_scope(scope_path).keys())
    for rel in sorted(core_files):
        _hash_file_into(h, f'core/{rel}', os.path.join(core_src, rel))

    for vdir in sorted(set(info.get('vendor_dirs', ()))):
        for sub in ('src', 'include'):
            _hash_tree_into(h, f'vendor/{vdir}/{sub}', os.path.join(core_src, vdir, sub), exts=LEAN_CORPUS_CODE_EXTS)

    for fn in ('fuzz_lean.cpp', 'fuzz_build.sh', 'configs.txt'):
        _hash_file_into(h, f'link/{fn}', os.path.join(link_dir, fn))
    _hash_tree_into(h, 'link/fuzz', os.path.join(link_dir, 'fuzz'))

    _hash_tree_into(h, 'lean', lean_dir, exts=('.lean',), extra_names=('lakefile.toml', 'lean-toolchain'))

    uses_common = False
    lakefile = os.path.join(lean_dir, 'lakefile.toml')
    if os.path.isfile(lakefile):
        try:
            with open(lakefile, encoding='utf-8', errors='replace') as lf:
                ltxt = lf.read()
            if '../../common' in ltxt or 'name = "common"' in ltxt:
                uses_common = True
        except OSError:
            pass
    build_sh = info.get('build_sh') or os.path.join(link_dir, 'fuzz_build.sh')
    if not uses_common and os.path.isfile(build_sh):
        try:
            with open(build_sh, encoding='utf-8', errors='replace') as bf:
                if 'FUZZ_COMMON_OBJS' in bf.read():
                    uses_common = True
        except OSError:
            pass
    if uses_common:
        common_dir = os.path.join(root, 'lean', 'common')
        _hash_tree_into(h, 'lean_common', common_dir, exts=('.lean',), extra_names=('lakefile.toml', 'lean-toolchain'))

    for tool_fn in ('lean_fuzz_common.sh', 'lean_fuzz_common.h'):
        tool_fp = os.path.join(root, 'tools', tool_fn)
        if os.path.isfile(tool_fp):
            _hash_file_into(h, f'tools/{tool_fn}', tool_fp)

    return h.hexdigest()


def lean_fuzz_corpus_mode_fingerprint(base_fp, pkg, m_idx, m_name, replay):
    payload = f'{base_fp}\0{pkg}\0{m_idx}\0{"" if m_name is None else m_name}\0{replay}'
    return hashlib.sha256(payload.encode('utf-8')).hexdigest()


def lean_fuzz_corpus_cache_load(root, pkg, m_idx, m_name, replay, mode_fp, plan):
    mode_dir = os.path.join(lean_fuzz_corpus_cache_dir(root, pkg), lean_fuzz_corpus_mode_key(m_name))
    meta_path = os.path.join(mode_dir, 'meta.json')
    files_dir = os.path.join(mode_dir, 'files')
    if not os.path.isfile(meta_path):
        return None
    try:
        with open(meta_path, encoding='utf-8') as f:
            meta = json.load(f)
    except (OSError, ValueError):
        return None
    if not isinstance(meta, dict):
        return None
    if meta.get('schema') != LEAN_CORPUS_CACHE_SCHEMA:
        return None
    if meta.get('pkg') != pkg or meta.get('mode') != m_name or meta.get('replay') != replay or meta.get('m_idx') != m_idx:
        return None
    if meta.get('fingerprint') != mode_fp:
        return None
    wp = meta.get('warm_plan')
    if not isinstance(wp, dict):
        return None
    req_first, req_min_runs, req_max_secs = plan
    try:
        if (
            int(wp['first']) < req_first
            or int(wp['min_runs']) < req_min_runs
            or int(wp['max_secs']) < req_max_secs
        ):
            return None
        rate = float(meta.get('rate', 0.0))
        expected_files = int(meta.get('corpus_files', -1))
    except (KeyError, TypeError, ValueError):
        return None
    if bool(meta.get('skipped', False)):
        return m_idx, m_name, None, 0.0
    if not os.path.isdir(files_dir):
        return None
    try:
        present = [fn for fn in os.listdir(files_dir) if os.path.isfile(os.path.join(files_dir, fn))]
    except OSError:
        return None
    if not present or (expected_files >= 0 and len(present) != expected_files):
        return None
    return m_idx, m_name, files_dir, rate


def lean_fuzz_corpus_cache_save(root, pkg, m_idx, m_name, replay, mode_fp, plan, mdir, rate):
    cache_pkg_dir = lean_fuzz_corpus_cache_dir(root, pkg)
    os.makedirs(cache_pkg_dir, exist_ok=True)
    mode_key = lean_fuzz_corpus_mode_key(m_name)
    target_dir = os.path.join(cache_pkg_dir, mode_key)
    stage_dir = tempfile.mkdtemp(prefix=f'.tmp_{mode_key}_', dir=cache_pkg_dir)
    old_dir = None
    try:
        stage_files = os.path.join(stage_dir, 'files')
        os.makedirs(stage_files, exist_ok=True)
        corpus_files = 0
        corpus_bytes = 0
        skipped = mdir is None
        if not skipped and os.path.isdir(mdir):
            for fn in sorted(os.listdir(mdir)):
                src_f = os.path.join(mdir, fn)
                if os.path.isfile(src_f):
                    dst_f = os.path.join(stage_files, fn)
                    shutil.copy2(src_f, dst_f)
                    corpus_files += 1
                    corpus_bytes += os.path.getsize(dst_f)
        first, min_runs, max_secs = plan
        meta = {
            'schema': LEAN_CORPUS_CACHE_SCHEMA,
            'pkg': pkg,
            'mode': m_name,
            'replay': replay,
            'm_idx': m_idx,
            'fingerprint': mode_fp,
            'warm_plan': {
                'first': int(first),
                'min_runs': int(min_runs),
                'max_secs': int(max_secs),
            },
            'rate': float(rate),
            'skipped': skipped,
            'corpus_files': corpus_files,
            'corpus_bytes': corpus_bytes,
        }
        with open(os.path.join(stage_dir, 'meta.json'), 'w', encoding='utf-8') as mf:
            json.dump(meta, mf, indent=2, sort_keys=True)
            mf.write('\n')
        if os.path.exists(target_dir):
            cand_old = os.path.join(cache_pkg_dir, f'.old_{mode_key}_{os.getpid()}_{threading.get_ident()}_{time.monotonic_ns()}')
            try:
                os.rename(target_dir, cand_old)
                old_dir = cand_old
            except FileNotFoundError:
                pass
        try:
            os.rename(stage_dir, target_dir)
            stage_dir = None
        except OSError:
            if old_dir and not os.path.exists(target_dir):
                try:
                    os.rename(old_dir, target_dir)
                    old_dir = None
                except OSError:
                    pass
    finally:
        if stage_dir and os.path.exists(stage_dir):
            shutil.rmtree(stage_dir, ignore_errors=True)
        if old_dir and os.path.exists(old_dir):
            shutil.rmtree(old_dir, ignore_errors=True)


def lean_fuzz_corpus_cache_invalidate(root, pkg, items):
    cache_pkg_dir = lean_fuzz_corpus_cache_dir(root, pkg)
    for _, m_name in items:
        target_dir = os.path.join(cache_pkg_dir, lean_fuzz_corpus_mode_key(m_name))
        if os.path.exists(target_dir):
            shutil.rmtree(target_dir, ignore_errors=True)


def _materialize_lean_fuzz_corpus(pkg, corpus_dir, raw_results, replay, all_modes):
    if os.path.exists(corpus_dir):
        shutil.rmtree(corpus_dir, ignore_errors=True)
    os.makedirs(corpus_dir, exist_ok=True)
    ordered = sorted(raw_results, key=lambda d: d[0])
    skipped = [m_name for _, m_name, mdir, _ in ordered if mdir is None]
    row_rate = {m_name: rate for _, m_name, mdir, rate in ordered if mdir is not None and m_name is not None}
    mode_dirs = [d[:3] for d in ordered if d[2] is not None]
    if not mode_dirs:
        raise RuntimeError(f'clean {pkg} fuzz warmup: no implemented mode among {", ".join(skipped)}')
    mode_corpora = []
    for m_idx, m_name, mdir in mode_dirs:
        prefix = bytes([m_idx]) if replay == 'prefix' and all_modes else b''
        cdir = corpus_dir
        if replay == 'env':
            cdir = os.path.join(corpus_dir, m_name)
            os.makedirs(cdir, exist_ok=True)
            mode_corpora.append((m_name, cdir))
        for fn in sorted(os.listdir(mdir)):
            src_f = os.path.join(mdir, fn)
            if os.path.isfile(src_f):
                with open(src_f, 'rb') as rf:
                    raw = rf.read()
                with open(os.path.join(cdir, f'm{m_idx:02d}_{fn}'), 'wb') as wf:
                    wf.write(prefix + raw)
    corpus_paths = [os.path.join(dp, fn) for dp, _, fns in os.walk(corpus_dir) for fn in fns]
    corpus_files = len(corpus_paths)
    corpus_bytes = sum(os.path.getsize(fp) for fp in corpus_paths)
    if corpus_files == 0:
        raise RuntimeError(f'clean {pkg} fuzz warmup produced empty corpus')
    return skipped, row_rate, mode_dirs, mode_corpora, corpus_files, corpus_bytes


def lean_fuzz_done_runs(err):
    m = LEAN_FUZZ_DONE_RE.findall(err or '')
    return (int(m[-1][0]), int(m[-1][1])) if m else (0, 0)


def lean_fuzz_warm_plan(info, m_name, wsecs):
    first = max(wsecs, info.get('row_secs', {}).get(m_name, 0))
    if info.get('replay') != 'env' or m_name is None:
        return first, 0, 0
    return first, LEAN_WARM_MIN_RUNS, max(first, LEAN_WARM_MAX_SECS)


def lean_fuzz_fuzz_secs(rate):
    if rate <= 0:
        return LEAN_MUT_FUZZ_MAX_SECS
    return int(min(LEAN_MUT_FUZZ_MAX_SECS, max(LEAN_MUT_FUZZ_MIN_SECS, -(-LEAN_MUT_FUZZ_RUNS // rate))))


def prepare_lean_fuzz_reference(
    pkg,
    root,
    core_src,
    core_build,
    work_dir,
    warmup_secs,
    jobs,
    muts,
    modes=None,
    refresh_corpus=False,
    use_corpus_cache=True,
):
    info = lean_fuzz_info(root, pkg)
    corpus_dir = os.path.join(work_dir, 'corpus')
    os.makedirs(corpus_dir, exist_ok=True)
    all_modes = info['modes']
    if modes:
        unknown = [c for c in modes if info.get('rows', {}).get(c, c) not in all_modes]
        if unknown:
            raise ValueError(f'unknown --configs row for {pkg}: {", ".join(unknown)} (known: {", ".join(all_modes) or "none"})')
        modes = [info.get('rows', {}).get(c, c) for c in modes]
    sel = [(i, m) for i, m in enumerate(all_modes) if not modes or m in modes]
    replay = info.get('replay', 'prefix')
    wsecs = warmup_secs if warmup_secs is not None else (3 if all_modes and replay != 'env' else 10)
    items = sel or [(0, None)]
    refresh = bool(refresh_corpus or os.environ.get('MUTATE_REFRESH_CORPUS', '').strip().lower() in ('1', 'true', 'yes'))

    plans = {it: lean_fuzz_warm_plan(info, it[1], wsecs) for it in items}
    mode_fps = {}
    if use_corpus_cache:
        base_fp = lean_fuzz_corpus_base_fingerprint(root, pkg, info, core_src)
        for m_idx, m_name in items:
            mode_fps[(m_idx, m_name)] = lean_fuzz_corpus_mode_fingerprint(base_fp, pkg, m_idx, m_name, replay)

    def run_warm_items(target_items, out_sub, skip_lean=False):
        t_b0 = time.monotonic()
        warm_areas = [m for _, m in target_items] if info.get('areas') else None
        warm_out = os.path.join(work_dir, out_sub)
        if os.path.exists(warm_out):
            shutil.rmtree(warm_out, ignore_errors=True)
        warmup_bin = lean_fuzz_build(info, warm_out, areas=warm_areas, skip_lean=skip_lean)
        dt_build = time.monotonic() - t_b0

        t_w0 = time.monotonic()

        def warm(item):
            m_idx, m_name = item
            mdir = os.path.join(work_dir, f'{out_sub}_mode_{m_idx}')
            if os.path.exists(mdir):
                shutil.rmtree(mdir, ignore_errors=True)
            os.makedirs(mdir, exist_ok=True)
            menv = dict(os.environ, ASAN_OPTIONS='detect_leaks=0', UBSAN_OPTIONS='print_stacktrace=1:halt_on_error=1')
            if m_name is not None:
                with open(os.path.join(mdir, 'seed'), 'wb') as sf:
                    sf.write(bytes([m_idx]))
                menv['FUZZ_MODE'] = m_name
            first, min_runs, max_secs = plans[item]
            base = [warmup_bin, mdir, '-len_control=0', '-reduce_inputs=0', '-rss_limit_mb=0', f'-artifact_prefix={mdir}/']
            phases = [['-seed=1', f'-max_total_time={first}']]
            runs = secs = 0
            while phases:
                extra = phases.pop()
                budget = int(extra[-1].split('=')[1])
                r = run_killpg(base + extra, env=menv, text=True, timeout=max(60, budget * 4 + 60))
                if r.returncode != 0:
                    if m_name is not None and LEAN_FUZZ_UNAVAILABLE in (r.stderr or ''):
                        return m_idx, m_name, None, 0.0
                    raise RuntimeError(f'clean {pkg} fuzz warmup failed on mode {m_name}: rc={r.returncode}\n{r.stderr[-800:]}')
                n, t = lean_fuzz_done_runs(r.stderr)
                runs, secs = runs + n, secs + max(t, 1)
                if extra[0] == '-seed=1' and runs < min_runs and secs < max_secs:
                    phases.append(['-seed=2', f'-runs={len(os.listdir(mdir)) + min_runs - runs}', f'-max_total_time={max_secs - secs}'])
            return m_idx, m_name, mdir, runs / secs if secs else 0.0

        with concurrent.futures.ThreadPoolExecutor(max_workers=max(1, min(len(target_items), jobs))) as wex:
            fresh = [fut.result() for fut in [wex.submit(warm, it) for it in target_items]]
        if use_corpus_cache:
            for m_idx, m_name, mdir, rate in fresh:
                lean_fuzz_corpus_cache_save(
                    root, pkg, m_idx, m_name, replay, mode_fps[(m_idx, m_name)], plans[(m_idx, m_name)], mdir, rate,
                )
        dt_warm = time.monotonic() - t_w0
        return fresh, dt_build, dt_warm

    cached_results = []
    need_warm = []
    if use_corpus_cache and not refresh:
        for item in items:
            m_idx, m_name = item
            hit = lean_fuzz_corpus_cache_load(root, pkg, m_idx, m_name, replay, mode_fps[item], plans[item])
            if hit is not None:
                cached_results.append(hit)
            else:
                need_warm.append(item)
    else:
        need_warm = list(items)

    cache_hits = len(cached_results)
    cache_total = len(items)
    if need_warm:
        fresh_results, t_build, t_warmup = run_warm_items(need_warm, 'warmup', skip_lean=False)
    else:
        fresh_results = []
        t_build = 0.0
        t_warmup = 0.0

    skipped, row_rate, mode_dirs, mode_corpora, corpus_files, corpus_bytes = _materialize_lean_fuzz_corpus(
        pkg, corpus_dir, cached_results + fresh_results, replay, all_modes,
    )

    t2 = time.monotonic()
    fb_build = 0.0
    fb_warm = 0.0
    build_areas = [m for _, m, _ in mode_dirs] if info.get('areas') else None
    ref = {
        'info': info, 'corpus_dir': corpus_dir, 'corpus_files': corpus_files, 'corpus_bytes': corpus_bytes,
        'mode_corpora': mode_corpora, 'build_areas': build_areas, 'skipped_modes': skipped,
    }
    ref_bin = lean_fuzz_build(
        info, os.path.join(work_dir, 'ref'), san_flags=LEAN_REPLAY_SAN, skip_lean=bool(need_warm), areas=build_areas,
    )
    row_replay = {}
    rc, out, err, tag = lean_fuzz_replay(ref, ref_bin, work_dir, 120, times=row_replay)
    if rc != 0 and cache_hits > 0:
        print(
            f'  ref {pkg}: cached corpus replay failed{tag} (rc={rc}); invalidating cache and re-warming',
            flush=True,
        )
        lean_fuzz_corpus_cache_invalidate(root, pkg, items)
        fresh_results, fb_build, fb_warm = run_warm_items(items, 'warmup_retry', skip_lean=True)
        t_build += fb_build
        t_warmup += fb_warm
        cache_hits = 0
        skipped, row_rate, mode_dirs, mode_corpora, corpus_files, corpus_bytes = _materialize_lean_fuzz_corpus(
            pkg, corpus_dir, fresh_results, replay, all_modes,
        )
        new_build_areas = [m for _, m, _ in mode_dirs] if info.get('areas') else None
        ref.update({
            'corpus_files': corpus_files, 'corpus_bytes': corpus_bytes,
            'mode_corpora': mode_corpora, 'build_areas': new_build_areas, 'skipped_modes': skipped,
        })
        if new_build_areas != build_areas:
            build_areas = new_build_areas
            ref_bin = lean_fuzz_build(
                info, os.path.join(work_dir, 'ref'), san_flags=LEAN_REPLAY_SAN, skip_lean=True, areas=build_areas,
            )
        row_replay = {}
        rc, out, err, tag = lean_fuzz_replay(ref, ref_bin, work_dir, 120, times=row_replay)
    if rc != 0:
        raise RuntimeError(f'clean {pkg} replay failed{tag}: rc={rc}\n{(err or "")[-800:]}')
    t_replay = max(0.0, time.monotonic() - t2 - fb_build - fb_warm)

    built = set(build_areas) if build_areas is not None else None
    ref['rows'] = {}
    for f in sorted({m['file'] for m in muts}):
        rows = lean_fuzz_rows(info, f)
        ref['rows'][f] = rows if built is None or rows == ['*'] else [r for r in rows if r in built]
    ref['affected'] = {f: bool(rows) for f, rows in ref['rows'].items()}
    ref['ref_bin'] = ref_bin
    ref['fuzz_secs'] = {m: lean_fuzz_fuzz_secs(row_rate.get(m, 0.0)) for m, _ in mode_corpora}
    ref['row_replay_secs'] = row_replay
    ref.update({
        'build_secs': t_build, 'warmup_secs': t_warmup, 'replay_secs': t_replay,
        'corpus_cache_hits': cache_hits, 'corpus_cache_total': cache_total,
    })
    skip_s = f' skipped={",".join(skipped)}' if skipped else ''
    cache_s = f' cached={cache_hits}/{cache_total}' if use_corpus_cache else ' cached=off'
    print(
        f'  ref {pkg}: build={t_build:.1f}s warmup={t_warmup:.1f}s replay_prep={t_replay:.1f}s '
        f'corpus={corpus_files} files ({corpus_bytes / 1024:.1f} KB){cache_s}{skip_s}',
        flush=True,
    )
    return ref


def lean_fuzz_replay(ref, bin_path, art_dir, timeout, rows=None, times=None):
    runs = ref.get('mode_corpora') or [(None, ref['corpus_dir'])]
    if rows is not None and ref.get('mode_corpora'):
        cdirs = dict(runs)
        runs = [(r, cdirs[r]) for r in rows if r in cdirs]
    for m_name, cdir in runs:
        env = os.environ.copy()
        if m_name is not None:
            env['FUZZ_MODE'] = m_name
        t0 = time.monotonic()
        tlim = lean_replay_row_timeout(ref.get('row_replay_secs', {}).get(m_name), fallback=timeout)
        rr = run_killpg([bin_path, '-runs=0', f'-artifact_prefix={art_dir}/', cdir], env=env, text=True, timeout=tlim)
        if times is not None:
            times[m_name] = time.monotonic() - t0
        if rr.returncode != 0:
            return rr.returncode, rr.stdout, rr.stderr, f' on mode {m_name}' if m_name else ''
    return 0, '', '', ''


def lean_fuzz_fuzz_row(ref, row, bin_path, cdir, job_dir):
    secs = int(ref['fuzz_secs'].get(row, LEAN_MUT_FUZZ_MAX_SECS) + 2 * ref.get('row_replay_secs', {}).get(row, 0.0) + 1)
    new_dir = os.path.join(job_dir, f'fz_{row}')
    art = os.path.join(job_dir, f'fz_art_{row}')
    os.makedirs(new_dir, exist_ok=True)
    os.makedirs(art, exist_ok=True)
    cmd = [
        bin_path, new_dir, cdir, f'-seed={LEAN_MUT_FUZZ_SEED}', '-len_control=0', '-reduce_inputs=0',
        '-rss_limit_mb=0', '-timeout=30', f'-max_total_time={secs}', f'-artifact_prefix={art}/',
    ]
    try:
        rr = run_killpg(cmd, env=dict(os.environ, FUZZ_MODE=row), text=True, timeout=secs + 90)
    except subprocess.TimeoutExpired:
        return 'KILLED', f'fuzz:{row}:timeout'
    if rr.returncode == 0:
        return 'SURVIVED', ''
    found = sorted(os.listdir(art))
    if found and not lean_fuzz_ref_passes(ref, row, os.path.join(art, found[0])):
        return 'REF_FAIL', row
    return 'KILLED', summarize_fuzz_kill(f'fuzz:{row}', rr.returncode, rr.stdout, rr.stderr)


def lean_fuzz_mutant_fuzz(ref, job_dir, row_bins):
    corpora = dict(ref.get('mode_corpora') or [])
    row_bins = [(row, b) for row, b in row_bins if row in corpora]
    spare = ref.get('spare')
    extra = 0
    while spare is not None and extra + 1 < len(row_bins) and spare.acquire(blocking=False):
        extra += 1
    results = {}
    try:
        with concurrent.futures.ThreadPoolExecutor(max_workers=extra + 1) as ex:
            futs = {ex.submit(lean_fuzz_fuzz_row, ref, row, b, corpora[row], job_dir): row for row, b in row_bins}
            for fut in concurrent.futures.as_completed(futs):
                try:
                    res = fut.result()
                except concurrent.futures.CancelledError:
                    continue
                results[futs[fut]] = res
                if res[0] == 'KILLED':
                    for other in futs:
                        other.cancel()
    finally:
        for _ in range(extra):
            spare.release()
    for row, _ in row_bins:
        if results.get(row, ('',))[0] == 'KILLED':
            return results[row]
    ref_fail = [row for row, _ in row_bins if results.get(row, ('',))[0] == 'REF_FAIL']
    return 'SURVIVED', f'ref_fails:{",".join(ref_fail)}' if ref_fail else ''


def lean_fuzz_slot_runner(run, ref, total):
    lock = threading.Lock()
    started = [0]
    ref['spare'] = threading.Semaphore(0)

    def go(i, m):
        with lock:
            started[0] += 1
        try:
            return run(i, m)
        finally:
            with lock:
                idle = started[0] >= total
            if idle:
                ref['spare'].release()
    return go


def lean_fuzz_row_stages(ref, rows):
    times = ref.get('row_replay_secs', {})
    order = sorted(rows, key=lambda r: times.get(r, 0.0))
    if len(order) <= LEAN_STAGE_SPLIT:
        return [order]
    k = -(-len(order) // 3)
    return [order[:k], order[k:]]


def lean_fuzz_ref_passes(ref, row, input_path):
    env = dict(os.environ, FUZZ_MODE=row)
    try:
        rr = run_killpg([ref['ref_bin'], '-runs=1', '-timeout=30', input_path], env=env, text=True, timeout=120)
    except subprocess.TimeoutExpired:
        return False
    return rr.returncode == 0


def write_lean_fuzz_tree(info, core_src, tree_dir, mut):
    rel_file = mut['file']
    vdir = lean_fuzz_vendor_dir(info, rel_file)
    if vdir:
        for sub in ('src', 'include'):
            src = os.path.join(core_src, vdir, sub)
            if os.path.isdir(src):
                shutil.copytree(src, os.path.join(tree_dir, vdir, sub))
    write_mutated_file(os.path.join(core_src, rel_file), os.path.join(tree_dir, rel_file), mut)


def run_lean_fuzz_mutant(pkg, idx, mut, root, core_src, core_build, work_dir, ref):
    rel_file = mut['file']
    rows = ref['rows'].get(rel_file) if 'rows' in ref else (['*'] if ref['affected'].get(rel_file) else [])
    if not rows:
        return (idx, mut, 'NOT_LINKED', '')
    env_rows = None if rows == ['*'] or not ref.get('mode_corpora') else rows
    build_areas = ref.get('build_areas')
    if build_areas is not None and env_rows is not None:
        build_areas = [a for a in build_areas if a in env_rows]
    stages = lean_fuzz_row_stages(ref, env_rows) if env_rows is not None else [None]
    job_dir = os.path.join(work_dir, f'm_{idx:04d}')
    if os.path.exists(job_dir):
        shutil.rmtree(job_dir)
    tree_dir = os.path.join(job_dir, 'tree')
    write_lean_fuzz_tree(ref['info'], core_src, tree_dir, mut)
    try:
        row_bins = []
        for si, stage in enumerate(stages):
            areas = build_areas if stage is None or build_areas is None else [a for a in stage if a in build_areas]
            try:
                bin_path = lean_fuzz_build(
                    ref['info'], os.path.join(job_dir, f'out{si}'), tree_dir=tree_dir, san_flags=LEAN_REPLAY_SAN, skip_lean=True,
                    areas=areas, build_jobs=LEAN_MUT_BUILD_JOBS,
                )
            except RuntimeError:
                return (idx, mut, 'BUILD_ERR', '')
            try:
                rc, out, err, tag = lean_fuzz_replay(ref, bin_path, job_dir, 60, rows=stage)
            except subprocess.TimeoutExpired:
                return (idx, mut, 'KILLED', 'replay:timeout')
            if rc != 0:
                return (idx, mut, 'KILLED', summarize_fuzz_kill('replay', rc, out, err))
            row_bins.extend((row, bin_path) for row in stage or ())
        if row_bins and ref.get('fuzz_secs'):
            status, why = lean_fuzz_mutant_fuzz(ref, job_dir, row_bins)
            return (idx, mut, status, why)
        return (idx, mut, 'SURVIVED', '')
    finally:
        shutil.rmtree(job_dir, ignore_errors=True)


def _count_by_cat(mutants):
    out = {}
    for m in mutants:
        out[m['cat']] = out.get(m['cat'], 0) + 1
    return {k: out[k] for k in sorted(out.keys())}


def _extract_mutate_records(payload):
    if not isinstance(payload, dict):
        return []
    if isinstance(payload.get('models'), list):
        return [r for r in payload['models'] if isinstance(r, dict)]
    if 'model' in payload:
        return [payload]
    return []


def _merge_mutate_json(path, payload):
    merged = {}
    if os.path.isfile(path):
        try:
            with open(path, encoding='utf-8') as f_in:
                old = json.load(f_in)
            for rec in _extract_mutate_records(old):
                key = (rec.get('model_dir') or rec.get('model', ''), rec.get('backend', ''))
                merged[key] = rec
        except (OSError, ValueError):
            pass
    for rec in _extract_mutate_records(payload):
        key = (rec.get('model_dir') or rec.get('model', ''), rec.get('backend', ''))
        merged[key] = rec
    records = [merged[k] for k in sorted(merged.keys())]
    grand_candidates = sum(int(r.get('candidates', 0)) for r in records)
    grand_selected = sum(int(r.get('selected', 0)) for r in records)
    grand_killed = sum(int(r.get('killed', 0)) for r in records)
    grand_survived = sum(int(r.get('survived', 0)) for r in records)
    grand_build_err = sum(int(r.get('build_fail', 0)) for r in records)
    grand_not_linked = sum(int(r.get('not_linked', 0)) for r in records)
    grand_timeouts = sum(int(r.get('timeout', 0)) for r in records)
    grand_valid = grand_killed + grand_survived
    grand_score = (100.0 * grand_killed / grand_valid) if grand_valid else 0.0
    grand_by_op = {}
    for rec in records:
        for cat, st in (rec.get('by_operator') or {}).items():
            if not isinstance(st, dict):
                continue
            dst = grand_by_op.setdefault(cat, {'total': 0, 'killed': 0, 'survived': 0, 'build_fail': 0, 'timeout': 0, 'not_linked': 0})
            for k in ('total', 'killed', 'survived', 'build_fail', 'timeout', 'not_linked'):
                dst[k] += int(st.get(k, 0))
    return {
        'models': records,
        'totals': {
            'model_count': len(records),
            'candidates': grand_candidates,
            'selected': grand_selected,
            'killed': grand_killed,
            'survived': grand_survived,
            'build_fail': grand_build_err,
            'not_linked': grand_not_linked,
            'timeout': grand_timeouts,
            'valid': grand_valid,
            'mutation_score': round(grand_score, 1),
            'by_operator': {k: grand_by_op[k] for k in sorted(grand_by_op.keys())},
        },
    }


def _write_json_output(path, payload, merge=False):
    if merge and path != '-':
        payload = _merge_mutate_json(path, payload)
    text = json.dumps(payload, indent=2) + '\n'
    if path == '-':
        sys.stdout.write(text)
    else:
        os.makedirs(os.path.dirname(os.path.realpath(path)), exist_ok=True)
        with open(path, 'w', encoding='utf-8') as f_out:
            f_out.write(text)


def _run_extract_only(root, core_src, args):
    models = list(args.models)
    if not models or models == ['all'] or len(models) > 1:
        if not models or models == ['all']:
            targets = []
            for name, kind, _ in discover_models(root):
                if kind == 'lean+fuzz_tlac':
                    targets.append(name)
                    targets.append(f'lean/{name}')
                else:
                    targets.append(name)
            ignore_missing = True
        else:
            targets = models
            ignore_missing = False
        rows = []
        grand_muts = 0
        grand_br_cov = 0
        grand_br_tot = 0
        grand_cats = {}
        for label in targets:
            try:
                backend, _, _, all_muts, branch_cov = extract_model_mutants(
                    root,
                    core_src,
                    label,
                    filter_file=args.filter_file,
                )
            except (ValueError, FileNotFoundError) as exc:
                if ignore_missing:
                    continue
                sys.exit(str(exc))
            by_cat = _count_by_cat(all_muts)
            for k, v in by_cat.items():
                grand_cats[k] = grand_cats.get(k, 0) + v
            grand_muts += len(all_muts)
            grand_br_cov += branch_cov['covered_branches']
            grand_br_tot += branch_cov['total_branches']
            by_file = {}
            for m in all_muts:
                by_file[m['file']] = by_file.get(m['file'], 0) + 1
            rows.append({
                'model': label,
                'backend': backend,
                'candidates': len(all_muts),
                'selected': len(sample_mutants(all_muts, args.limit)),
                'by_operator': by_cat,
                'by_file': {k: by_file[k] for k in sorted(by_file.keys())},
                'scoped_branch_coverage': {
                    'covered_branches': branch_cov['covered_branches'],
                    'total_branches': branch_cov['total_branches'],
                    'coverage_pct': branch_cov['coverage_pct'],
                },
            })
        grand_pct = round((100.0 * grand_br_cov / grand_br_tot) if grand_br_tot else 100.0, 1)
        payload = {
            'models': rows,
            'totals': {
                'model_count': len(rows),
                'candidates': grand_muts,
                'by_operator': {k: grand_cats[k] for k in sorted(grand_cats.keys())},
                'scoped_branch_coverage': {
                    'covered_branches': grand_br_cov,
                    'total_branches': grand_br_tot,
                    'coverage_pct': grand_pct,
                },
            },
        }
        if args.json_out:
            _write_json_output(args.json_out, payload)
        if args.json_out != '-':
            print('| Model | Backend | Candidates | BranchCov | Operators |')
            print('|---|---|---:|---:|---|')
            for r in rows:
                bc = r['scoped_branch_coverage']
                ops_s = ', '.join(f'{k}={v}' for k, v in r['by_operator'].items())
                print(
                    f'| `{r["model"]}` | {r["backend"]} | {r["candidates"]} '
                    f'| {bc["covered_branches"]}/{bc["total_branches"]} ({bc["coverage_pct"]:.1f}%) | {ops_s} |'
                )
            ops_tot = ', '.join(f'{k}={v}' for k, v in payload['totals']['by_operator'].items())
            print(
                f'| **TOTAL ({len(rows)})** | | **{grand_muts}** '
                f'| **{grand_br_cov}/{grand_br_tot} ({grand_pct:.1f}%)** | {ops_tot} |'
            )
        return

    model_name = models[0]
    cfg_list = [c for c in args.configs.split(',') if c] if args.configs else []
    try:
        backend, _, _, all_muts, branch_cov = extract_model_mutants(
            root,
            core_src,
            model_name,
            filter_file=args.filter_file,
            has_configs=bool(cfg_list),
        )
    except (ValueError, FileNotFoundError) as exc:
        sys.exit(str(exc))

    muts = sample_mutants(all_muts, args.limit)
    by_cat = _count_by_cat(all_muts)
    sel_by_cat = _count_by_cat(muts)
    by_file = {}
    for m in all_muts:
        by_file[m['file']] = by_file.get(m['file'], 0) + 1
    payload = {
        'model': model_name,
        'backend': backend,
        'candidates': len(all_muts),
        'selected': len(muts),
        'by_operator': by_cat,
        'selected_by_operator': sel_by_cat,
        'by_file': {k: by_file[k] for k in sorted(by_file.keys())},
        'scoped_branch_coverage': branch_cov,
        'mutants': [
            {
                'file': m['file'],
                'line': m['line'],
                'fn': m['fn'],
                'cat': m['cat'],
                'orig': m['orig'],
                'mut': m['mut'],
            }
            for m in all_muts
        ],
    }
    if args.json_out:
        _write_json_output(args.json_out, payload)
    if args.json_out != '-':
        print(
            f'model={model_name} backend={backend} candidates={len(all_muts)} selected={len(muts)} '
            f'branch_cov={branch_cov["covered_branches"]}/{branch_cov["total_branches"]} ({branch_cov["coverage_pct"]:.1f}%)'
        )
        print('operators: ' + ', '.join(f'{k}={v}' for k, v in by_cat.items()))
        for m in all_muts:
            print(f'  {m["file"]}:{m["line"]} ({m["fn"]}, {m["cat"]}) `{m["orig"]}` -> `{m["mut"]}`')


def _load_dep_graph():
    import dep_graph
    return dep_graph


def resolve_core_paths(root, core_repo=''):
    if core_repo:
        p = os.path.realpath(core_repo)
        if (
            os.path.basename(p) == 'src'
            and not os.path.isdir(os.path.join(p, 'src'))
            and not os.path.exists(os.path.join(p, '.git'))
        ):
            core = os.path.dirname(p)
            core_src = p
        else:
            core = p
            core_src = os.path.join(core, 'src')
        core_build = os.path.realpath(os.environ.get('BITCOIN_BUILD', os.path.join(core, 'build-links')))
        return core, core_src, core_build
    return os.path.realpath(repo.core_dir()), os.path.realpath(repo.core_src()), os.path.realpath(repo.core_build())


def normalize_git_range(core_repo, git_range):
    raw = git_range.strip()
    if not raw:
        raise RuntimeError('empty git range')
    if '..' in raw:
        return raw
    p_parent = subprocess.run(
        ['git', '-C', core_repo, 'rev-parse', '--verify', '--quiet', f'{raw}^'],
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
    )
    if p_parent.returncode == 0:
        return f'{raw}^..{raw}'
    p_commit = subprocess.run(
        ['git', '-C', core_repo, 'rev-parse', '--verify', '--quiet', f'{raw}^{{commit}}'],
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
    )
    if p_commit.returncode == 0:
        p_empty = subprocess.run(
            ['git', '-C', core_repo, 'hash-object', '-t', 'tree', '/dev/null'],
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
            check=True,
        )
        return f'{p_empty.stdout.strip()}..{raw}'
    return raw


def parse_touched_queries(dep_graph, queries):
    touched = {}
    for item in queries:
        raw_file, sym = dep_graph.split_file_symbol(item)
        if raw_file is not None and sym:
            rel_file = dep_graph.normalize_src_path(raw_file)
            if touched.get(rel_file, set()) is not None:
                touched.setdefault(rel_file, set()).add(sym)
        else:
            rel_file = dep_graph.normalize_src_path(item)
            touched[rel_file] = None
    return touched


def filter_scope_by_touched(dep_graph, scope_files, touched):
    filtered = {}
    for rel_file, scoped_fns in scope_files.items():
        norm_file = dep_graph.normalize_src_path(rel_file)
        if norm_file not in touched:
            continue
        touched_syms = touched[norm_file]
        if touched_syms is None:
            filtered[rel_file] = scoped_fns
        elif scoped_fns is None:
            filtered[rel_file] = set(touched_syms)
        else:
            matched_fns = {
                sfn for sfn in scoped_fns
                if any(dep_graph.symbol_matches(sfn, tsym) for tsym in touched_syms)
            }
            if matched_fns:
                filtered[rel_file] = matched_fns
    return filtered


def range_end_rev(git_range):
    for sep in ('...', '..'):
        if sep in git_range:
            return git_range.split(sep, 1)[1] or 'HEAD'
    return None


def run_core_diff_at_range(dep_graph, core_repo, git_range):
    end = range_end_rev(git_range)
    if end is None:
        return dep_graph.run_core_diff(core_repo, git_range)
    p_names = subprocess.run(
        ['git', '-C', core_repo, 'diff', '--name-only', git_range],
        capture_output=True, text=True, check=False,
    )
    if p_names.returncode != 0:
        raise RuntimeError(p_names.stderr.strip() or f'git diff --name-only failed ({p_names.returncode})')
    changed_files = [ln.strip() for ln in p_names.stdout.splitlines() if ln.strip()]
    p_diff = subprocess.run(
        ['git', '-C', core_repo, 'diff', '-U0', git_range],
        capture_output=True, text=True, check=False,
    )
    if p_diff.returncode != 0:
        raise RuntimeError(p_diff.stderr.strip() or f'git diff -U0 failed ({p_diff.returncode})')
    with tempfile.TemporaryDirectory(prefix='mutate_post_') as td:
        post_src = os.path.join(td, 'src')
        for rel in changed_files:
            if not rel.startswith('src/'):
                continue
            p_show = subprocess.run(
                ['git', '-C', core_repo, 'show', f'{end}:{rel}'],
                capture_output=True, check=False,
            )
            if p_show.returncode != 0:
                continue
            dst = os.path.join(td, rel)
            os.makedirs(os.path.dirname(dst), exist_ok=True)
            with open(dst, 'wb') as f:
                f.write(p_show.stdout)
        queries = dep_graph.parse_core_diff(p_diff.stdout, changed_files, core_src=post_src)
    return changed_files, queries


def resolve_affected_mutations(
    root,
    core_repo,
    core_src,
    git_range,
    model_filter='',
    filter_file='',
    has_configs=False,
):
    dep_graph = _load_dep_graph()
    resolved_range = normalize_git_range(core_repo, git_range)
    graph = dep_graph.build_graph(root)
    changed_files, diff_queries = run_core_diff_at_range(dep_graph, core_repo, resolved_range)
    dep_result = dep_graph.query_affected(graph, diff_queries, core_src=core_src)
    touched = parse_touched_queries(dep_graph, diff_queries)

    wanted_real = None
    if model_filter and model_filter != 'all':
        _, _, wanted_dir = select_mutation_backend(root, model_filter, has_configs)
        wanted_real = os.path.realpath(wanted_dir)

    norm_filter_file = dep_graph.normalize_src_path(filter_file) if filter_file else ''
    plan = []
    skipped_targets = []

    for tid in dep_result['affected']:
        if tid.startswith('lib/'):
            continue
        try:
            backend, target_model, model_dir = select_mutation_backend(
                root, tid, has_configs=has_configs,
            )
        except ValueError:
            skipped_targets.append({'target': tid, 'reason': 'no_backend'})
            continue
        if wanted_real is not None and os.path.realpath(model_dir) != wanted_real:
            continue
        scope_path = os.path.join(model_dir, 'scope')
        if not os.path.isfile(scope_path):
            skipped_targets.append({'target': tid, 'reason': 'missing_scope'})
            continue
        raw_scope = parse_scope(scope_path)
        filtered_scope = filter_scope_by_touched(dep_graph, raw_scope, touched)
        if norm_filter_file:
            filtered_scope = {
                k: v for k, v in filtered_scope.items()
                if dep_graph.normalize_src_path(k) == norm_filter_file
            }
        if not filtered_scope:
            skipped_targets.append({'target': tid, 'reason': 'no_touched_scope'})
            continue
        _, _, _, all_muts, branch_cov = extract_model_mutants(
            root,
            core_src,
            tid,
            filter_file='',
            has_configs=has_configs,
            scope_files=filtered_scope,
            resolved=(backend, target_model, model_dir),
        )
        if not all_muts:
            skipped_targets.append({'target': tid, 'reason': 'zero_mutants'})
            continue
        label = tid if tid.startswith('lean/') else tid.split('/', 1)[1]
        plan.append({
            'model': label,
            'target': tid,
            'backend': backend,
            'target_model': target_model,
            'model_dir': model_dir,
            'touched_scope': {
                f: sorted(fns) if fns is not None else ['*']
                for f, fns in sorted(filtered_scope.items())
            },
            'mutants': all_muts,
            'branch_cov': branch_cov,
        })

    return {
        'range': git_range,
        'resolved_range': resolved_range,
        'core_repo': core_repo,
        'changed_files': changed_files,
        'touched_queries': diff_queries,
        'dep_graph': {
            'direct': dep_result['direct'],
            'transitive': dep_result['transitive'],
            'affected': dep_result['affected'],
        },
        'plan': plan,
        'skipped_targets': skipped_targets,
    }


def _execute_model_mutants(
    model_label,
    backend,
    target_model,
    root,
    core_src,
    core_build,
    muts,
    args,
    cfg_list,
    progress_stream=None,
    jobs=None,
    label_prefix='',
    print_lock=None,
):
    stream = progress_stream if progress_stream is not None else sys.stdout
    eff_jobs = max(1, int(jobs if jobs is not None else args.jobs))
    safe_label = model_label.replace('/', '_')
    base_dir = os.path.join(root, 'out', 'mutate')
    os.makedirs(base_dir, exist_ok=True)
    work_dir = tempfile.mkdtemp(prefix=f'{safe_label}_', dir=base_dir)
    t_eval = 0.0
    lean_fuzz_ref = None
    try:
        if backend == 'lean_fuzz':
            lean_fuzz_ref = prepare_lean_fuzz_reference(
                target_model,
                root,
                core_src,
                core_build,
                work_dir,
                args.fuzz_warmup,
                eff_jobs,
                muts,
                modes=cfg_list,
                refresh_corpus=getattr(args, 'refresh_corpus', False),
                use_corpus_cache=not getattr(args, 'no_corpus_cache', False),
            )
            runner = lean_fuzz_slot_runner(
                lambda i, m: run_lean_fuzz_mutant(target_model, i, m, root, core_src, core_build, work_dir, lean_fuzz_ref),
                lean_fuzz_ref, len(muts),
            )
        else:
            ref = prepare_fuzz_tlac_reference(
                target_model,
                root,
                core_src,
                core_build,
                work_dir,
                cfg_list,
                jobs=eff_jobs,
                progress_stream=stream,
                print_lock=print_lock,
            )
            runner = lambda i, m: run_fuzz_tlac_mutant(target_model, i, m, root, core_src, core_build, work_dir, ref)

        t_eval_start = time.monotonic()
        results = []
        with concurrent.futures.ThreadPoolExecutor(max_workers=eff_jobs) as ex:
            futs = [ex.submit(runner, i, m) for i, m in enumerate(muts)]
            for fut in concurrent.futures.as_completed(futs):
                res = fut.result()
                results.append(res)
                idx, m, status, info = res
                line = f'{label_prefix}[{len(results)}/{len(muts)}] {status:9s} {m["file"]}:{m["line"]} ({m["fn"]}, {m["cat"]}) {info}'
                if print_lock is not None:
                    with print_lock:
                        print(line, file=stream, flush=True)
                else:
                    print(line, file=stream, flush=True)
        t_eval = time.monotonic() - t_eval_start
        results.sort(key=lambda r: r[0])
    finally:
        shutil.rmtree(work_dir, ignore_errors=True)
    return results, t_eval, lean_fuzz_ref


def _format_touched_scope(touched_scope):
    parts = []
    for f, fns in sorted(touched_scope.items()):
        parts.append(f'{f}({", ".join(fns)})')
    return ', '.join(parts)


def _run_affected(root, core_repo, core_src, core_build, args, t_total_start):
    cfg_list = [c for c in args.configs.split(',') if c] if args.configs else []
    model_filter = args.models[0] if args.models else ''
    try:
        resolved = resolve_affected_mutations(
            root,
            core_repo,
            core_src,
            args.affected,
            model_filter=model_filter,
            filter_file=args.filter_file,
            has_configs=bool(cfg_list),
        )
    except (RuntimeError, ValueError, FileNotFoundError) as exc:
        sys.exit(str(exc))

    plan = resolved['plan']

    if args.extract_only:
        rows = []
        grand_muts = 0
        grand_sel = 0
        grand_br_cov = 0
        grand_br_tot = 0
        grand_cats = {}
        for item in plan:
            all_muts = item['mutants']
            muts = sample_mutants(all_muts, args.limit)
            branch_cov = item['branch_cov']
            by_cat = _count_by_cat(all_muts)
            sel_by_cat = _count_by_cat(muts)
            for k, v in by_cat.items():
                grand_cats[k] = grand_cats.get(k, 0) + v
            grand_muts += len(all_muts)
            grand_sel += len(muts)
            grand_br_cov += branch_cov['covered_branches']
            grand_br_tot += branch_cov['total_branches']
            by_file = {}
            for m in all_muts:
                by_file[m['file']] = by_file.get(m['file'], 0) + 1
            rows.append({
                'model': item['model'],
                'target': item['target'],
                'backend': item['backend'],
                'touched_scope': item['touched_scope'],
                'candidates': len(all_muts),
                'selected': len(muts),
                'by_operator': by_cat,
                'selected_by_operator': sel_by_cat,
                'by_file': {k: by_file[k] for k in sorted(by_file.keys())},
                'scoped_branch_coverage': branch_cov,
                'mutants': [
                    {
                        'file': m['file'],
                        'line': m['line'],
                        'fn': m['fn'],
                        'cat': m['cat'],
                        'orig': m['orig'],
                        'mut': m['mut'],
                    }
                    for m in all_muts
                ],
            })
        grand_pct = round((100.0 * grand_br_cov / grand_br_tot) if grand_br_tot else 100.0, 1)
        payload = {
            'range': resolved['range'],
            'resolved_range': resolved['resolved_range'],
            'core_repo': resolved['core_repo'],
            'changed_files': resolved['changed_files'],
            'touched_queries': resolved['touched_queries'],
            'dep_graph': resolved['dep_graph'],
            'models': rows,
            'skipped_targets': resolved['skipped_targets'],
            'totals': {
                'model_count': len(rows),
                'candidates': grand_muts,
                'selected': grand_sel,
                'by_operator': {k: grand_cats[k] for k in sorted(grand_cats.keys())},
                'scoped_branch_coverage': {
                    'covered_branches': grand_br_cov,
                    'total_branches': grand_br_tot,
                    'coverage_pct': grand_pct,
                },
            },
        }
        if args.json_out:
            _write_json_output(args.json_out, payload)
        if args.json_out != '-':
            if not rows:
                print(f'affected={resolved["range"]} (0 affected models / 0 mutants)')
                return
            print(
                f'affected={resolved["range"]} models={len(rows)} candidates={grand_muts} selected={grand_sel} '
                f'branch_cov={grand_br_cov}/{grand_br_tot} ({grand_pct:.1f}%)'
            )
            for r in rows:
                bc = r['scoped_branch_coverage']
                print(
                    f'model={r["model"]} target={r["target"]} backend={r["backend"]} '
                    f'candidates={r["candidates"]} selected={r["selected"]} '
                    f'branch_cov={bc["covered_branches"]}/{bc["total_branches"]} ({bc["coverage_pct"]:.1f}%)'
                )
                print(f'  touched: {_format_touched_scope(r["touched_scope"])}')
                print('  operators: ' + ', '.join(f'{k}={v}' for k, v in r['by_operator'].items()))
                for m in r['mutants']:
                    print(f'    {m["file"]}:{m["line"]} ({m["fn"]}, {m["cat"]}) `{m["orig"]}` -> `{m["mut"]}`')
        return

    if not plan:
        t_total = time.monotonic() - t_total_start
        payload = {
            'range': resolved['range'],
            'resolved_range': resolved['resolved_range'],
            'core_repo': resolved['core_repo'],
            'changed_files': resolved['changed_files'],
            'touched_queries': resolved['touched_queries'],
            'dep_graph': resolved['dep_graph'],
            'models': [],
            'skipped_targets': resolved['skipped_targets'],
            'totals': {
                'model_count': 0,
                'candidates': 0,
                'selected': 0,
                'killed': 0,
                'survived': 0,
                'build_fail': 0,
                'not_linked': 0,
                'timeout': 0,
                'valid': 0,
                'mutation_score': 0.0,
                'wall_secs': round(t_total, 2),
                'by_operator': {},
            },
        }
        if args.out:
            os.makedirs(os.path.dirname(os.path.realpath(args.out)), exist_ok=True)
            with open(args.out, 'w', encoding='utf-8') as f_out:
                f_out.write(f'# Affected Mutation Report: {resolved["range"]}\n\n- 0 affected models / 0 mutants\n')
        if args.json_out:
            _write_json_output(args.json_out, payload, merge=getattr(args, '_merge_json', False))
        if args.json_out != '-':
            print(f'affected={resolved["range"]} (0 affected models / 0 mutants)')
        return

    progress_stream = sys.stderr if args.json_out == '-' else sys.stdout
    model_reports = []
    all_results = []
    grand_candidates = 0
    grand_selected = 0

    for item in plan:
        all_muts = item['mutants']
        muts = sample_mutants(all_muts, args.limit)
        branch_cov = item['branch_cov']
        grand_candidates += len(all_muts)
        grand_selected += len(muts)
        print(
            f'model={item["model"]} target={item["target"]} backend={item["backend"]} '
            f'candidates={len(all_muts)} selected={len(muts)} '
            f'touched={_format_touched_scope(item["touched_scope"])} '
            f'mode={args.mode} jobs={args.jobs}',
            file=progress_stream,
            flush=True,
        )
        t_m0 = time.monotonic()
        results, t_eval, _ = _execute_model_mutants(
            item['model'],
            item['backend'],
            item['target_model'],
            root,
            core_src,
            core_build,
            muts,
            args,
            cfg_list,
            progress_stream=progress_stream,
        )
        t_m = time.monotonic() - t_m0
        all_results.extend(results)
        killed = [r for r in results if r[2] == 'KILLED']
        survived = [r for r in results if r[2] == 'SURVIVED']
        build_err = [r for r in results if r[2] == 'BUILD_ERR']
        not_linked = [r for r in results if r[2] == 'NOT_LINKED']
        timeouts = [
            r for r in results
            if r[2] == 'TIMEOUT' or (r[2] == 'KILLED' and isinstance(r[3], str) and r[3].endswith(':timeout'))
        ]
        valid = len(killed) + len(survived)
        score = (100.0 * len(killed) / valid) if valid else 0.0
        by_op = compute_operator_telemetry(results)
        by_file = {}
        for _, m, st, _ in results:
            d = by_file.setdefault(m['file'], {'KILLED': 0, 'SURVIVED': 0, 'BUILD_ERR': 0, 'NOT_LINKED': 0})
            d[st] += 1
        model_reports.append({
            'model': item['model'],
            'target': item['target'],
            'backend': item['backend'],
            'mode': args.mode,
            'touched_scope': item['touched_scope'],
            'candidates': len(all_muts),
            'selected': len(muts),
            'killed': len(killed),
            'survived': len(survived),
            'build_fail': len(build_err),
            'not_linked': len(not_linked),
            'timeout': len(timeouts),
            'valid': valid,
            'mutation_score': round(score, 1),
            'wall_secs': round(t_m, 2),
            'eval_secs': round(t_eval, 2),
            'scoped_branch_coverage': branch_cov,
            'extracted_by_operator': _count_by_cat(all_muts),
            'by_operator': by_op,
            'by_file': by_file,
            'survivors': [
                {
                    'file': m['file'],
                    'line': m['line'],
                    'fn': m['fn'],
                    'cat': m['cat'],
                    'orig': m['orig'],
                    'mut': m['mut'],
                }
                for _, m, _, _ in survived
            ],
        })

    grand_killed = sum(r['killed'] for r in model_reports)
    grand_survived = sum(r['survived'] for r in model_reports)
    grand_build_err = sum(r['build_fail'] for r in model_reports)
    grand_not_linked = sum(r.get('not_linked', 0) for r in model_reports)
    grand_timeouts = sum(r['timeout'] for r in model_reports)
    grand_valid = grand_killed + grand_survived
    grand_score = (100.0 * grand_killed / grand_valid) if grand_valid else 0.0
    grand_by_op = compute_operator_telemetry(all_results)
    t_total = time.monotonic() - t_total_start

    summary_lines = [
        f'# Affected Mutation Report: {resolved["range"]}',
        '',
        f'- Affected models mutated: {len(model_reports)}',
        f'- Candidates in touched scoped functions: {grand_candidates}',
        f'- Evaluated: {grand_selected} (mode={args.mode})',
        f'- KILLED: {grand_killed} (timeouts: {grand_timeouts})',
        f'- SURVIVED: {grand_survived}',
        f'- BUILD_ERR (excluded): {grand_build_err}',
        f'- NOT_LINKED (excluded): {grand_not_linked}',
        f'- **Mutation score: {grand_killed}/{grand_valid} ({grand_score:.1f}%)**',
        f'- Wall time: {t_total:.1f}s',
        '',
        '## Per-model breakdown',
        '',
        '| Model | Backend | Candidates | Killed | Survived | BuildErr | NotLinked | Score |',
        '|---|---|---:|---:|---:|---:|---:|---:|',
    ]
    for r in model_reports:
        summary_lines.append(
            f'| `{r["model"]}` | {r["backend"]} | {r["candidates"]} | {r["killed"]} '
            f'| {r["survived"]} | {r["build_fail"]} | {r["not_linked"]} | {r["killed"]}/{r["valid"]} ({r["mutation_score"]:.1f}%) |'
        )
    report = '\n'.join(summary_lines) + '\n'

    if args.out:
        os.makedirs(os.path.dirname(os.path.realpath(args.out)), exist_ok=True)
        with open(args.out, 'w', encoding='utf-8') as f_out:
            f_out.write(report)
    if args.json_out:
        payload = {
            'range': resolved['range'],
            'resolved_range': resolved['resolved_range'],
            'core_repo': resolved['core_repo'],
            'changed_files': resolved['changed_files'],
            'touched_queries': resolved['touched_queries'],
            'dep_graph': resolved['dep_graph'],
            'models': model_reports,
            'skipped_targets': resolved['skipped_targets'],
            'totals': {
                'model_count': len(model_reports),
                'candidates': grand_candidates,
                'selected': grand_selected,
                'killed': grand_killed,
                'survived': grand_survived,
                'build_fail': grand_build_err,
                'not_linked': grand_not_linked,
                'timeout': grand_timeouts,
                'valid': grand_valid,
                'mutation_score': round(grand_score, 1),
                'wall_secs': round(t_total, 2),
                'by_operator': grand_by_op,
            },
        }
        _write_json_output(args.json_out, payload, merge=getattr(args, '_merge_json', False))
    if args.json_out != '-':
        print()
        print(report)


def _summarize_model_results(model_name, backend, mode, model_dir, root, all_muts, muts, branch_cov, results, t_wall, t_eval):
    killed = [r for r in results if r[2] == 'KILLED']
    survived = [r for r in results if r[2] == 'SURVIVED']
    build_err = [r for r in results if r[2] == 'BUILD_ERR']
    not_linked = [r for r in results if r[2] == 'NOT_LINKED']
    timeouts = [
        r for r in results
        if r[2] == 'TIMEOUT' or (r[2] == 'KILLED' and isinstance(r[3], str) and r[3].endswith(':timeout'))
    ]
    valid = len(killed) + len(survived)
    score = (100.0 * len(killed) / valid) if valid else 0.0
    by_op = compute_operator_telemetry(results)
    by_file = {}
    for _, m, st, _ in results:
        d = by_file.setdefault(m['file'], {'KILLED': 0, 'SURVIVED': 0, 'BUILD_ERR': 0, 'NOT_LINKED': 0})
        d[st] += 1
    rel_model_dir = os.path.relpath(model_dir, root).replace('\\', '/') if model_dir else ''
    record = {
        'model': model_name,
        'model_dir': rel_model_dir,
        'backend': backend,
        'mode': mode,
        'candidates': len(all_muts),
        'selected': len(muts),
        'killed': len(killed),
        'survived': len(survived),
        'build_fail': len(build_err),
        'not_linked': len(not_linked),
        'timeout': len(timeouts),
        'valid': valid,
        'mutation_score': round(score, 1),
        'wall_secs': round(t_wall, 2),
        'eval_secs': round(t_eval, 2),
        'scoped_branch_coverage': branch_cov,
        'extracted_by_operator': _count_by_cat(all_muts),
        'by_operator': by_op,
        'by_file': by_file,
        'survivors': [
            {
                'file': m['file'],
                'line': m['line'],
                'fn': m['fn'],
                'cat': m['cat'],
                'orig': m['orig'],
                'mut': m['mut'],
            }
            for _, m, _, _ in survived
        ],
    }
    return record, killed, survived, build_err, timeouts, valid, score, by_op, by_file


def _run_multi_models(root, core_src, core_build, args, t_total_start):
    models = list(args.models)
    jobs = max(1, int(args.jobs))
    model_workers = min(len(models), max(1, min(4, jobs)))
    per_model_jobs = max(1, jobs // model_workers)
    progress_stream = sys.stderr if args.json_out == '-' else sys.stdout
    print_lock = threading.Lock()

    def run_one_model(item):
        idx, model_name = item
        t_m0 = time.monotonic()
        backend, target_model, model_dir, all_muts, branch_cov = extract_model_mutants(
            root,
            core_src,
            model_name,
            filter_file=args.filter_file,
            has_configs=False,
        )
        muts = sample_mutants(all_muts, args.limit)
        if not muts:
            raise RuntimeError(f'no candidate mutants found for {model_name}')
        with print_lock:
            print(
                f'[{model_name}] backend={backend} candidates={len(all_muts)} selected={len(muts)} '
                f'branch_cov={branch_cov["covered_branches"]}/{branch_cov["total_branches"]} ({branch_cov["coverage_pct"]:.1f}%) '
                f'mode={args.mode} jobs={per_model_jobs}',
                file=progress_stream,
                flush=True,
            )
        results, t_eval, _ = _execute_model_mutants(
            model_name,
            backend,
            target_model,
            root,
            core_src,
            core_build,
            muts,
            args,
            [],
            progress_stream=progress_stream,
            jobs=per_model_jobs,
            label_prefix=f'[{model_name}] ',
            print_lock=print_lock,
        )
        t_m = time.monotonic() - t_m0
        rec, *_ = _summarize_model_results(
            model_name, backend, args.mode, model_dir, root, all_muts, muts, branch_cov, results, t_m, t_eval,
        )
        return idx, rec, results

    ordered_ok = []
    ordered_err = []
    if model_workers == 1:
        for item in enumerate(models):
            idx, m = item
            try:
                ordered_ok.append(run_one_model(item))
            except Exception as exc:
                if not args.continue_on_error:
                    raise
                ordered_err.append((idx, {'model': m, 'error': str(exc)}))
    else:
        with concurrent.futures.ThreadPoolExecutor(max_workers=model_workers) as mex:
            futs = {mex.submit(run_one_model, item): item for item in enumerate(models)}
            for fut in concurrent.futures.as_completed(futs):
                idx, m = futs[fut]
                try:
                    ordered_ok.append(fut.result())
                except Exception as exc:
                    if not args.continue_on_error:
                        raise
                    ordered_err.append((idx, {'model': m, 'error': str(exc)}))

    ordered_ok.sort(key=lambda x: x[0])
    ordered_err.sort(key=lambda x: x[0])
    model_reports = [rec for _, rec, _ in ordered_ok]
    all_results = []
    for _, _, res in ordered_ok:
        all_results.extend(res)
    errors = [err for _, err in ordered_err]

    grand_candidates = sum(r['candidates'] for r in model_reports)
    grand_selected = sum(r['selected'] for r in model_reports)
    grand_killed = sum(r['killed'] for r in model_reports)
    grand_survived = sum(r['survived'] for r in model_reports)
    grand_build_err = sum(r['build_fail'] for r in model_reports)
    grand_not_linked = sum(r.get('not_linked', 0) for r in model_reports)
    grand_timeouts = sum(r['timeout'] for r in model_reports)
    grand_valid = grand_killed + grand_survived
    grand_score = (100.0 * grand_killed / grand_valid) if grand_valid else 0.0
    grand_by_op = compute_operator_telemetry(all_results)
    t_total = time.monotonic() - t_total_start

    summary_lines = [
        f'# Mutation Report: {", ".join(models)}',
        '',
        f'- Models evaluated: {len(model_reports)} (errors: {len(errors)})',
        f'- Candidates extracted in scoped functions: {grand_candidates}',
        f'- Evaluated: {grand_selected} (mode={args.mode}, model_workers={model_workers}, per_model_jobs={per_model_jobs})',
        f'- KILLED: {grand_killed} (timeouts: {grand_timeouts})',
        f'- SURVIVED: {grand_survived}',
        f'- BUILD_ERR (excluded): {grand_build_err}',
        f'- NOT_LINKED (excluded): {grand_not_linked}',
        f'- **Mutation score: {grand_killed}/{grand_valid} ({grand_score:.1f}%)**',
        f'- Wall time: {t_total:.1f}s',
        '',
        '## Per-model breakdown',
        '',
        '| Model | Backend | Candidates | Selected | Killed | Survived | BuildErr | NotLinked | Score | Wall |',
        '|---|---|---:|---:|---:|---:|---:|---:|---:|---:|',
    ]
    for r in model_reports:
        summary_lines.append(
            f'| `{r["model"]}` | {r["backend"]} | {r["candidates"]} | {r["selected"]} | {r["killed"]} '
            f'| {r["survived"]} | {r["build_fail"]} | {r["not_linked"]} | {r["killed"]}/{r["valid"]} ({r["mutation_score"]:.1f}%) '
            f'| {r["wall_secs"]:.1f}s |'
        )
    if errors:
        summary_lines.extend(['', '## Errors', ''])
        for err in errors:
            summary_lines.append(f'- `{err["model"]}`: {err["error"]}')
    report = '\n'.join(summary_lines) + '\n'

    if args.out:
        os.makedirs(os.path.dirname(os.path.realpath(args.out)), exist_ok=True)
        with open(args.out, 'w', encoding='utf-8') as f_out:
            f_out.write(report)
    if args.json_out:
        payload = {
            'models': model_reports,
            'errors': errors,
            'totals': {
                'model_count': len(model_reports),
                'error_count': len(errors),
                'candidates': grand_candidates,
                'selected': grand_selected,
                'killed': grand_killed,
                'survived': grand_survived,
                'build_fail': grand_build_err,
                'not_linked': grand_not_linked,
                'timeout': grand_timeouts,
                'valid': grand_valid,
                'mutation_score': round(grand_score, 1),
                'wall_secs': round(t_total, 2),
                'by_operator': grand_by_op,
            },
        }
        _write_json_output(args.json_out, payload, merge=getattr(args, '_merge_json', False))
    if args.json_out != '-':
        print()
        print(report)


def build_arg_parser():
    ap = argparse.ArgumentParser()
    ap.add_argument('models', nargs='*')
    ap.add_argument('--list', action='store_true')
    ap.add_argument('--extract-only', dest='extract_only', action='store_true')
    ap.add_argument('--affected', default='')
    ap.add_argument('--core-repo', default='')
    ap.add_argument('--limit', type=int, default=80)
    ap.add_argument('--file', dest='filter_file', default='')
    ap.add_argument('--configs', default='')
    ap.add_argument('--jobs', type=int, default=os.cpu_count() or 6)
    ap.add_argument('--mode', choices=['fast', 'full'], default='fast')
    ap.add_argument('--fuzz-warmup', type=int, default=None)
    ap.add_argument('--refresh-corpus', action='store_true')
    ap.add_argument('--no-corpus-cache', action='store_true')
    ap.add_argument('--continue-on-error', action='store_true')
    ap.add_argument('--out', default='')
    ap.add_argument('--json', dest='json_out', default='')
    return ap


def main(argv=None):
    t_total_start = time.monotonic()
    ap = build_arg_parser()
    args = ap.parse_args(argv)

    root = os.path.dirname(os.path.dirname(os.path.realpath(__file__)))
    if args.list:
        for name, kind, rel in discover_models(root):
            print(f'{name}\t{kind}\t{rel}')
        return

    core, core_src, core_build = resolve_core_paths(root, args.core_repo)
    args._merge_json = False
    if not args.json_out and not args.extract_only:
        args.json_out = os.path.join(root, 'out', 'mutate.json')
        args._merge_json = True

    if args.affected:
        if len(args.models) > 1:
            ap.error('--affected accepts at most one model filter')
        _run_affected(root, core, core_src, core_build, args, t_total_start)
        return

    if args.extract_only:
        _run_extract_only(root, core_src, args)
        return

    if not args.models:
        ap.error('the following arguments are required: model')

    cfg_list = [c for c in args.configs.split(',') if c] if args.configs else []

    if len(args.models) > 1:
        if cfg_list:
            ap.error('--configs can only be used with a single model')
        _run_multi_models(root, core_src, core_build, args, t_total_start)
        return

    model_name = args.models[0]

    try:
        backend, target_model, model_dir, all_muts, branch_cov = extract_model_mutants(
            root,
            core_src,
            model_name,
            filter_file=args.filter_file,
            has_configs=bool(cfg_list),
        )
    except (ValueError, FileNotFoundError) as exc:
        sys.exit(str(exc))

    muts = sample_mutants(all_muts, args.limit)
    if not muts:
        sys.exit('no candidate mutants found')

    progress_stream = sys.stderr if args.json_out == '-' else sys.stdout
    print(
        f'model={model_name} backend={backend} candidates={len(all_muts)} selected={len(muts)} '
        f'branch_cov={branch_cov["covered_branches"]}/{branch_cov["total_branches"]} ({branch_cov["coverage_pct"]:.1f}%) '
        f'mode={args.mode} jobs={args.jobs}',
        file=progress_stream,
        flush=True,
    )

    try:
        results, t_eval, lean_fuzz_ref = _execute_model_mutants(
            model_name, backend, target_model, root, core_src, core_build, muts, args, cfg_list,
            progress_stream=progress_stream,
        )
    except ValueError as exc:
        sys.exit(str(exc))

    t_total = time.monotonic() - t_total_start
    _, killed, survived, build_err, timeouts, valid, score, by_op, by_file = _summarize_model_results(
        model_name, backend, args.mode, model_dir, root, all_muts, muts, branch_cov, results, t_total, t_eval,
    )
    not_linked = [r for r in results if r[2] == 'NOT_LINKED']

    summary_lines = [
        f'# Mutation Report: {model_name}',
        '',
        f'- Candidates extracted in scoped functions: {len(all_muts)}',
        f'- Scoped branch extraction coverage: {branch_cov["covered_branches"]}/{branch_cov["total_branches"]} ({branch_cov["coverage_pct"]:.1f}%)',
        f'- Evaluated: {len(muts)} (mode={args.mode}, backend={backend})',
    ]
    if lean_fuzz_ref is not None:
        prep_s = lean_fuzz_ref['build_secs'] + lean_fuzz_ref['replay_secs']
        summary_lines.extend([
            f'- Corpus: {lean_fuzz_ref["corpus_files"]} files ({lean_fuzz_ref["corpus_bytes"] / 1024:.1f} KB)',
            f'- KILLED: {len(killed)} (timeouts: {len(timeouts)})',
            f'- SURVIVED: {len(survived)}',
            f'- BUILD_ERR (excluded): {len(build_err)}',
            f'- NOT_LINKED (excluded): {len(not_linked)}',
            f'- Wall time: total={t_total:.1f}s (prep={prep_s:.1f}s, warmup={lean_fuzz_ref["warmup_secs"]:.1f}s, eval={t_eval:.1f}s)',
        ])
    else:
        summary_lines.extend([
            f'- KILLED: {len(killed)} (timeouts: {len(timeouts)})',
            f'- SURVIVED: {len(survived)}',
            f'- BUILD_ERR (excluded): {len(build_err)}',
            f'- NOT_LINKED (excluded): {len(not_linked)}',
        ])
    summary_lines.extend([
        f'- **Mutation score: {len(killed)}/{valid} ({score:.1f}%)**',
        '',
        '## Per-operator breakdown',
        '',
        '| Operator | Total | Killed | Survived | BuildErr | NotLinked | Timeout | KillRate | Equiv/SurvRate |',
        '|---|---:|---:|---:|---:|---:|---:|---:|---:|',
    ])
    for cat, d in sorted(by_op.items()):
        summary_lines.append(
            f'| `{cat}` | {d["total"]} | {d["killed"]} | {d["survived"]} | {d["build_fail"]} | {d["not_linked"]} '
            f'| {d["timeout"]} | {d["kill_rate"]:.1f}% | {d["equiv_or_survivor_rate"]:.1f}% |'
        )
    summary_lines.extend([
        '',
        '## Per-file breakdown',
        '',
        '| File | Killed | Survived | BuildErr | NotLinked | Score |',
        '|---|---|---|---|---|---|',
    ])
    for f, d in sorted(by_file.items()):
        fv = d['KILLED'] + d['SURVIVED']
        fs = (100.0 * d['KILLED'] / fv) if fv else 0.0
        summary_lines.append(f'| `{f}` | {d["KILLED"]} | {d["SURVIVED"]} | {d["BUILD_ERR"]} | {d["NOT_LINKED"]} | {d["KILLED"]}/{fv} ({fs:.1f}%) |')

    summary_lines.extend([
        '',
        '## Surviving mutants',
        '',
        '| Location | Function | Category | Original -> Mutated |',
        '|---|---|---|---|',
    ])
    for _, m, _, _ in survived:
        orig_s = m['orig'].replace('|', '\\|')
        mut_s = m['mut'].replace('|', '\\|')
        summary_lines.append(f'| `{m["file"]}:{m["line"]}` | `{m["fn"]}` | `{m["cat"]}` | `{orig_s}` -> `{mut_s}` |')

    report = '\n'.join(summary_lines) + '\n'
    if args.json_out != '-':
        print()
        print(report)
    if args.out:
        os.makedirs(os.path.dirname(os.path.realpath(args.out)), exist_ok=True)
        with open(args.out, 'w', encoding='utf-8') as f_out:
            f_out.write(report)
    if args.json_out:
        json_payload = {
            'model': model_name,
            'model_dir': os.path.relpath(model_dir, root).replace('\\', '/') if model_dir else '',
            'backend': backend,
            'mode': args.mode,
            'candidates': len(all_muts),
            'selected': len(muts),
            'killed': len(killed),
            'survived': len(survived),
            'build_fail': len(build_err),
            'not_linked': len(not_linked),
            'timeout': len(timeouts),
            'valid': valid,
            'mutation_score': round(score, 1),
            'wall_secs': round(t_total, 2),
            'scoped_branch_coverage': branch_cov,
            'extracted_by_operator': _count_by_cat(all_muts),
            'by_operator': by_op,
            'by_file': by_file,
            'survivors': [
                {
                    'file': m['file'],
                    'line': m['line'],
                    'fn': m['fn'],
                    'cat': m['cat'],
                    'orig': m['orig'],
                    'mut': m['mut'],
                }
                for _, m, _, _ in survived
            ],
        }
        _write_json_output(args.json_out, json_payload, merge=getattr(args, '_merge_json', False))


if __name__ == '__main__':
    main()

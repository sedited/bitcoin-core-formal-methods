#!/usr/bin/env python3
import argparse
import ast
import collections
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile

TOOLS_DIR = os.path.dirname(os.path.abspath(__file__))
if TOOLS_DIR not in sys.path:
    sys.path.insert(0, TOOLS_DIR)
import dep_graph
import repo

ROOT = os.path.dirname(TOOLS_DIR)

STD_TLA_MODS = {
    'Naturals', 'Integers', 'Reals', 'Sequences', 'FiniteSets', 'Bags',
    'TLC', 'Randomization', 'Json', 'IOUtils', 'Toolbox', 'Apalache', 'TLCExt',
    'SequencesExt', 'FiniteSetsExt', 'Functions', 'Relation', 'Graphs',
}

TLA_KEYWORDS = {
    'ASSUME', 'ASSUMPTION', 'AXIOM', 'BOOLEAN', 'BY', 'CASE', 'CHOOSE', 'CONSTANT',
    'CONSTANTS', 'COROLLARY', 'DEF', 'DEFINE', 'DEFS', 'DOMAIN', 'ELSE', 'ENABLED',
    'EXCEPT', 'EXTENDS', 'FALSE', 'HAVE', 'HIDE', 'IF', 'IN', 'INSTANCE', 'LAMBDA',
    'LEMMA', 'LET', 'LOCAL', 'MODULE', 'NEW', 'OBVIOUS', 'OMITTED', 'ONLY', 'OTHER',
    'PICK', 'PROOF', 'PROPOSITION', 'PROVE', 'QED', 'RECURSIVE', 'SF_', 'STATE',
    'STRING', 'SUBSET', 'SUFFICES', 'TAKE', 'TEMPORAL', 'THEN', 'THEOREM', 'TRUE',
    'UNCHANGED', 'UNION', 'USE', 'VARIABLE', 'VARIABLES', 'WF_', 'WITH', 'WITNESS',
    'Nat', 'Int', 'Real', 'Seq', 'Len', 'Head', 'Tail', 'Append', 'SubSeq',
    'SelectSeq', 'Cardinality', 'IsFiniteSet', 'Print', 'PrintT', 'Assert',
    'ToString', 'Permutations', 'SortSeq', 'RandomElement', 'Any', 'JavaTime',
    'TLCGet', 'TLCSet', 'TLCEval', 'BagToSet', 'SetToBag', 'BagIn', 'EmptyBag',
    'CopiesIn', 'BagAdd', 'SubBag', 'BagUnion', 'SqSubseteq', 'BagOfAll',
    'BagCardinality', 'FoldLeft', 'FoldRight',
}

LOCAL_ALLOWED_OPS = {'Init', 'Next', 'Spec', 'TypeOK', 'Step', 'Vars', 'vars'}

CFG_KEYS = {
    'SPECIFICATION', 'INIT', 'NEXT', 'INVARIANT', 'INVARIANTS', 'PROPERTY',
    'PROPERTIES', 'CONSTANT', 'CONSTANTS', 'CONSTRAINT', 'CONSTRAINTS',
    'ACTION_CONSTRAINT', 'ACTION_CONSTRAINTS', 'SYMMETRY', 'VIEW',
    'CHECK_DEADLOCK', 'ALIAS', 'POSTCONDITION', 'TERMINAL',
}

TLA_TOK_RE = re.compile(
    r'"(?:[^"\\]|\\.)*"'
    r'|\\(?:in|notin|subseteq|subset|supseteq|supset|cup|cap|union|intersect|setminus|div|mod|o|circ|X|times|cdot|land|lor|lnot|neg|E|A|EE|AA|b|s|t)'
    r'|==|\|->|<->|<=>|=>|->|<-|<<|>>|/=|<=|>=|/\\|\\/|::|:=|\.\.|\[|\]|\{|\}|\(|\)|,|;|:|@|\'|!|\.|~|#|\+|\-|\*|/|%|=|<|>'
    r'|[A-Za-z_][A-Za-z0-9_]*'
    r'|\d+'
)


TLA_MOD_HDR_RE = re.compile(r'^\s*-{4,}\s*MODULE\s+([A-Za-z_][A-Za-z0-9_]*)\s*-{4,}')
TLA_MOD_END_RE = re.compile(r'^\s*={4,}\s*$')
TLA_MOD_SEP_RE = re.compile(r'^\s*-{4,}\s*$')
IDENT_FULL_RE = re.compile(r'^[A-Za-z_][A-Za-z0-9_]*$')
IDENT_WORD_RE = re.compile(r'\b([A-Za-z_][A-Za-z0-9_]*)\b')
QUOTED_IDENT_RE = re.compile(r"""['"]([A-Za-z_][A-Za-z0-9_]*)['"]""")
CFG_SEC_MAP = {
    k: ('PROPERTY' if k == 'PROPERTIES' else (k[:-1] if k.endswith('S') and k != 'ALIAS' else k))
    for k in CFG_KEYS - {'CONSTANT', 'CONSTANTS', 'CHECK_DEADLOCK', 'TERMINAL'}
}


def strip_tla_comments(text):
    return repo.strip_tla_comments(text)


def extract_module_body(clean_text):
    lines = clean_text.splitlines()
    start_idx = 0
    end_idx = len(lines)
    mod_name = None
    for idx, ln in enumerate(lines):
        m = TLA_MOD_HDR_RE.match(ln)
        if m:
            mod_name = m.group(1)
            start_idx = idx + 1
            break
    for idx in range(start_idx, len(lines)):
        if TLA_MOD_END_RE.match(lines[idx]):
            end_idx = idx
            break
    kept = []
    for idx in range(start_idx, end_idx):
        ln = lines[idx]
        if TLA_MOD_SEP_RE.match(ln):
            kept.append((idx + 1, ''))
        else:
            kept.append((idx + 1, ln))
    return mod_name, kept


def tokenize_lines(numbered_lines):
    toks = []
    append = toks.append
    finditer = TLA_TOK_RE.finditer
    for lineno, ln in numbered_lines:
        if ln:
            for m in finditer(ln):
                append((m.group(0), lineno, m.start()))
    return toks


def is_ident(tok):
    return bool(tok) and (tok[0].isalpha() or tok[0] == '_') and tok not in TLA_KEYWORDS


def match_balanced(toks, idx, open_t, close_t):
    depth = 0
    n = len(toks)
    i = idx
    while i < n:
        t = toks[i][0]
        if t == open_t:
            depth += 1
        elif t == close_t:
            depth -= 1
            if depth == 0:
                return i
        i += 1
    return -1


def parse_tla_module(path):
    with open(path, encoding='utf-8', errors='replace') as f:
        raw = f.read()
    clean = strip_tla_comments(raw)
    mod_name, numbered = extract_module_body(clean)
    if not mod_name:
        mod_name = os.path.splitext(os.path.basename(path))[0]
    toks = tokenize_lines(numbered)
    n = len(toks)

    extends = []
    variables = {}
    constants = {}
    defs = {}
    instances = []
    named_instances = {}
    assumes = []

    top_starts = []
    let_depth = 0
    brace_depth = 0
    i = 0
    while i < n:
        t = toks[i][0]
        if t == 'LET':
            let_depth += 1
            i += 1
            continue
        if t == 'IN' and let_depth > 0:
            let_depth -= 1
            i += 1
            continue
        if t in ('(', '[', '{', '<<'):
            brace_depth += 1
            i += 1
            continue
        if t in (')', ']', '}', '>>'):
            brace_depth = max(0, brace_depth - 1)
            i += 1
            continue
        if let_depth == 0 and brace_depth == 0:
            if t in ('EXTENDS', 'VARIABLES', 'VARIABLE', 'CONSTANTS', 'CONSTANT',
                     'RECURSIVE', 'ASSUME', 'ASSUMPTION', 'AXIOM', 'THEOREM',
                     'LEMMA', 'PROPOSITION', 'COROLLARY', 'INSTANCE'):
                top_starts.append((i, t))
                i += 1
                continue
            if t == 'LOCAL':
                if i + 1 < n and toks[i + 1][0] == 'INSTANCE':
                    top_starts.append((i, 'LOCAL_INSTANCE'))
                    i += 2
                    continue
                if i + 1 < n and is_ident(toks[i + 1][0]):
                    j = i + 2
                    while j < n and toks[j][0] in ('(', '['):
                        cl = ')' if toks[j][0] == '(' else ']'
                        k = match_balanced(toks, j, toks[j][0], cl)
                        if k < 0:
                            break
                        j = k + 1
                    if j < n and toks[j][0] == '==':
                        top_starts.append((i, 'LOCAL_DEF'))
                        i = j + 2 if (j + 1 < n and toks[j + 1][0] == 'INSTANCE') else j + 1
                        continue
            if is_ident(t):
                prev_t = toks[i - 1][0] if i > 0 else None
                at_line_start = (i == 0 or toks[i - 1][1] != toks[i][1])
                if at_line_start or prev_t not in ('.', '!'):
                    j = i + 1
                    while j < n and toks[j][0] in ('(', '['):
                        cl = ')' if toks[j][0] == '(' else ']'
                        k = match_balanced(toks, j, toks[j][0], cl)
                        if k < 0:
                            break
                        j = k + 1
                    if j < n and toks[j][0] == '==':
                        top_starts.append((i, 'DEF'))
                        i = j + 2 if (j + 1 < n and toks[j + 1][0] == 'INSTANCE') else j + 1
                        continue
        i += 1

    for idx_s, (start_i, kind) in enumerate(top_starts):
        end_i = top_starts[idx_s + 1][0] if idx_s + 1 < len(top_starts) else n
        seg = toks[start_i:end_i]
        if not seg:
            continue
        if kind == 'EXTENDS':
            for tok, _, _ in seg[1:]:
                if is_ident(tok):
                    extends.append(tok)
        elif kind in ('VARIABLES', 'VARIABLE'):
            for tok, ln, _ in seg[1:]:
                if is_ident(tok):
                    variables[tok] = ln
        elif kind in ('CONSTANTS', 'CONSTANT'):
            j = 1
            while j < len(seg):
                tok, ln, _ = seg[j]
                if is_ident(tok):
                    constants[tok] = ln
                    if j + 1 < len(seg) and seg[j + 1][0] == '(':
                        k = match_balanced(seg, j + 1, '(', ')')
                        if k > 0:
                            j = k + 1
                            continue
                j += 1
        elif kind == 'RECURSIVE':
            pass
        elif kind in ('ASSUME', 'ASSUMPTION', 'AXIOM', 'THEOREM', 'LEMMA', 'PROPOSITION', 'COROLLARY'):
            assumes.append(seg[1:])
        elif kind in ('INSTANCE', 'LOCAL_INSTANCE'):
            off = 2 if kind == 'LOCAL_INSTANCE' else 1
            if off < len(seg) and is_ident(seg[off][0]):
                target_mod = seg[off][0]
                with_toks = seg[off + 1:]
                instances.append((target_mod, with_toks, kind == 'LOCAL_INSTANCE'))
        elif kind in ('DEF', 'LOCAL_DEF'):
            is_local = (kind == 'LOCAL_DEF')
            off = 1 if is_local else 0
            name, ln, _ = seg[off]
            j = off + 1
            params = set()
            while j < len(seg) and seg[j][0] in ('(', '['):
                op_c = seg[j][0]
                cl_c = ')' if op_c == '(' else ']'
                k = match_balanced(seg, j, op_c, cl_c)
                if k < 0:
                    break
                if op_c == '(':
                    p = j + 1
                    while p < k:
                        pt = seg[p][0]
                        if is_ident(pt):
                            params.add(pt)
                            if p + 1 < k and seg[p + 1][0] == '(':
                                pk = match_balanced(seg, p + 1, '(', ')')
                                if pk > 0:
                                    p = pk + 1
                                    continue
                        p += 1
                else:
                    p = j + 1
                    while p < k:
                        if seg[p][0] == '\\in':
                            q = p - 1
                            while q >= j + 1 and seg[q][0] not in (',', '['):
                                if is_ident(seg[q][0]):
                                    params.add(seg[q][0])
                                q -= 1
                        p += 1
                j = k + 1
            if j < len(seg) and seg[j][0] == '==':
                body = seg[j + 1:]
                if body and body[0][0] == 'INSTANCE' and len(body) >= 2 and is_ident(body[1][0]):
                    named_instances[name] = (body[1][0], body[2:], ln, is_local, params)
                else:
                    hdr_toks = seg[off + 1:j]
                    defs[name] = {
                        'name': name,
                        'line': ln,
                        'local': is_local,
                        'params': params,
                        'header': hdr_toks,
                        'body': body,
                    }

    return {
        'name': mod_name,
        'path': path,
        'extends': extends,
        'variables': variables,
        'constants': constants,
        'defs': defs,
        'instances': instances,
        'named_instances': named_instances,
        'assumes': assumes,
    }


def extract_refs_from_tokens(toks, bound=None):
    refs = set()
    primed = set()
    subscripts = set()
    bound_set = set(bound) if bound else set()
    local_let_names = set()
    n = len(toks)
    i = 0
    while i < n:
        t = toks[i][0]
        if t == 'LET':
            j = i + 1
            ld = 1
            bd = 0
            while j < n and ld > 0:
                tj = toks[j][0]
                if tj == 'LET':
                    ld += 1
                elif tj == 'IN':
                    ld -= 1
                    if ld == 0:
                        break
                elif tj in ('(', '[', '{', '<<'):
                    bd += 1
                elif tj in (')', ']', '}', '>>'):
                    bd = max(0, bd - 1)
                elif ld == 1 and bd == 0 and is_ident(tj):
                    k = j + 1
                    while k < n and toks[k][0] in ('(', '['):
                        cl = ')' if toks[k][0] == '(' else ']'
                        km = match_balanced(toks, k, toks[k][0], cl)
                        if km < 0:
                            break
                        k = km + 1
                    if k < n and toks[k][0] == '==':
                        local_let_names.add(tj)
                j += 1
            i += 1
            continue
        if t == 'RECURSIVE':
            j = i + 1
            while j < n:
                tj = toks[j][0]
                if is_ident(tj):
                    if j + 1 < n and toks[j + 1][0] == '(':
                        km = match_balanced(toks, j + 1, '(', ')')
                        if km > 0:
                            j = km + 1
                            if j < n and toks[j][0] == ',':
                                j += 1
                                continue
                            break
                break
            i = j
            continue
        if t in ('\\E', '\\A', 'CHOOSE'):
            j = i + 1
            while j < n and toks[j][0] not in (':', '\\in'):
                if is_ident(toks[j][0]):
                    bound_set.add(toks[j][0])
                j += 1
            i += 1
            continue
        if t == '\\in':
            k = i - 1
            if k >= 0 and toks[k][0] == '>>':
                k -= 1
                while k >= 0 and toks[k][0] != '<<':
                    if is_ident(toks[k][0]):
                        bound_set.add(toks[k][0])
                    k -= 1
            elif k >= 0 and is_ident(toks[k][0]):
                p2 = toks[k - 1][0] if k >= 1 else None
                if p2 in ('[', '{', ',', 'LAMBDA'):
                    bound_set.add(toks[k][0])
            i += 1
            continue
        if t == '.':
            i += 2
            continue
        if t == '!':
            if i > 0 and is_ident(toks[i - 1][0]):
                if i + 1 < n and is_ident(toks[i + 1][0]):
                    refs.add(toks[i + 1][0])
            i += 1
            continue
        c0 = t[0]
        if (c0 == 'W' and t.startswith('WF_')) or (c0 == 'S' and t.startswith('SF_')):
            sub = t[3:]
            if is_ident(sub):
                subscripts.add(sub)
                refs.add(sub)
            i += 1
            continue
        if c0 == '_' and len(t) > 1 and i > 0 and toks[i - 1][0] in (']', '>>'):
            sub = t[1:]
            if is_ident(sub):
                subscripts.add(sub)
                refs.add(sub)
            i += 1
            continue
        if (c0.isalpha() or c0 == '_') and t not in TLA_KEYWORDS:
            nxt = toks[i + 1][0] if i + 1 < n else ''
            if nxt == '|->':
                prev = toks[i - 1][0] if i > 0 else ''
                if prev in ('[', ','):
                    i += 1
                    continue
            if nxt == '<-':
                i += 1
                continue
            if nxt == "'":
                primed.add(t)
                i += 2
                continue
            if t not in bound_set and t not in local_let_names:
                refs.add(t)
        i += 1
    return refs, primed, subscripts


def parse_cfg_file(path, return_clean=False):
    with open(path, encoding='utf-8', errors='replace') as f:
        clean = strip_tla_comments(f.read())
    words = clean.split()
    assigned_consts = set()
    override_ops = set()
    entry_ops = {
        k: set()
        for k in (
            'INIT', 'NEXT', 'SPECIFICATION', 'INVARIANT', 'PROPERTY',
            'CONSTRAINT', 'ACTION_CONSTRAINT', 'VIEW', 'SYMMETRY',
            'ALIAS', 'POSTCONDITION', 'CONST_VAL_REFS',
        )
    }
    sec = None
    i = 0
    n_w = len(words)
    while i < n_w:
        w = words[i]
        if w in CFG_KEYS:
            sec = w
            i += 1
            continue
        if sec in ('CONSTANT', 'CONSTANTS'):
            if IDENT_FULL_RE.match(w) and i + 1 < n_w and words[i + 1] in ('=', '<-'):
                assigned_consts.add(w)
                op_kind = words[i + 1]
                i += 2
                val_toks = []
                while i < n_w:
                    wi = words[i]
                    if wi in CFG_KEYS or (IDENT_FULL_RE.match(wi) and i + 1 < n_w and words[i + 1] in ('=', '<-')):
                        break
                    val_toks.append(wi)
                    i += 1
                target_set = override_ops if op_kind == '<-' else entry_ops['CONST_VAL_REFS']
                for idm in IDENT_WORD_RE.findall(' '.join(val_toks)):
                    if idm not in TLA_KEYWORDS:
                        target_set.add(idm)
                continue
        else:
            mapped = CFG_SEC_MAP.get(sec)
            if mapped is not None and is_ident(w):
                entry_ops[mapped].add(w)
        i += 1
    if return_clean:
        return assigned_consts, override_ops, entry_ops, clean
    return assigned_consts, override_ops, entry_ops


def declared_modules(out):
    return {c: m for m, _, c in (t.partition(':') for t in out.split()) if c}


def pick_module_for_cfg(mods, cfg_path, assigned_consts, used_ops, closures=None, declared=None):
    name = os.path.basename(cfg_path)[:-4]
    for m in ((declared or {}).get(name), name, 'MC_' + name):
        if m in mods and not mods[m].get('is_lib'):
            return [m]
    if closures is None:
        closures = {}

    def closure(mname):
        hit = closures.get(mname)
        if hit is not None:
            return hit
        seen = set()
        stack = [mname]
        c = set()
        d = set()
        while stack:
            cur = stack.pop()
            if cur in seen or cur not in mods:
                continue
            seen.add(cur)
            mod = mods[cur]
            c.update(mod['constants'].keys())
            d.update(mod['defs'].keys())
            d.update(mod['named_instances'].keys())
            stack.extend(mod['extends'])
            for im, _, _ in mod['instances']:
                stack.append(im)
        res = (c, d, seen)
        closures[mname] = res
        return res

    scored = []
    for m in mods:
        if mods[m].get('is_lib'):
            continue
        c, d, _ = closure(m)
        if assigned_consts <= c and used_ops <= (d | c):
            scored.append((len(c - assigned_consts), m))
    if not scored:
        return []
    best = min(k for k, _ in scored)
    out = [m for k, m in scored if k == best]
    if len(out) > 1:
        out = [m for m in out if not any(o != m and o in closure(m)[2] for o in out)]
    return out


def resolve_target_dir(root_dir, target):
    d = repo.model_dir(target, root_dir)
    return d, os.path.relpath(d, root_dir)


def collect_external_refs(root_dir, model_name):
    model_dir, _ = resolve_target_dir(root_dir, model_name)
    op_refs = set()
    var_obs = set()

    def scan_file(fpath, is_link=False):
        try:
            with open(fpath, encoding='utf-8', errors='replace') as f:
                txt = f.read()
        except OSError:
            return
        idents = IDENT_WORD_RE.findall(txt)
        op_refs.update(idents)
        if is_link:
            if fpath.endswith(('.cpp', '.h')):
                var_obs.update(idents)
            else:
                var_obs.update(QUOTED_IDENT_RE.findall(txt))

    for sub in ('link', 'sched', 'repro'):
        sd = os.path.join(model_dir, sub)
        if not os.path.isdir(sd):
            continue
        for dirpath, _, fnames in os.walk(sd):
            for fn in fnames:
                if fn.endswith(('.py', '.sh', '.cpp', '.h', '.c', '.txt', '.json')):
                    scan_file(os.path.join(dirpath, fn), is_link=True)

    cfgs_py = os.path.join(model_dir, 'cfgs.py')
    if os.path.isfile(cfgs_py):
        try:
            with open(cfgs_py, encoding='utf-8', errors='replace') as f:
                ctxt = f.read()
        except OSError:
            ctxt = ''
        try:
            tree = ast.parse(ctxt)
            for node in tree.body:
                targets = []
                val_node = None
                if isinstance(node, ast.Assign):
                    targets = [t.id for t in node.targets if isinstance(t, ast.Name)]
                    val_node = node.value
                elif isinstance(node, ast.AnnAssign) and isinstance(node.target, ast.Name):
                    targets = [node.target.id]
                    val_node = node.value
                if val_node is None or 'MAX' not in targets:
                    continue
                for sub in ast.walk(val_node):
                    if isinstance(sub, ast.Constant) and isinstance(sub.value, str):
                        for part in re.split(r'[,/: \t]+', sub.value):
                            part = part.strip()
                            if re.match(r'^[A-Za-z_][A-Za-z0-9_]*$', part):
                                op_refs.add(part)
                                var_obs.add(part)
        except SyntaxError:
            m_max = re.search(r'\bMAX\s*=\s*\{(.*?)\}', ctxt, re.S)
            if m_max:
                for m in re.finditer(r"""['"]([A-Za-z_][A-Za-z0-9_, ]*)['"]""", m_max.group(1)):
                    for part in m.group(1).split(','):
                        part = part.strip()
                        if re.match(r'^[A-Za-z_][A-Za-z0-9_]*$', part):
                            op_refs.add(part)

    return op_refs, var_obs


def is_tuple_var_alias(body, all_vars, known_aliases):
    if not body:
        return False
    if body[0][0] == '<<' and body[-1][0] == '>>':
        has_var = False
        for tok, _, _ in body[1:-1]:
            if tok == ',':
                continue
            if tok not in all_vars and tok not in known_aliases:
                return False
            has_var = True
        return has_var
    return False


def split_top_op(toks, op_tok):
    if not toks:
        return []
    parts = []
    cur = []
    depth = 0
    let_d = 0
    if_cond_d = 0
    bullet_col = toks[0][2] if toks[0][0] == op_tok else None
    i = 0
    n = len(toks)
    if bullet_col is not None:
        i = 1
    while i < n:
        t, ln, col = toks[i]
        if t == 'LET':
            let_d += 1
        elif t == 'IN' and let_d > 0:
            let_d -= 1
        elif t == 'IF':
            if_cond_d += 1
        elif t == 'THEN' and if_cond_d > 0:
            if_cond_d -= 1
        elif t in ('(', '[', '{', '<<'):
            depth += 1
        elif t in (')', ']', '}', '>>'):
            depth = max(0, depth - 1)
        if depth == 0 and let_d == 0 and if_cond_d == 0 and t == op_tok:
            if bullet_col is not None:
                prev_ln = toks[i - 1][1] if i > 0 else -1
                same_line_split = (ln == prev_ln and cur and cur[0][0] not in ('LET', 'IF', '\\E', '\\A', 'CHOOSE'))
                if (ln > prev_ln and col <= bullet_col) or same_line_split:
                    if cur:
                        parts.append(cur)
                        cur = []
                    i += 1
                    continue
            else:
                if cur and cur[0][0] not in ('LET', 'IF', '\\E', '\\A', 'CHOOSE'):
                    parts.append(cur)
                    cur = []
                    i += 1
                    continue
        cur.append(toks[i])
        i += 1
    if cur:
        parts.append(cur)
    return parts


def split_top_conjuncts(toks):
    return split_top_op(toks, '/\\')


def split_top_disjuncts(toks):
    return split_top_op(toks, '\\/')


def strip_outer_parens(toks):
    while len(toks) >= 2 and toks[0][0] == '(' and match_balanced(toks, 0, '(', ')') == len(toks) - 1:
        toks = toks[1:-1]
    return toks


def extract_unchanged_ranges(toks):
    skip = set()
    n = len(toks)
    i = 0
    while i < n:
        if toks[i][0] == 'UNCHANGED':
            skip.add(i)
            if i + 1 < n and toks[i + 1][0] == '<<':
                k = match_balanced(toks, i + 1, '<<', '>>')
                if k > 0:
                    for j in range(i + 1, k + 1):
                        skip.add(j)
                    i = k + 1
                    continue
            elif i + 1 < n and is_ident(toks[i + 1][0]):
                skip.add(i + 1)
                i += 2
                continue
        i += 1
    return [toks[i] for i in range(n) if i not in skip]


def analyze_tla_model(root_dir, model_name, tmp_parent, shared_tla_cache=None):
    model_dir, rel_dir = resolve_target_dir(root_dir, model_name)
    specs_dir = os.path.join(model_dir, 'specs')
    cfgs_py = os.path.join(model_dir, 'cfgs.py')
    if not os.path.isdir(specs_dir):
        return None
    src_tlas = sorted(
        f for f in os.listdir(specs_dir)
        if f.endswith('.tla') and not f.startswith('MC_')
    )
    if not src_tlas:
        return None

    with tempfile.TemporaryDirectory(dir=tmp_parent) as td:
        os.symlink(os.path.join(root_dir, 'tools'), os.path.join(td, 'tools'))
        lib_dir = os.path.join(root_dir, 'lib')
        if os.path.isdir(lib_dir):
            os.symlink(lib_dir, os.path.join(td, 'lib'))
        comp_root = os.path.join(root_dir, 'components')
        if os.path.isdir(comp_root) and not rel_dir.startswith('components' + os.sep):
            os.symlink(comp_root, os.path.join(td, 'components'))
        md = os.path.join(td, rel_dir)
        sd = os.path.join(md, 'specs')
        os.makedirs(sd)
        has_cfgs_py = os.path.isfile(cfgs_py)
        declared = {}
        for fn in os.listdir(specs_dir):
            if has_cfgs_py:
                if fn.endswith('.tla') and not fn.startswith('MC_'):
                    shutil.copy2(os.path.join(specs_dir, fn), os.path.join(sd, fn))
            elif fn.endswith('.tla') or fn.endswith('.cfg'):
                shutil.copy2(os.path.join(specs_dir, fn), os.path.join(sd, fn))
        if has_cfgs_py:
            shutil.copy2(cfgs_py, os.path.join(md, 'cfgs.py'))
            if os.path.isfile(os.path.join(model_dir, 'link', 'configs.txt')):
                os.makedirs(os.path.join(md, 'link'))
                shutil.copy2(os.path.join(model_dir, 'link', 'configs.txt'), os.path.join(md, 'link', 'configs.txt'))
            lint_env = dict(os.environ)
            lint_env['SPEC_LINT_STRUCTURE_ONLY'] = '1'
            res = subprocess.run(
                [sys.executable, '-I', os.path.join(md, 'cfgs.py')],
                capture_output=True,
                text=True,
                timeout=30,
                env=lint_env,
            )
            if res.returncode != 0:
                return {
                    'model': model_name,
                    'error': f'cfgs.py failed: {res.stderr.strip()[:200]}',
                    'dead_ops': [],
                    'dead_consts': [],
                    'write_only_vars': [],
                    'duplicate_cfgs': [],
                    'duplicate_shared_ops': [],
                    'cross_model_extends': [],
                    'dangling_instances': [],
                    'gen_cfgs': [],
                }
            declared = declared_modules(res.stdout)

        all_tlas = sorted(f for f in os.listdir(sd) if f.endswith('.tla'))
        all_cfgs = sorted(f for f in os.listdir(sd) if f.endswith('.cfg'))
        mods = {}
        other_model_mods = {}
        def load_shared_mod(fpath, lib_kind, src_rel):
            if shared_tla_cache is not None and fpath in shared_tla_cache:
                return shared_tla_cache[fpath]
            m = parse_tla_module(fpath)
            m['is_mc'] = False
            m['is_lib'] = True
            m['lib_kind'] = lib_kind
            m['src_rel'] = src_rel
            if shared_tla_cache is not None:
                shared_tla_cache[fpath] = m
            return m

        if os.path.isdir(lib_dir):
            for fn in sorted(f for f in os.listdir(lib_dir) if f.endswith('.tla')):
                m = load_shared_mod(os.path.join(lib_dir, fn), 'lib', os.path.join('lib', fn))
                mods[m['name']] = m
        specs_real = os.path.realpath(specs_dir)
        if os.path.isdir(comp_root):
            for cname in sorted(os.listdir(comp_root)):
                csd = os.path.join(comp_root, cname, 'specs')
                if not os.path.isdir(csd) or os.path.realpath(csd) == specs_real:
                    continue
                for fn in sorted(f for f in os.listdir(csd) if f.endswith('.tla') and not f.startswith('MC_')):
                    if fn.endswith('_If.tla'):
                        m = load_shared_mod(
                            os.path.join(csd, fn),
                            'component',
                            os.path.join('components', cname, 'specs', fn),
                        )
                        mods[m['name']] = m
                        for e in m['extends']:
                            if e not in mods and os.path.isfile(os.path.join(csd, e + '.tla')):
                                mods[e] = load_shared_mod(os.path.join(csd, e + '.tla'), 'component', os.path.join('components', cname, 'specs', e + '.tla'))
                    else:
                        other_model_mods[fn[:-4]] = os.path.join('components', cname, 'specs', fn)
        for fn in all_tlas:
            m = parse_tla_module(os.path.join(sd, fn))
            m['is_mc'] = fn.startswith('MC_') or (fn not in src_tlas)
            m['is_lib'] = False
            m['lib_kind'] = None
            m['src_rel'] = os.path.join(rel_dir, 'specs', fn)
            mods[m['name']] = m

        ext_op_refs, ext_var_obs = collect_external_refs(root_dir, model_name)

        def mod_closure_names(mname, seen=None):
            seen = set() if seen is None else seen
            if mname in seen or mname not in mods:
                return seen
            seen.add(mname)
            for e in mods[mname]['extends']:
                mod_closure_names(e, seen)
            for im, _, _ in mods[mname]['instances']:
                mod_closure_names(im, seen)
            for _, (im, _, _, _, _) in mods[mname]['named_instances'].items():
                mod_closure_names(im, seen)
            return seen

        mod_syms = {
            mn: frozenset(m['defs']) | frozenset(m['constants']) | frozenset(m['named_instances'])
            for mn, m in mods.items()
        }
        mod_order_cache = {}

        def get_mod_order(mname):
            hit = mod_order_cache.get(mname)
            if hit is not None:
                return hit
            order = []
            seen = set()

            def walk(cur):
                if cur in seen or cur not in mods:
                    return
                seen.add(cur)
                order.append(cur)
                cmod = mods[cur]
                for e in cmod['extends']:
                    walk(e)
                for im, _, _ in cmod['instances']:
                    walk(im)

            walk(mname)
            res = tuple(order)
            mod_order_cache[mname] = res
            return res

        def resolve_symbol(mname, sym):
            return tuple((cur, sym) for cur in get_mod_order(mname) if sym in mod_syms[cur])

        reachable_syms = set()
        reachable_mods = set()
        cfg_entries = []
        dup_buckets = collections.defaultdict(list)
        cfg_closures = {}

        for cfn in all_cfgs:
            cpath = os.path.join(sd, cfn)
            cname = cfn[:-4]
            assigned_c, override_ops, entries, cfg_clean = parse_cfg_file(cpath, return_clean=True)
            used_ops = set(override_ops)
            for k, vs in entries.items():
                if k != 'CONST_VAL_REFS':
                    used_ops |= vs
            picked = pick_module_for_cfg(mods, cpath, assigned_c, used_ops, closures=cfg_closures, declared=declared)
            if not picked:
                continue
            cfg_entries.append((cname, picked, assigned_c, override_ops, entries))
            for pm in picked:
                reachable_mods.add(pm)

            norm_cfg = '\n'.join(s for ln in cfg_clean.splitlines() if (s := ' '.join(ln.split())))
            mc_norm = ''
            if len(picked) == 1:
                pm = picked[0]
                if mods[pm]['is_mc']:
                    with open(mods[pm]['path'], encoding='utf-8', errors='replace') as f:
                        mc_raw = strip_tla_comments(f.read())
                    mc_raw = re.sub(r'\b' + re.escape(pm) + r'\b', '<MC_SELF>', mc_raw)
                    mc_lines = [' '.join(ln.split()) for ln in mc_raw.splitlines() if ln.strip()]
                    mc_norm = '\n'.join(mc_lines)
                    base_key = tuple(sorted(mods[pm]['extends']))
                else:
                    base_key = (pm,)
            else:
                base_key = tuple(sorted(picked))
            h = hashlib.sha256((str(base_key) + '\n---\n' + mc_norm + '\n---\n' + norm_cfg).encode('utf-8')).hexdigest()
            dup_buckets[h].append(cname)

        queue = collections.deque()

        def mark_reach(mname, sym):
            for hit in resolve_symbol(mname, sym):
                if hit not in reachable_syms:
                    reachable_syms.add(hit)
                    queue.append(hit)

        seen_msub = set()
        for cname, picked, assigned_c, override_ops, entries in cfg_entries:
            for pm in picked:
                for k, vs in entries.items():
                    for v in vs:
                        mark_reach(pm, v)
                for ov in override_ops:
                    mark_reach(pm, ov)
                for msub in mod_closure_names(pm):
                    if msub in mods and msub not in seen_msub:
                        seen_msub.add(msub)
                        for a_toks in mods[msub]['assumes']:
                            refs, _, _ = extract_refs_from_tokens(a_toks)
                            for r in refs:
                                mark_reach(msub, r)
                        for im, wtoks, _ in mods[msub]['instances']:
                            refs, _, _ = extract_refs_from_tokens(wtoks)
                            for r in refs:
                                mark_reach(msub, r)

        for mname, mod in mods.items():
            if mod['is_mc'] or mod.get('is_lib'):
                continue
            mod_used_ext = mname in ext_op_refs
            for sym in list(mod['defs'].keys()) + list(mod['constants'].keys()):
                if sym in ext_op_refs:
                    mark_reach(mname, sym)
                    mod_used_ext = True
            if mod_used_ext:
                for a_toks in mod['assumes']:
                    refs, _, _ = extract_refs_from_tokens(a_toks)
                    for r in refs:
                        mark_reach(mname, r)

        def resolve_named_instance(mname, alias):
            for cur in get_mod_order(mname):
                ni = mods[cur]['named_instances'].get(alias)
                if ni is not None:
                    return ni
            return None

        while queue:
            mname, sym = queue.popleft()
            mod = mods[mname]
            if sym in mod['defs']:
                d = mod['defs'][sym]
                refs, _, _ = extract_refs_from_tokens(d['header'] + d['body'], bound=d['params'])
                for r in refs:
                    mark_reach(mname, r)
                for i_tok in range(len(d['body']) - 2):
                    if d['body'][i_tok + 1][0] == '!':
                        alias = d['body'][i_tok][0]
                        target_op = d['body'][i_tok + 2][0]
                        ni = resolve_named_instance(mname, alias)
                        if ni is not None:
                            mark_reach(ni[0], target_op)
            elif sym in mod['named_instances']:
                im, wtoks, _, _, params = mod['named_instances'][sym]
                refs, _, _ = extract_refs_from_tokens(wtoks, bound=params)
                for r in refs:
                    mark_reach(mname, r)
                for i_tok in range(len(wtoks) - 1):
                    if wtoks[i_tok + 1][0] == '<-' and is_ident(wtoks[i_tok][0]):
                        mark_reach(im, wtoks[i_tok][0])

        dead_ops = []
        dead_consts = []
        for fn in src_tlas:
            mname = fn[:-4]
            if mname not in mods:
                continue
            mod = mods[mname]
            for dname, dinfo in sorted(mod['defs'].items(), key=lambda kv: kv[1]['line']):
                if (mname, dname) not in reachable_syms:
                    dead_ops.append({
                        'file': mod['src_rel'],
                        'module': mname,
                        'name': dname,
                        'line': dinfo['line'],
                    })
            for cname, ln in sorted(mod['constants'].items(), key=lambda kv: kv[1]):
                if (mname, cname) not in reachable_syms:
                    dead_consts.append({
                        'file': mod['src_rel'],
                        'module': mname,
                        'name': cname,
                        'line': ln,
                    })

        duplicate_cfgs = []
        for h, names in sorted(dup_buckets.items(), key=lambda kv: sorted(kv[1])[0]):
            if len(names) > 1:
                duplicate_cfgs.append(sorted(names))

        write_only_vars = analyze_write_only_vars(
            mods, src_tlas, cfg_entries, ext_op_refs, ext_var_obs, resolve_symbol, resolve_named_instance, get_mod_order
        )

        shared_ops = {}
        for mname, mod in sorted(mods.items()):
            if mod.get('lib_kind') != 'lib':
                continue
            has_vars = bool(mod['variables'])
            for dname, dinfo in mod['defs'].items():
                if not dinfo['local'] and dname not in LOCAL_ALLOWED_OPS:
                    shared_ops[dname] = (mname, has_vars)

        def closure_vars_local(mname):
            v = set()
            for cur in get_mod_order(mname):
                v.update(mods[cur]['variables'].keys())
            return v

        def op_is_action(mname, sym, visited=None):
            visited = set() if visited is None else visited
            key = (mname, sym)
            if key in visited:
                return False
            visited.add(key)
            for hm, hs in resolve_symbol(mname, sym):
                mod = mods[hm]
                if hs not in mod['defs']:
                    continue
                d = mod['defs'][hs]
                refs, primed, _ = extract_refs_from_tokens(d['body'], bound=d['params'])
                mv = closure_vars_local(hm)
                if primed & mv:
                    return True
                for r in refs:
                    if op_is_action(hm, r, visited):
                        return True
            return False

        duplicate_shared_ops = []
        for fn in src_tlas:
            mname = fn[:-4]
            if mname not in mods:
                continue
            mod = mods[mname]
            for dname, dinfo in sorted(mod['defs'].items(), key=lambda kv: kv[1]['line']):
                if dname in shared_ops and dname not in LOCAL_ALLOWED_OPS:
                    lib_mod, lib_has_vars = shared_ops[dname]
                    if not lib_has_vars and op_is_action(mname, dname):
                        continue
                    duplicate_shared_ops.append({
                        'file': mod['src_rel'],
                        'module': mname,
                        'name': dname,
                        'line': dinfo['line'],
                        'library': lib_mod,
                    })

        for base_other in ('models',):
            other_root = os.path.join(root_dir, base_other)
            if os.path.isdir(other_root):
                for om in sorted(os.listdir(other_root)):
                    osd = os.path.join(other_root, om, 'specs')
                    if not os.path.isdir(osd) or os.path.realpath(osd) == specs_real:
                        continue
                    for fn in sorted(os.listdir(osd)):
                        if fn.endswith('.tla') and not fn.startswith('MC_'):
                            other_model_mods[fn[:-4]] = os.path.join(base_other, om, 'specs', fn)

        cross_model_extends = []
        for fn in src_tlas:
            mname = fn[:-4]
            if mname not in mods:
                continue
            mod = mods[mname]
            deps = [(e, 'EXTENDS') for e in mod['extends']]
            deps += [(im, 'INSTANCE') for im, _, _ in mod['instances']]
            deps += [(im, 'INSTANCE') for im, _, _, _, _ in mod['named_instances'].values()]
            seen_dep = set()
            for dep, kind in deps:
                if dep in seen_dep or dep in STD_TLA_MODS or dep in mods:
                    continue
                if dep in other_model_mods:
                    seen_dep.add(dep)
                    cross_model_extends.append({
                        'file': mod['src_rel'],
                        'module': mname,
                        'kind': kind,
                        'target': dep,
                        'target_file': other_model_mods[dep],
                    })

        def resolve_mod_symbol_any(target_m, sym, seen_m=None):
            seen_m = set() if seen_m is None else seen_m
            if target_m in seen_m or target_m not in mods:
                return False
            seen_m.add(target_m)
            tmod = mods[target_m]
            if (
                sym in tmod['defs']
                or sym in tmod['constants']
                or sym in tmod['variables']
                or sym in tmod['named_instances']
            ):
                return True
            for e in tmod['extends']:
                if resolve_mod_symbol_any(e, sym, seen_m):
                    return True
            for im, _, _ in tmod['instances']:
                if resolve_mod_symbol_any(im, sym, seen_m):
                    return True
            return False

        def valid_module_prefixes(mname):
            seen_m = set()
            stack = [mname]
            prefs = set(STD_TLA_MODS)
            while stack:
                cur = stack.pop()
                if cur in seen_m or cur not in mods:
                    continue
                seen_m.add(cur)
                prefs.add(cur)
                cmod = mods[cur]
                for e in cmod['extends']:
                    prefs.add(e)
                    stack.append(e)
                for im, _, _ in cmod['instances']:
                    prefs.add(im)
                    stack.append(im)
            return prefs

        def scan_dangling_bang(mod, mname, toks, mod_prefs, seen_d):
            found = []
            local_lets = set()
            n_t = len(toks)
            for idx in range(n_t):
                if toks[idx][0] == 'LET':
                    j = idx + 1
                    ld = 1
                    bd = 0
                    while j < n_t and ld > 0:
                        tj = toks[j][0]
                        if tj == 'LET':
                            ld += 1
                        elif tj == 'IN':
                            ld -= 1
                            if ld == 0:
                                break
                        elif tj in ('(', '[', '{', '<<'):
                            bd += 1
                        elif tj in (')', ']', '}', '>>'):
                            bd = max(0, bd - 1)
                        elif ld == 1 and bd == 0 and is_ident(tj):
                            k = j + 1
                            while k < n_t and toks[k][0] in ('(', '['):
                                cl = ')' if toks[k][0] == '(' else ']'
                                km = match_balanced(toks, k, toks[k][0], cl)
                                if km < 0:
                                    break
                                k = km + 1
                            if k < n_t and toks[k][0] == '==':
                                local_lets.add(tj)
                        j += 1
                if idx + 2 >= n_t or toks[idx + 1][0] != '!':
                    continue
                op_tok = toks[idx + 2][0]
                if not is_ident(op_tok):
                    continue
                pref_tok = None
                pref_ln = toks[idx][1]
                if is_ident(toks[idx][0]):
                    prev_t = toks[idx - 1][0] if idx > 0 else ''
                    if prev_t == '!':
                        continue
                    pref_tok = toks[idx][0]
                elif toks[idx][0] == ')':
                    bd = 1
                    k = idx - 1
                    while k >= 0 and bd > 0:
                        if toks[k][0] == ')':
                            bd += 1
                        elif toks[k][0] == '(':
                            bd -= 1
                        k -= 1
                    if k >= 0 and is_ident(toks[k][0]):
                        pref_tok = toks[k][0]
                        pref_ln = toks[k][1]
                if not pref_tok or pref_tok in local_lets:
                    continue
                ni = resolve_named_instance(mname, pref_tok)
                if ni is not None:
                    target_mod = ni[0]
                    if target_mod in mods and not resolve_mod_symbol_any(target_mod, op_tok):
                        key = (mod['src_rel'], pref_ln, pref_tok, op_tok, 'unknown_instance_op')
                        if key not in seen_d:
                            seen_d.add(key)
                            found.append({
                                'file': mod['src_rel'],
                                'module': mname,
                                'line': pref_ln,
                                'prefix': pref_tok,
                                'op': op_tok,
                                'target_module': target_mod,
                                'kind': 'unknown_instance_op',
                            })
                    continue
                if pref_tok in mod_prefs:
                    continue
                key = (mod['src_rel'], pref_ln, pref_tok, op_tok, 'dangling_prefix')
                if key not in seen_d:
                    seen_d.add(key)
                    found.append({
                        'file': mod['src_rel'],
                        'module': mname,
                        'line': pref_ln,
                        'prefix': pref_tok,
                        'op': op_tok,
                        'kind': 'dangling_prefix',
                    })
            return found

        dangling_instances = []
        seen_dangling = set()
        for fn in src_tlas:
            mname = fn[:-4]
            if mname not in mods:
                continue
            mod = mods[mname]
            mod_prefs = valid_module_prefixes(mname)
            for _, dinfo in sorted(mod['defs'].items(), key=lambda kv: kv[1]['line']):
                dangling_instances.extend(
                    scan_dangling_bang(mod, mname, dinfo['body'], mod_prefs, seen_dangling)
                )
            for a_toks in mod['assumes']:
                dangling_instances.extend(
                    scan_dangling_bang(mod, mname, a_toks, mod_prefs, seen_dangling)
                )
            for _, wtoks, _ in mod['instances']:
                dangling_instances.extend(
                    scan_dangling_bang(mod, mname, wtoks, mod_prefs, seen_dangling)
                )
            for _, (_, wtoks, _, _, _) in mod['named_instances'].items():
                dangling_instances.extend(
                    scan_dangling_bang(mod, mname, wtoks, mod_prefs, seen_dangling)
                )
        dangling_instances.sort(key=lambda x: (x['file'], x['line'], x['prefix'], x['op']))

        return {
            'model': model_name,
            'configs': len(all_cfgs),
            'modules': len(src_tlas),
            'dead_ops': dead_ops,
            'dead_consts': dead_consts,
            'write_only_vars': write_only_vars,
            'duplicate_cfgs': duplicate_cfgs,
            'duplicate_shared_ops': duplicate_shared_ops,
            'cross_model_extends': cross_model_extends,
            'dangling_instances': dangling_instances,
            'gen_cfgs': [c[:-4] for c in all_cfgs],
        }


def analyze_write_only_vars(
    mods, src_tlas, cfg_entries, ext_op_refs, ext_var_obs, resolve_symbol, resolve_named_instance, get_mod_order
):
    closure_vars_map = {
        mn: frozenset(v for cur in get_mod_order(mn) for v in mods[cur]['variables'])
        for mn in mods
    }
    closure_vars = lambda mname: closure_vars_map.get(mname, frozenset())

    all_model_vars = {
        v for fn in src_tlas if fn[:-4] in mods for v in mods[fn[:-4]]['variables']
    }
    if not all_model_vars:
        return []

    tuple_aliases = set()
    changed = True
    while changed:
        changed = False
        for mname, mod in mods.items():
            mv = closure_vars_map[mname]
            for dname, dinfo in mod['defs'].items():
                if dname not in tuple_aliases and not dinfo['params'] and is_tuple_var_alias(dinfo['body'], mv, tuple_aliases):
                    tuple_aliases.add(dname)
                    changed = True

    def_refs_cache = {}
    clean_refs_cache = {}

    def _bangs(toks):
        return tuple((toks[i][0], toks[i + 2][0]) for i in range(len(toks) - 2) if toks[i + 1][0] == '!')

    def get_def_refs(hm, hs):
        hit = def_refs_cache.get((hm, hs))
        if hit is None:
            d = mods[hm]['defs'][hs]
            refs, primed, subs = extract_refs_from_tokens(d['body'], bound=d['params'])
            hit = def_refs_cache[(hm, hs)] = (refs, primed, subs, _bangs(d['body']))
        return hit

    def get_clean_refs(hm, hs, is_ni):
        hit = clean_refs_cache.get((hm, hs, is_ni))
        if hit is None:
            if is_ni:
                _, toks, _, _, params = mods[hm]['named_instances'][hs]
            else:
                d = mods[hm]['defs'][hs]
                toks, params = d['body'], d['params']
            cleaned = extract_unchanged_ranges(toks)
            refs, _, subs = extract_refs_from_tokens(cleaned, bound=params)
            hit = clean_refs_cache[(hm, hs, is_ni)] = (refs, subs, () if is_ni else _bangs(cleaned))
        return hit

    op_reads_cache = {}

    def op_reads_resolved(hm, hs):
        if hs in tuple_aliases:
            return frozenset()
        key = (hm, hs)
        if key in op_reads_cache:
            return op_reads_cache[key]
        res, visited, stack = set(), {key}, [key]
        while stack:
            cm, cs = stack.pop()
            if cs in tuple_aliases:
                continue
            mod = mods[cm]
            is_ni = cs in mod['named_instances']
            if not is_ni and cs not in mod['defs']:
                continue
            mv = closure_vars_map[cm]
            refs, subs, bangs = get_clean_refs(cm, cs, is_ni)
            next_syms = []
            for r in refs:
                if r in subs and r in tuple_aliases:
                    continue
                if r in mv:
                    res.add(r)
                elif r not in tuple_aliases:
                    next_syms.append((cm, r))
            for alias, target_op in bangs:
                ni = resolve_named_instance(cm, alias)
                if ni is not None:
                    next_syms.append((ni[0], target_op))
            for qm, qs in next_syms:
                for nk in resolve_symbol(qm, qs):
                    if nk in op_reads_cache:
                        res.update(op_reads_cache[nk])
                    elif nk not in visited:
                        visited.add(nk)
                        stack.append(nk)
        op_reads_cache[key] = frozenset(res)
        return op_reads_cache[key]

    def op_reads_vars(mname, sym):
        hits = resolve_symbol(mname, sym)
        if len(hits) == 1:
            return op_reads_resolved(*hits[0])
        res = set()
        for hm, hs in hits:
            res.update(op_reads_resolved(hm, hs))
        return res

    op_primed_cache = {}

    def op_has_primed_resolved(hm, hs):
        key = (hm, hs)
        if key in op_primed_cache:
            return op_primed_cache[key]
        visited, stack = {key}, [key]
        while stack:
            cm, cs = stack.pop()
            if cs not in mods[cm]['defs']:
                continue
            refs, primed, _, bangs = get_def_refs(cm, cs)
            if primed & closure_vars_map[cm]:
                op_primed_cache[key] = True
                return True
            next_syms = [(cm, r) for r in refs]
            for alias, target_op in bangs:
                ni = resolve_named_instance(cm, alias)
                if ni is not None:
                    next_syms.append((ni[0], target_op))
            for qm, qs in next_syms:
                for nk in resolve_symbol(qm, qs):
                    nc = op_primed_cache.get(nk)
                    if nc is True:
                        op_primed_cache[key] = True
                        return True
                    if nc is None and nk not in visited:
                        visited.add(nk)
                        stack.append(nk)
        op_primed_cache[key] = False
        return False

    def op_has_primed(mname, sym):
        return any(op_has_primed_resolved(hm, hs) for hm, hs in resolve_symbol(mname, sym))

    obs_vars = set()
    typeok_only_candidates = set()
    guard_vars = set()
    prop_roots = set()
    dep_edges = collections.defaultdict(set)

    for v in all_model_vars:
        if v in ext_var_obs:
            obs_vars.add(v)

    init_roots = set()
    next_roots = set()
    obs_roots = set()
    typeok_roots = set()
    spec_roots = set()

    for cname, picked, assigned_c, override_ops, entries in cfg_entries:
        for pm in picked:
            for op in entries['INIT']:
                init_roots.add((pm, op))
            for op in entries['NEXT']:
                next_roots.add((pm, op))
            for op in entries['SPECIFICATION']:
                spec_roots.add((pm, op))
            for k in ('INVARIANT', 'PROPERTY', 'CONSTRAINT', 'ACTION_CONSTRAINT', 'VIEW', 'ALIAS', 'POSTCONDITION'):
                for op in entries[k]:
                    if k == 'INVARIANT' and op == 'TypeOK':
                        typeok_roots.add((pm, op))
                    else:
                        obs_roots.add((pm, op))
                    if k == 'PROPERTY':
                        prop_roots.add((pm, op))
            for ov in override_ops:
                obs_roots.add((pm, ov))

    seen_spec_defs = set()
    for pm, op in spec_roots:
        for hm, hs in resolve_symbol(pm, op):
            if (hm, hs) in seen_spec_defs or hs not in mods[hm]['defs']:
                continue
            seen_spec_defs.add((hm, hs))
            body = mods[hm]['defs'][hs]['body']
            for cj in split_top_conjuncts(body):
                refs, _, subs = extract_refs_from_tokens(cj)
                has_box = any(tok == '[' for tok, _, _ in cj) and any(tok == ']' for tok, _, _ in cj)
                target_roots = (
                    next_roots
                    if (has_box or any(tok.startswith(('WF_', 'SF_')) for tok, _, _ in cj))
                    else init_roots
                )
                for r in refs:
                    if r not in subs and r not in tuple_aliases:
                        target_roots.add((hm, r))

    for mname, mod in mods.items():
        if mod['is_mc'] or mod.get('is_lib'):
            continue
        for dname in mod['defs']:
            if dname in ext_op_refs and not op_has_primed(mname, dname):
                obs_roots.add((mname, dname))

    for pm, op in obs_roots:
        obs_vars |= op_reads_vars(pm, op)

    def toks_reads_vars(mname, toks, bound):
        mv = closure_vars(mname)
        cleaned = extract_unchanged_ranges(toks)
        refs, _, subs = extract_refs_from_tokens(cleaned, bound=bound)
        res = set()
        for r in refs:
            if r in subs and r in tuple_aliases:
                continue
            if r in mv:
                res.add(r)
            elif r not in tuple_aliases:
                res |= op_reads_vars(mname, r)
        for i_tok in range(len(cleaned) - 2):
            if cleaned[i_tok + 1][0] == '!':
                ni = resolve_named_instance(mname, cleaned[i_tok][0])
                if ni is not None:
                    res |= op_reads_vars(ni[0], cleaned[i_tok + 2][0])
        return res

    seen_typeok = set()
    for pm, op in typeok_roots:
        for hm, hs in resolve_symbol(pm, op):
            if (hm, hs) in seen_typeok or hs not in mods[hm]['defs']:
                continue
            seen_typeok.add((hm, hs))
            d = mods[hm]['defs'][hs]
            mv = closure_vars(hm)
            for cj in split_top_conjuncts(d['body']):
                cj = strip_outer_parens(cj)
                if len(cj) >= 3 and cj[0][0] in mv and cj[1][0] == '\\in':
                    rhs_vars = toks_reads_vars(hm, cj[2:], d['params'])
                    if not rhs_vars:
                        typeok_only_candidates.add(cj[0][0])
                        continue
                obs_vars |= toks_reads_vars(hm, cj, d['params'])

    op_writes_cache = {}

    def op_writes_vars(hm, hs):
        key = (hm, hs)
        if key in op_writes_cache:
            return op_writes_cache[key]
        res, seen_ops, stack = set(), {key}, [key]
        while stack:
            cm, cs = stack.pop()
            refs, primed, _, _ = get_def_refs(cm, cs)
            res.update(primed & closure_vars_map[cm])
            for r in refs:
                for nk in resolve_symbol(cm, r):
                    if nk[1] not in mods[nk[0]]['defs']:
                        continue
                    if nk in op_writes_cache:
                        res.update(op_writes_cache[nk])
                    elif nk not in seen_ops:
                        seen_ops.add(nk)
                        stack.append(nk)
        op_writes_cache[key] = frozenset(res)
        return op_writes_cache[key]

    for pm, op in prop_roots:
        for hm, hs in resolve_symbol(pm, op):
            if hs in mods[hm]['defs']:
                obs_vars |= op_writes_vars(hm, hs)

    def toks_writes_vars(mname, toks, bound):
        mv = closure_vars(mname)
        refs, primed, _ = extract_refs_from_tokens(toks, bound=bound)
        res = set(primed & mv)
        for r in refs:
            for hm, hs in resolve_symbol(mname, r):
                if hs in mods[hm]['defs']:
                    res.update(op_writes_vars(hm, hs))
        return res

    def analyze_action_expr(mname, toks, bound, is_init=False, visited_ops=None):
        if visited_ops is None:
            visited_ops = set()
        toks = strip_outer_parens(toks)
        if not toks:
            return
        mv = closure_vars(mname)

        if toks[0][0] == '/\\':
            conjs = split_top_conjuncts(toks)
            if len(conjs) > 1:
                for c in conjs:
                    analyze_action_expr(mname, c, bound, is_init=is_init, visited_ops=visited_ops)
                return
            toks = conjs[0] if conjs else []
            if not toks:
                return
        elif toks[0][0] == '\\/':
            disjs = split_top_disjuncts(toks)
            if len(disjs) > 1:
                for d in disjs:
                    analyze_action_expr(mname, d, bound, is_init=is_init, visited_ops=visited_ops)
                return
            toks = disjs[0] if disjs else []
            if not toks:
                return
        else:
            disjs = split_top_disjuncts(toks)
            if len(disjs) > 1:
                for d in disjs:
                    analyze_action_expr(mname, d, bound, is_init=is_init, visited_ops=visited_ops)
                return
            conjs = split_top_conjuncts(toks)
            if len(conjs) > 1:
                for c in conjs:
                    analyze_action_expr(mname, c, bound, is_init=is_init, visited_ops=visited_ops)
                return

        if toks[0][0] == 'UNCHANGED':
            return

        if toks[0][0] == 'LET':
            depth = 0
            in_idx = -1
            for idx, (t, _, _) in enumerate(toks):
                if t == 'LET':
                    depth += 1
                elif t == 'IN':
                    depth -= 1
                    if depth == 0:
                        in_idx = idx
                        break
            if in_idx > 0:
                let_toks = toks[1:in_idx]
                in_toks = toks[in_idx + 1:]
                local_defs = {}
                local_reads = {}
                j = 0
                ln = len(let_toks)
                ld = 0
                bd = 0
                lstarts = []
                while j < ln:
                    tj = let_toks[j][0]
                    if tj == 'LET':
                        ld += 1
                    elif tj == 'IN' and ld > 0:
                        ld -= 1
                    elif tj in ('(', '[', '{', '<<'):
                        bd += 1
                    elif tj in (')', ']', '}', '>>'):
                        bd = max(0, bd - 1)
                    elif ld == 0 and bd == 0 and is_ident(tj):
                        k = j + 1
                        while k < ln and let_toks[k][0] in ('(', '['):
                            cl = ')' if let_toks[k][0] == '(' else ']'
                            km = match_balanced(let_toks, k, let_toks[k][0], cl)
                            if km < 0:
                                break
                            k = km + 1
                        if k < ln and let_toks[k][0] == '==':
                            lstarts.append((j, tj, k + 1))
                            j = k + 1
                            continue
                    j += 1
                for idx_l, (sj, lname, bstart) in enumerate(lstarts):
                    bend = lstarts[idx_l + 1][0] if idx_l + 1 < len(lstarts) else ln
                    local_defs[lname] = let_toks[bstart:bend]
                    local_reads[lname] = toks_reads_vars(mname, local_defs[lname], bound)
                local_ref_map = {
                    lname: extract_refs_from_tokens(lbody, bound=bound)[0]
                    for lname, lbody in local_defs.items()
                }
                changed_l = True
                while changed_l:
                    changed_l = False
                    for lname, lrefs in local_ref_map.items():
                        for lr in lrefs:
                            if lr in local_reads and not (local_reads[lr] <= local_reads[lname]):
                                local_reads[lname] |= local_reads[lr]
                                changed_l = True
                analyze_action_expr(mname, in_toks, bound, is_init=is_init, visited_ops=visited_ops)
                in_conj_info = [
                    (ic, extract_refs_from_tokens(ic, bound=bound)[0])
                    for ic in split_top_conjuncts(in_toks)
                ]
                for lname, lvs in local_reads.items():
                    if not lvs:
                        continue
                    used_in_guard = False
                    fed_vars = set()
                    for ic, ic_refs in in_conj_info:
                        if lname not in ic_refs:
                            continue
                        if len(ic) >= 3 and ic[0][0] in mv and ic[1][0] == "'" and ic[2][0] in ('=', '\\in'):
                            fed_vars.add(ic[0][0])
                        elif is_init and len(ic) >= 2 and ic[0][0] in mv and ic[1][0] in ('=', '\\in'):
                            fed_vars.add(ic[0][0])
                        else:
                            used_in_guard = True
                    if used_in_guard:
                        guard_vars.update(lvs)
                    else:
                        for w in fed_vars:
                            for u in lvs:
                                dep_edges[u].add(w)
                return

        if toks[0][0] in ('\\E', '\\A'):
            colon_idx = -1
            depth = 0
            for idx, (t, _, _) in enumerate(toks):
                if t in ('(', '[', '{', '<<'):
                    depth += 1
                elif t in (')', ']', '}', '>>'):
                    depth = max(0, depth - 1)
                elif depth == 0 and t == ':':
                    colon_idx = idx
                    break
            if colon_idx > 0:
                hdr = toks[1:colon_idx]
                body = toks[colon_idx + 1:]
                new_bound = set(bound)
                in_pos = -1
                for idx, (t, _, _) in enumerate(hdr):
                    if t == '\\in':
                        in_pos = idx
                        break
                    if is_ident(t):
                        new_bound.add(t)
                if in_pos >= 0:
                    dom_toks = hdr[in_pos + 1:]
                    dom_reads = toks_reads_vars(mname, dom_toks, new_bound)
                    guard_vars.update(dom_reads)
                analyze_action_expr(mname, body, new_bound, is_init=is_init, visited_ops=visited_ops)
                return

        if toks[0][0] == 'IF':
            depth = 0
            then_idx = -1
            else_idx = -1
            if_d = 0
            for idx, (t, _, _) in enumerate(toks):
                if t == 'IF':
                    if_d += 1
                elif t == 'THEN' and if_d == 1 and depth == 0 and then_idx < 0:
                    then_idx = idx
                elif t == 'ELSE' and depth == 0:
                    if if_d == 1 and else_idx < 0:
                        else_idx = idx
                    if_d = max(0, if_d - 1)
                elif t in ('(', '[', '{', '<<'):
                    depth += 1
                elif t in (')', ']', '}', '>>'):
                    depth = max(0, depth - 1)
            if then_idx > 0 and else_idx > then_idx:
                cond_toks = toks[1:then_idx]
                then_toks = toks[then_idx + 1:else_idx]
                else_toks = toks[else_idx + 1:]
                cond_reads = toks_reads_vars(mname, cond_toks, bound)
                written = toks_writes_vars(mname, then_toks, bound) | toks_writes_vars(mname, else_toks, bound)
                if written:
                    for u in cond_reads:
                        for w in written:
                            dep_edges[u].add(w)
                    if not (any(t[0] == "'" for t in then_toks) and any(t[0] == "'" for t in else_toks)):
                        guard_vars.update(cond_reads)
                else:
                    guard_vars.update(cond_reads)
                analyze_action_expr(mname, then_toks, bound, is_init=is_init, visited_ops=visited_ops)
                analyze_action_expr(mname, else_toks, bound, is_init=is_init, visited_ops=visited_ops)
                return

        if len(toks) >= 3 and toks[0][0] in mv and toks[1][0] == "'" and toks[2][0] in ('=', '\\in'):
            lhs = toks[0][0]
            rhs_toks = toks[3:]
            _, rhs_primed, _ = extract_refs_from_tokens(rhs_toks, bound=bound)
            if not (rhs_primed & mv):
                rhs_reads = toks_reads_vars(mname, rhs_toks, bound)
                for u in rhs_reads:
                    dep_edges[u].add(lhs)
                return

        if is_init and len(toks) >= 2 and toks[0][0] in mv and toks[1][0] in ('=', '\\in'):
            lhs = toks[0][0]
            rhs_toks = toks[2:]
            rhs_reads = toks_reads_vars(mname, rhs_toks, bound)
            if lhs not in rhs_reads:
                for u in rhs_reads:
                    dep_edges[u].add(lhs)
                return

        if is_ident(toks[0][0]):
            op_name = toks[0][0]
            call_end = 1
            arg_toks = []
            if len(toks) > 1 and toks[1][0] == '(':
                k = match_balanced(toks, 1, '(', ')')
                if k == len(toks) - 1:
                    call_end = k + 1
                    arg_toks = toks[2:k]
            if call_end == len(toks):
                hits = resolve_symbol(mname, op_name)
                if hits:
                    hm, hs = hits[0]
                    if hs in mods[hm]['defs']:
                        d = mods[hm]['defs'][hs]
                        is_action_call = is_init or op_has_primed(hm, hs)
                        if is_action_call:
                            if arg_toks:
                                arg_reads = toks_reads_vars(mname, arg_toks, bound)
                                guard_vars.update(arg_reads)
                            key = (hm, hs, is_init)
                            if key not in visited_ops:
                                visited_ops.add(key)
                                analyze_action_expr(hm, d['body'], d['params'], is_init=is_init, visited_ops=visited_ops)
                            return

        reads = toks_reads_vars(mname, toks, bound)
        guard_vars.update(reads)

    visited_init = set()
    for pm, op in init_roots:
        for hm, hs in resolve_symbol(pm, op):
            if hs in mods[hm]['defs'] and (hm, hs, True) not in visited_init:
                visited_init.add((hm, hs, True))
                d = mods[hm]['defs'][hs]
                analyze_action_expr(hm, d['body'], d['params'], is_init=True, visited_ops=visited_init)

    visited_next = set()
    for pm, op in next_roots:
        for hm, hs in resolve_symbol(pm, op):
            if hs in mods[hm]['defs'] and (hm, hs, False) not in visited_next:
                visited_next.add((hm, hs, False))
                d = mods[hm]['defs'][hs]
                analyze_action_expr(hm, d['body'], d['params'], is_init=False, visited_ops=visited_next)

    rev_edges = collections.defaultdict(set)
    for u, ws in dep_edges.items():
        for w in ws:
            rev_edges[w].add(u)

    def backward_live(seeds):
        live = set(seeds)
        q = collections.deque(seeds)
        while q:
            cur = q.popleft()
            for prev in rev_edges.get(cur, ()):
                if prev not in live:
                    live.add(prev)
                    q.append(prev)
        return live

    live_with_typeok = backward_live(obs_vars | guard_vars | typeok_only_candidates)
    live_no_typeok = backward_live(obs_vars | guard_vars)

    findings = []
    for fn in src_tlas:
        mname = fn[:-4]
        if mname not in mods:
            continue
        mod = mods[mname]
        for vname, ln in sorted(mod['variables'].items(), key=lambda kv: kv[1]):
            if vname not in live_with_typeok:
                findings.append({
                    'file': mod['src_rel'],
                    'module': mname,
                    'name': vname,
                    'line': ln,
                    'kind': 'write_only',
                })
            elif vname not in live_no_typeok:
                findings.append({
                    'file': mod['src_rel'],
                    'module': mname,
                    'name': vname,
                    'line': ln,
                    'kind': 'typeok_only',
                })
    return findings


def strip_lean_comments(text):
    return repo.strip_lean_comments(text, blank_strings=True)


LEAN_DECL_RE = re.compile(
    r'^(?P<indent>[ \t]*)'
    r'(?:(?:private|protected|partial|noncomputable|unsafe|scoped|local)\s+)*'
    r'(?P<kw>def|abbrev|theorem|lemma|example|instance|structure|inductive|class|opaque|axiom)\b'
    r'(?:\s+(?P<name>[A-Za-z_][A-Za-z0-9_.\']*))?'
)

LEAN_DECL_HEAD_RE = re.compile(
    r'^(?:@\[[^\]]*\]\s*)*'
    r'(?:(?:private|protected|partial|noncomputable|unsafe|scoped|local)\s+)*'
    r'(?:def|abbrev|theorem|lemma|example|instance|structure|inductive|class|opaque|axiom)\s+'
    r'([A-Za-z_][A-Za-z0-9_.\']*)'
)
LEAN_BODY_TOK_RE = re.compile(r"[A-Za-z_][A-Za-z0-9_.']*")
LEAN_NS_RE = re.compile(r'^namespace\s+([A-Za-z_][A-Za-z0-9_.]*)')
LEAN_SEC_RE = re.compile(r'^section(?:\s+([A-Za-z_][A-Za-z0-9_.]*))?\b')
LEAN_END_RE = re.compile(r'^end(?:\s+([A-Za-z_][A-Za-z0-9_.]*))?\b')
LEAN_SIMP_EXT_RE = re.compile(r'\b(simp|ext|instance|coe|match_pattern|macro|elab|tactic|refl|symm|trans|aesop)\b')
LEAN_CTOR_RE = re.compile(r"^\s*\|\s*([A-Za-z_][A-Za-z0-9_']*)", re.M)

LEAN_CMD_RE = re.compile(r'^[ \t]*(?:#eval|#check|#print|#reduce|run_cmd|attribute|macro|syntax|elab|notation|infix|infixl|infixr|prefix|postfix)\b')

LEAN_PAUSED_PARTIAL_MODELS = set()
LEAN_SOUNDNESS_PATTERNS = (
    ('sorry', re.compile(r'\bsorry\b')),
    ('admit', re.compile(r'\badmit\b')),
    ('axiom', re.compile(r'(?:^|(?<=\s))axiom\b')),
    ('native_decide', re.compile(r'\bnative_decide\b|\bdecide\b[^\n]*\+native\b')),
    ('unsafe', re.compile(r'\bunsafe\b')),
    ('extern', re.compile(r'(?:@|\battribute\s+)\[[^\]]*\bextern\b')),
    ('implemented_by', re.compile(r'(?:@|\battribute\s+)\[[^\]]*\bimplemented_by\b')),
)
LEAN_SOUNDNESS_ANY_RE = re.compile(
    r'(?:\b(?:sorry|admit|axiom|native_decide|unsafe|extern|implemented_by|partial)\b|\+native\b)'
)
LEAN_PARTIAL_DEF_RE = re.compile(
    r'\bpartial\s+(?:(?:private|protected|noncomputable|unsafe|scoped|local)\s+)*(?:def|instance)\b'
)


def scan_lean_soundness(rel_path, fpath, lean_dir, clean, allow_partial=False):
    is_main = os.path.dirname(fpath) == lean_dir and os.path.basename(fpath).endswith('Main.lean')
    if not LEAN_SOUNDNESS_ANY_RE.search(clean):
        return []
    active = [(k, p) for k, p in LEAN_SOUNDNESS_PATTERNS if p.search(clean)]
    check_partial = not is_main and not allow_partial and bool(LEAN_PARTIAL_DEF_RE.search(clean))
    if not active and not check_partial:
        return []
    findings = []
    for lineno, ln in enumerate(clean.splitlines(), 1):
        st = ln.strip()
        if not st:
            continue
        for kind, pat in active:
            if pat.search(ln):
                findings.append({
                    'file': rel_path,
                    'line': lineno,
                    'kind': kind,
                    'detail': st[:120],
                })
        if check_partial and LEAN_PARTIAL_DEF_RE.search(ln):
            findings.append({
                'file': rel_path,
                'line': lineno,
                'kind': 'partial_def',
                'detail': st[:120],
            })
    return findings


def split_leading_lean_attrs(ln):
    indent_len = len(ln) - len(ln.lstrip(' \t'))
    indent = ln[:indent_len]
    pos = indent_len
    n = len(ln)
    attrs = []
    while pos + 1 < n and ln[pos] == '@' and ln[pos + 1] == '[':
        depth = 0
        j = pos + 1
        end_j = -1
        while j < n:
            if ln[j] == '[':
                depth += 1
            elif ln[j] == ']':
                depth -= 1
                if depth == 0:
                    end_j = j
                    break
            j += 1
        if end_j < 0:
            attrs.append(ln[pos:].strip())
            return attrs, ''
        attrs.append(ln[pos:end_j + 1].strip())
        pos = end_j + 1
        while pos < n and ln[pos] in ' \t':
            pos += 1
    if pos >= n:
        return attrs, ''
    return attrs, indent + ln[pos:]


def analyze_lean_model(root_dir, model_name):
    model_dir, rel_dir = resolve_target_dir(root_dir, model_name)
    norm_rel = rel_dir.replace('\\', '/')
    allow_partial = norm_rel in LEAN_PAUSED_PARTIAL_MODELS
    lean_dir = os.path.join(model_dir, 'lean')
    if not os.path.isdir(lean_dir):
        if not norm_rel.startswith('lean/') or not os.path.isdir(model_dir):
            return None
        pkg_files = []
        for dirpath, dirnames, fnames in os.walk(model_dir):
            dirnames[:] = [d for d in dirnames if d not in ('.lake', 'build', '.git')]
            for fn in sorted(fnames):
                if fn.endswith('.lean') and fn != 'lakefile.lean':
                    pkg_files.append(os.path.join(dirpath, fn))
        if not pkg_files:
            return None
        lean_soundness = []
        for fpath in sorted(pkg_files):
            rel = os.path.relpath(fpath, root_dir).replace('\\', '/')
            with open(fpath, encoding='utf-8', errors='replace') as f:
                raw = f.read()
            clean = strip_lean_comments(raw)
            lean_soundness.extend(
                scan_lean_soundness(rel, fpath, model_dir, clean, allow_partial=allow_partial)
            )
        lean_soundness.sort(key=lambda x: (x['file'], x['line'], x['kind']))
        return {
            'model': model_name,
            'lean_files': len(pkg_files),
            'lean_decls': 0,
            'dead_lean_defs': [],
            'lean_soundness': lean_soundness,
        }
    lean_files = []
    for dirpath, dirnames, fnames in os.walk(lean_dir):
        dirnames[:] = [d for d in dirnames if d not in ('.lake', 'build', '.git')]
        for fn in sorted(fnames):
            if fn.endswith('.lean') and fn != 'lakefile.lean':
                lean_files.append(os.path.join(dirpath, fn))
    if not lean_files:
        return None

    decls = []
    root_bodies = []
    lean_soundness = []

    for fpath in sorted(lean_files):
        rel = os.path.relpath(fpath, root_dir)
        with open(fpath, encoding='utf-8', errors='replace') as f:
            raw = f.read()
        clean = strip_lean_comments(raw)
        lean_soundness.extend(
            scan_lean_soundness(rel.replace('\\', '/'), fpath, lean_dir, clean, allow_partial=allow_partial)
        )
        lines = clean.splitlines()
        ns_stack = []
        pending_attrs = []
        file_decls = []

        for idx, ln in enumerate(lines):
            st = ln.strip()
            if not st:
                continue
            c0 = st[0]
            if c0 == 'n' and (m_ns := LEAN_NS_RE.match(st)):
                ns_stack.append(('ns', m_ns.group(1)))
                continue
            if c0 == 's' and (m_sec := LEAN_SEC_RE.match(st)):
                ns_stack.append(('sec', m_sec.group(1) or ''))
                continue
            if c0 == 'e' and LEAN_END_RE.match(st):
                if ns_stack:
                    ns_stack.pop()
                continue
            if c0 == '@' and st.startswith('@['):
                inline_attrs, rest_ln = split_leading_lean_attrs(ln)
                pending_attrs.extend(inline_attrs)
                if not rest_ln.strip():
                    continue
                ln = rest_ln
                st = ln.strip()
                c0 = st[0]
            if c0 in '#ramseinp' and LEAN_CMD_RE.match(ln):
                file_decls.append({
                    'kind': 'cmd',
                    'name': None,
                    'full_name': None,
                    'line': idx + 1,
                    'start_idx': idx,
                    'attrs': pending_attrs,
                    'file': rel,
                    'is_root': True,
                })
                pending_attrs = []
                continue
            m_d = LEAN_DECL_RE.match(ln) if ln[0] not in ' \t' else None
            if m_d:
                kw = m_d.group('kw')
                nm = m_d.group('name')
                if nm in (':', ':=', 'where', '(', '{', '['):
                    nm = None
                ns_prefix = '.'.join(v for k, v in ns_stack if k == 'ns' and v)
                full_nm = f'{ns_prefix}.{nm}' if (ns_prefix and nm) else nm
                attrs_str = ' '.join(pending_attrs)
                is_export = 'export' in attrs_str
                is_simp_or_ext = bool(LEAN_SIMP_EXT_RE.search(attrs_str))
                is_root = (
                    is_export
                    or is_simp_or_ext
                    or kw in ('theorem', 'lemma', 'example', 'instance', 'axiom', 'class')
                    or nm == 'main'
                    or (full_nm is not None and full_nm.endswith('.main'))
                )
                file_decls.append({
                    'kind': kw,
                    'name': nm,
                    'full_name': full_nm,
                    'line': idx + 1,
                    'start_idx': idx,
                    'attrs': pending_attrs,
                    'file': rel,
                    'is_root': is_root,
                    'is_export': is_export,
                })
                pending_attrs = []
            elif not st.startswith(('open ', 'import ', 'universe ', 'variable ', 'set_option ', 'mutual', 'deriving ')):
                if len(ln) - len(ln.lstrip()) == 0:
                    pending_attrs = []

        for idx_d, d in enumerate(file_decls):
            end_l = file_decls[idx_d + 1]['start_idx'] if idx_d + 1 < len(file_decls) else len(lines)
            body_lines = lines[d['start_idx']:end_l]
            d['body'] = '\n'.join(body_lines)
            if d['kind'] == 'cmd':
                root_bodies.append(d['body'])
            else:
                decls.append(d)

    ext_tokens = set()
    link_dir = os.path.join(model_dir, 'link')
    if os.path.isdir(link_dir):
        for dp, _, fns in os.walk(link_dir):
            for fn in fns:
                if fn.endswith(('.cpp', '.h', '.c', '.py', '.sh')):
                    with open(os.path.join(dp, fn), encoding='utf-8', errors='replace') as f:
                        txt = f.read()
                    ext_tokens.update(re.findall(r'\b[A-Za-z_][A-Za-z0-9_]*\b', txt))

    by_key = collections.defaultdict(list)
    for idx_d, d in enumerate(decls):
        nm = d['name']
        if not nm:
            continue
        keys = {nm}
        if d['full_name']:
            keys.add(d['full_name'])
        if '.' in nm:
            keys.add(nm.split('.')[-1])
        for k in keys:
            by_key[k].append(idx_d)
        if d['kind'] in ('structure', 'inductive'):
            for m_ctor in LEAN_CTOR_RE.finditer(d['body']):
                by_key[m_ctor.group(1)].append(idx_d)
                by_key[f"{nm}.{m_ctor.group(1)}"].append(idx_d)

    def body_tokens(text):
        toks = set(LEAN_BODY_TOK_RE.findall(text))
        out = set()
        for t in toks:
            out.add(t)
            if '.' in t:
                parts = t.split('.')
                out.add(parts[0])
                out.add(parts[-1])
                for k in range(1, len(parts)):
                    out.add('.'.join(parts[k:]))
                    out.add('.'.join(parts[:k]))
        return out

    reachable = set()
    q = collections.deque()

    for idx_d, d in enumerate(decls):
        if d['is_root'] or (d['name'] and d['name'] in ext_tokens):
            reachable.add(idx_d)
            q.append(idx_d)

    for rb in root_bodies:
        for tok in body_tokens(rb):
            for tidx in by_key.get(tok, ()):
                if tidx not in reachable:
                    reachable.add(tidx)
                    q.append(tidx)

    while q:
        cur = q.popleft()
        d = decls[cur]
        sig_and_rest = d['body']
        nm = d['name']
        if nm:
            m_hd = LEAN_DECL_HEAD_RE.match(sig_and_rest)
            if m_hd and m_hd.group(1) == nm and (nm[-1].isalnum() or nm[-1] == '_'):
                sig_and_rest = sig_and_rest[m_hd.end():]
        for tok in body_tokens(sig_and_rest):
            for tidx in by_key.get(tok, ()):
                if tidx not in reachable:
                    reachable.add(tidx)
                    q.append(tidx)

    dead_defs = []
    for idx_d, d in enumerate(decls):
        if idx_d in reachable:
            continue
        if d['kind'] in ('def', 'abbrev') and d['name']:
            dead_defs.append({
                'file': d['file'],
                'kind': d['kind'],
                'name': d['full_name'] or d['name'],
                'line': d['line'],
            })

    lean_soundness.sort(key=lambda x: (x['file'], x['line'], x['kind']))

    return {
        'model': model_name,
        'lean_files': len(lean_files),
        'lean_decls': len(decls),
        'dead_lean_defs': dead_defs,
        'lean_soundness': lean_soundness,
    }


HARNESS_CHECK_FN_RE = re.compile(
    r'(?:'
    r'boundary_?checks?'
    r'|self_?tests?'
    r'|unit_?(?:checks?|tests?)'
    r'|^run_?[a-z0-9_]*(?:checks?|tests?)$'
    r')',
    re.I,
)

BOOST_STRICT_RE = re.compile(
    r'(?<![A-Za-z0-9_])('
    r'BOOST_REQUIRE(?:_[A-Z0-9_]+)?'
    r'|BOOST_CHECK_[A-Z0-9_]+'
    r'|BOOST_TEST(?:_[A-Z0-9_]+)?'
    r'|BOOST_ERROR'
    r'|BOOST_FAIL'
    r')\s*\('
)

BOOST_PLAIN_CHECK_RE = re.compile(r'(?<![A-Za-z0-9_])(BOOST_CHECK)\s*\(')

BOOST_TRIVIAL_ARG_RE = re.compile(
    r'^(?:true|1|[A-Za-z_][A-Za-z0-9_]*\s*(?:>\s*0|>=\s*1))$'
)

BOOST_CONFIG_MACRO_RE = re.compile(
    r'^\s*#\s*(?:define|undef)\s+BOOST_TEST_(?:MODULE|MAIN|NO_MAIN|DYN_LINK|ALTERNATIVE_INIT_API|DISABLE_ALT_STACK|NO_LIB)\b'
)

CPP_CTRL_WORDS = {
    'if', 'for', 'while', 'switch', 'catch', 'else', 'do', 'try', 'return',
    'sizeof', 'alignof', 'decltype', 'static_assert', 'LOCK', 'LOCK2',
    'WITH_LOCK', 'EXCLUSIVE_LOCKS_REQUIRED', 'LOCKS_EXCLUDED',
    'BOOST_AUTO_TEST_SUITE', 'BOOST_FIXTURE_TEST_SUITE',
}


strip_cpp_code = dep_graph.strip_cpp_code
blank_cpp_preproc = dep_graph.blank_cpp_preproc
find_matching_delim = dep_graph.find_matching_delim
skip_ctor_init_list = dep_graph.skip_ctor_init_list


CPP_BRACE_RE = re.compile(r'[{}]')


def extract_cpp_functions(clean):
    code = blank_cpp_preproc(clean)
    funcs = []
    i = 0
    scope_stack = []
    while True:
        mb = CPP_BRACE_RE.search(code, i)
        if mb is None:
            break
        i = mb.start()
        c = mb.group(0)
        if c == '{':
            j = i - 1
            while j >= 0 and code[j].isspace():
                j -= 1
            k = j
            pdepth = 0
            while k >= 0:
                ch = code[k]
                if ch == ')':
                    pdepth += 1
                elif ch == '(':
                    if pdepth > 0:
                        pdepth -= 1
                    else:
                        break
                elif pdepth == 0 and ch in ';{}':
                    break
                k -= 1
            hdr = code[k + 1:j + 1].strip()
            end_i = find_matching_delim(code, i, '{', '}')
            if end_i < 0:
                break
            if re.search(r'\b(?:namespace|extern)\b', hdr) and '(' not in hdr:
                scope_stack.append(('ns', ''))
                i += 1
                continue
            if re.search(r'\b(?:struct|class|union|enum)\b', hdr) and '(' not in hdr:
                m_tn = re.search(r'\b(?:struct|class)\s+(?:final\s+)?([A-Za-z_][A-Za-z0-9_]*)', hdr)
                scope_stack.append(('type', m_tn.group(1) if m_tn else ''))
                i += 1
                continue
            m_test = re.match(r'^(?:BOOST_AUTO_TEST_CASE|BOOST_FIXTURE_TEST_CASE)\s*\(\s*([A-Za-z_][A-Za-z0-9_]*)', hdr)
            if m_test:
                ln = code.count('\n', 0, k + 1) + 1
                funcs.append((m_test.group(1), ln, i, end_i, False))
                i = end_i + 1
                continue
            p_rel = hdr.find('(')
            if p_rel > 0 and '=' not in hdr[:p_rel]:
                pre = hdr[:p_rel].strip()
                m_nm = re.search(r'([~A-Za-z_][A-Za-z0-9_]*)\s*$', pre)
                if m_nm and m_nm.group(1) not in CPP_CTRL_WORDS:
                    nm = m_nm.group(1)
                    hdr_start = code.find(hdr, k + 1)
                    p_abs = hdr_start + p_rel
                    p_close = find_matching_delim(code, p_abs, '(', ')')
                    if p_close > 0:
                        after_params = code[p_close + 1:i]
                        colon_m = re.search(r'(?<!:):(?!:)', after_params)
                        body_start = i
                        if colon_m:
                            body_start = skip_ctor_init_list(code, p_close + 1 + colon_m.end())
                            if body_start < 0:
                                i = end_i + 1
                                continue
                            end_i = find_matching_delim(code, body_start, '{', '}')
                            if end_i < 0:
                                break
                        cur_type = next((v for sk, v in reversed(scope_stack) if sk == 'type'), '')
                        is_ool_ctor = bool(re.search(r'\b([A-Za-z_][A-Za-z0-9_]*)\s*::\s*\1\s*$', pre))
                        is_ctor = (nm == cur_type and cur_type != '') or nm.startswith('~') or is_ool_ctor
                        ln = code.count('\n', 0, p_abs) + 1
                        funcs.append((nm, ln, body_start, end_i, is_ctor))
                        i = end_i + 1
                        continue
            i = end_i + 1
            continue
        if c == '}':
            if scope_stack:
                scope_stack.pop()
            i += 1
            continue
    return funcs


def is_unreachable_assert_arg(arg):
    norm = ' '.join(arg.split())
    if norm in ('false', '0', '!true'):
        return True
    if re.match(r'^(?:false|0)\s*&&\s*"(?:[^"\\]|\\.)*"$', norm):
        return True
    return False


def analyze_link_harness_model(root_dir, model_name):
    model_dir, _ = resolve_target_dir(root_dir, model_name)
    link_dir = os.path.join(model_dir, 'link')
    if not os.path.isdir(link_dir):
        return None
    cpp_files = []
    for dirpath, dirnames, fnames in os.walk(link_dir):
        dirnames[:] = [d for d in sorted(dirnames) if d not in ('build', '.git', '.lake')]
        for fn in sorted(fnames):
            if fn.startswith('fuzz_'):
                continue
            if fn.endswith(('.c', '.cc', '.cpp')):
                cpp_files.append(os.path.join(dirpath, fn))
    if not cpp_files:
        return None

    findings = []
    for fpath in cpp_files:
        rel = os.path.relpath(fpath, root_dir)
        with open(fpath, encoding='utf-8', errors='replace') as f:
            raw = f.read()
        clean = strip_cpp_code(raw)
        has_boost_case = bool(re.search(r'\bBOOST_(?:AUTO|FIXTURE)_TEST_CASE\s*\(', clean))

        raw_lines = raw.splitlines()
        clean_lines = clean.splitlines()
        plain_boost_hits = []
        for idx, cln in enumerate(clean_lines):
            rln = raw_lines[idx] if idx < len(raw_lines) else ''
            if BOOST_CONFIG_MACRO_RE.match(rln) or re.match(r'^\s*#\s*include\b', rln):
                continue
            for m in BOOST_STRICT_RE.finditer(cln):
                findings.append({
                    'file': rel,
                    'line': idx + 1,
                    'name': m.group(1),
                    'kind': 'boost_check',
                })
            for m in BOOST_PLAIN_CHECK_RE.finditer(cln):
                rp = find_matching_delim(cln, m.end() - 1, '(', ')')
                arg = ' '.join(rln[m.end():rp].split()) if rp > 0 else ''
                plain_boost_hits.append((idx + 1, m.group(1), arg))

        if len(plain_boost_hits) >= 2:
            for ln, nm, _ in plain_boost_hits:
                findings.append({
                    'file': rel,
                    'line': ln,
                    'name': nm,
                    'kind': 'boost_check',
                })
        elif len(plain_boost_hits) == 1:
            ln, nm, arg = plain_boost_hits[0]
            if not (has_boost_case and BOOST_TRIVIAL_ARG_RE.match(arg)):
                findings.append({
                    'file': rel,
                    'line': ln,
                    'name': nm,
                    'kind': 'boost_check',
                })

        funcs = extract_cpp_functions(clean)
        flagged_lines = set()
        for nm, ln, bstart, bend, is_ctor in funcs:
            body_clean = clean[bstart:bend + 1]
            body_raw = raw[bstart:bend + 1]
            non_unreach = []
            for m in re.finditer(r'(?<![A-Za-z0-9_])assert\s*\(', body_clean):
                rp = find_matching_delim(body_clean, m.end() - 1, '(', ')')
                arg = ' '.join(body_raw[m.end():rp].split()) if rp > 0 else ''
                if not is_unreachable_assert_arg(arg):
                    non_unreach.append(arg)
            total_a = len(non_unreach)
            dist_a = len(set(non_unreach))
            if HARNESS_CHECK_FN_RE.search(nm):
                flagged_lines.add((nm, ln))
                findings.append({
                    'file': rel,
                    'line': ln,
                    'name': nm,
                    'kind': 'boundary_check_fn',
                    'asserts': total_a,
                })
            elif not is_ctor and (dist_a >= 3 or total_a >= 4):
                flagged_lines.add((nm, ln))
                findings.append({
                    'file': rel,
                    'line': ln,
                    'name': nm,
                    'kind': 'assert_block',
                    'asserts': total_a,
                    'distinct_asserts': dist_a,
                })

        for m in re.finditer(r'\b([A-Za-z_][A-Za-z0-9_]*)\s*=\s*\[', clean):
            nm = m.group(1)
            if HARNESS_CHECK_FN_RE.search(nm):
                ln = clean.count('\n', 0, m.start(1)) + 1
                if (nm, ln) not in flagged_lines:
                    findings.append({
                        'file': rel,
                        'line': ln,
                        'name': nm,
                        'kind': 'boundary_check_fn',
                        'asserts': 0,
                    })

    findings.sort(key=lambda x: (x['file'], x['line'], x['name']))
    return {
        'model': model_name,
        'harness_files': len(cpp_files),
        'harness_unit_tests': findings,
    }


def analyze_scope_backing(root_dir, model_name, cpp_idx_cache=None):
    model_dir, rel_dir = resolve_target_dir(root_dir, model_name)
    scope_txt = os.path.join(model_dir, 'scope.txt')
    errors = []
    if os.path.isfile(scope_txt):
        errors.append({
            'file': os.path.join(rel_dir, 'scope.txt').replace('\\', '/'),
            'line': 1,
            'detail': 'leftover `scope.txt` file (canonical filename is `scope`)',
        })
    scope_path = os.path.join(model_dir, 'scope')
    if not os.path.isfile(scope_path):
        return errors
    has_link_match = any(
        kind == 'link' and expect == 'match'
        for _, _, kind, expect, _, _ in repo.iter_configs_txt(model_dir, errors='replace')
    )
    norm_rel = rel_dir.replace('\\', '/')
    has_lean = os.path.isdir(os.path.join(model_dir, 'lean')) or norm_rel.startswith('lean/')
    bitcoin_src = os.environ.get('BITCOIN_SRC', '')
    if not bitcoin_src and os.environ.get('BITCOIN_CORE'):
        bitcoin_src = os.path.join(os.environ['BITCOIN_CORE'], 'src')
    check_src = bool(bitcoin_src and os.path.isdir(bitcoin_src))
    if cpp_idx_cache is None:
        cpp_idx_cache = {}
    rel_scope = os.path.join(rel_dir, 'scope')

    def get_cpp_entries(norm_file):
        if norm_file not in cpp_idx_cache:
            fpath = os.path.join(bitcoin_src, norm_file)
            cpp_idx_cache[norm_file] = dep_graph.index_cpp_symbols(fpath) if os.path.isfile(fpath) else None
        return cpp_idx_cache[norm_file]

    for lineno, kind, raw_file, syms, line in repo.iter_scope_rows(scope_path, errors='replace'):
        if kind is None:
            errors.append({
                'file': rel_scope,
                'line': lineno,
                'detail': f'malformed scope entry: {line}',
            })
            continue
        rel_file = dep_graph.normalize_src_path(raw_file)
        if kind == 'linked' and not has_link_match:
            errors.append({
                'file': rel_scope,
                'line': lineno,
                'detail': f'{kind} scope `{rel_file}` has no `link match` row in `{rel_dir}/link/configs.txt`',
            })
        if kind == 'proved' and not (has_lean or has_link_match):
            errors.append({
                'file': rel_scope,
                'line': lineno,
                'detail': f'proved scope `{rel_file}` has no `lean/` or `link match` backing',
            })
        if check_src:
            entries = get_cpp_entries(rel_file)
            if entries is None:
                errors.append({
                    'file': rel_scope,
                    'line': lineno,
                    'detail': f'scope file `{rel_file}` not found in BITCOIN_SRC',
                })
            elif syms:
                for sym in syms:
                    if sym == '*':
                        continue
                    if not dep_graph.cpp_file_has_symbol(entries, sym):
                        hint = ''
                        ext = os.path.splitext(rel_file)[1].lower()
                        if ext in ('.cpp', '.cc', '.cxx', '.c'):
                            h_rel = os.path.splitext(rel_file)[0] + '.h'
                            h_entries = get_cpp_entries(h_rel)
                            if h_entries is not None and dep_graph.cpp_file_has_symbol(h_entries, sym):
                                hint = f' (defined in `{h_rel}`)'
                        errors.append({
                            'file': rel_scope,
                            'line': lineno,
                            'detail': f'scope symbol `{sym}` not found in `{rel_file}`{hint}',
                        })
    return errors


PROVED_OP_WORDS = {
    '+': ('add',),
    '-': ('sub', 'neg'),
    '*': ('mul',),
    '/': ('div',),
    '%': ('mod',),
    '|': ('or',),
    '&': ('and',),
    '^': ('xor',),
    '~': ('not', 'complement'),
    '!': ('not',),
    '<<': ('shl', 'ser'),
    '>>': ('shr', 'unser'),
    '+=': ('addAssign', 'add'),
    '-=': ('subAssign', 'sub'),
    '*=': ('mulAssign', 'mul'),
    '/=': ('divAssign', 'div'),
    '|=': ('orAssign', 'or'),
    '&=': ('andAssign', 'and'),
    '^=': ('xorAssign', 'xor'),
    '<<=': ('shlAssign', 'shl'),
    '>>=': ('shrAssign', 'shr'),
    '==': ('beq', 'eq'),
    '!=': ('bne', 'ne'),
    '<': ('lt',),
    '<=': ('le',),
    '>': ('gt',),
    '>=': ('ge',),
    '<=>': ('cmp', 'compare'),
    '=': ('assign', 'copy'),
    '()': ('call', 'apply', 'hash'),
    '[]': ('get', 'index'),
}
PROVED_CTOR_WORDS = ('init', 'new', 'mk', 'make', 'create', 'construct', 'build', 'decode')
PROVED_C_PREFIXES = ('secp256k1_',)
LEAN_THEOREM_KINDS = ('theorem', 'lemma')
LEAN_PROVED_DEF_KINDS = ('def', 'abbrev', 'structure', 'inductive', 'opaque', 'instance', 'class')
TLA_THEOREM_RE = re.compile(r'^\s*(?:THEOREM|LEMMA|PROPOSITION|COROLLARY)\b')
TLA_PROVED_DEF_RE = re.compile(r'^(?:LOCAL\s+)?([A-Za-z_][A-Za-z0-9_]*)\s*(?:\([^)]*\)|\[[^\]]*\])?\s*==')


def proved_key(name):
    return name.replace('_', '').replace("'", '').lower()


def proved_symbol_parts(sym):
    comps = [c for c in dep_graph.strip_template_args(sym).split('::') if c]
    if not comps:
        return None, None, []
    last = comps[-1]
    cls = comps[-2] if len(comps) >= 2 else None
    if last.startswith('operator') and not is_ident_word(last):
        op = last[len('operator'):].strip()
        return 'op', cls, list(PROVED_OP_WORDS.get(op, ()))
    if cls and last.lstrip('~') == cls:
        return 'ctor', cls, list(PROVED_CTOR_WORDS)
    bases = [last]
    for pfx in PROVED_C_PREFIXES:
        if last.startswith(pfx) and len(last) > len(pfx):
            bases.append(last[len(pfx):])
    for b in list(bases):
        toks = b.split('_')
        if 'impl' in toks:
            bases.append('_'.join(t for t in toks if t != 'impl'))
    return 'fn', cls, bases


def proved_class_related(cls, comp):
    a = proved_key(cls)
    b = proved_key(comp)
    if not a or not b:
        return False
    if a == b:
        return True
    for x, y in ((a, b), (b, a)):
        if len(x) > 1 and x[0] == 'c' and x[1:] == y:
            return True
        if len(y) >= 4 and x.startswith(y):
            return True
    return False


def is_ident_word(s):
    return bool(re.fullmatch(r'[A-Za-z_][A-Za-z0-9_]*', s))


def lean_package_dirs(lean_dir):
    out = []
    seen = set()
    stack = [os.path.realpath(lean_dir)]
    while stack:
        d = stack.pop()
        if d in seen or not os.path.isdir(d):
            continue
        seen.add(d)
        out.append(d)
        for fn in ('lakefile.toml', 'lakefile.lean'):
            lf = os.path.join(d, fn)
            if os.path.isfile(lf):
                try:
                    reqs = dep_graph.parse_lakefile(lf)
                except (OSError, ValueError):
                    reqs = []
                for _, rp in reqs:
                    stack.append(os.path.realpath(os.path.join(d, rp)))
    return out


def collect_lean_proved_decls(lean_dir):
    decls = []
    for pkg in lean_package_dirs(lean_dir):
        for dirpath, dirnames, fnames in os.walk(pkg):
            dirnames[:] = sorted(d for d in dirnames if d not in ('.lake', 'build', '.git'))
            for fn in sorted(fnames):
                if not fn.endswith('.lean') or fn == 'lakefile.lean':
                    continue
                fpath = os.path.join(dirpath, fn)
                is_cost = 'Cost' in os.path.relpath(fpath, pkg)
                with open(fpath, encoding='utf-8', errors='replace') as f:
                    clean = strip_lean_comments(f.read())
                ns_stack = []
                cur = None
                for ln in clean.splitlines():
                    st = ln.strip()
                    if not st:
                        if cur is not None:
                            cur['body'].append(ln)
                        continue
                    if ln[0] not in ' \t':
                        if (m_ns := LEAN_NS_RE.match(st)):
                            ns_stack.append(('ns', m_ns.group(1)))
                            cur = None
                            continue
                        if (m_sec := LEAN_SEC_RE.match(st)):
                            ns_stack.append(('sec', m_sec.group(1) or ''))
                            cur = None
                            continue
                        if LEAN_END_RE.match(st):
                            if ns_stack:
                                ns_stack.pop()
                            cur = None
                            continue
                        rest = ln
                        if st.startswith('@['):
                            _, rest = split_leading_lean_attrs(ln)
                        m_d = LEAN_DECL_RE.match(rest) if rest else None
                        if m_d:
                            nm = m_d.group('name')
                            if nm in (':', ':=', 'where', '(', '{', '['):
                                nm = None
                            ns_prefix = '.'.join(v for k, v in ns_stack if k == 'ns' and v)
                            cur = {
                                'kind': m_d.group('kw'),
                                'name': nm,
                                'full_name': f'{ns_prefix}.{nm}' if (ns_prefix and nm) else nm,
                                'body': [rest[m_d.end():]],
                                'cost': is_cost,
                            }
                            decls.append(cur)
                            continue
                        if not st.startswith('@['):
                            cur = None
                        continue
                    if cur is not None:
                        cur['body'].append(ln)
    for d in decls:
        d['body'] = '\n'.join(d['body'])
    return decls


def lean_ref_tokens(text):
    out = set()
    for t in set(LEAN_BODY_TOK_RE.findall(text)):
        parts = [p for p in t.split('.') if p]
        for i in range(len(parts)):
            for j in range(i + 1, len(parts) + 1):
                out.add('.'.join(parts[i:j]))
    return out


def proved_decl_parts(full_name):
    parts = full_name.split('.')
    if '_root_' in parts:
        parts = parts[len(parts) - parts[::-1].index('_root_'):]
    return [p for p in parts if p]


def lean_theorem_statement(body):
    n = len(body)
    depth = 0
    seen_colon = False
    pending_let = 0
    i = 0
    while i < n:
        ch = body[i]
        if ch in '([{':
            depth += 1
            i += 1
            continue
        if ch in ')]}' and depth > 0:
            depth -= 1
            i += 1
            continue
        if depth == 0:
            if not seen_colon:
                if ch == ':' and (i + 1 >= n or body[i + 1] != '='):
                    seen_colon = True
                    i += 1
                    continue
            else:
                if body[i:i + 2] == ':=':
                    if pending_let > 0:
                        pending_let -= 1
                        i += 2
                        continue
                    return body[:i]
                if (
                    body[i:i + 3] == 'let'
                    and (i == 0 or not (body[i - 1].isalnum() or body[i - 1] == '_'))
                    and (i + 3 >= n or not (body[i + 3].isalnum() or body[i + 3] == '_'))
                ):
                    pending_let += 1
                    i += 3
                    continue
                if ch == '|':
                    j = i - 1
                    while j >= 0 and body[j] in ' \t':
                        j -= 1
                    if j < 0 or body[j] == '\n':
                        return body[:i]
        i += 1
    return body


def _lean_decl_in_tokens(d, tokens):
    parts = d.get('parts') or proved_decl_parts(d['full_name'])
    return any('.'.join(parts[k:]) in tokens for k in range(len(parts)))


def lean_proved_index(decls):
    defs = collections.defaultdict(list)
    non_type_defs = []
    for d in decls:
        if d['kind'] not in LEAN_PROVED_DEF_KINDS or not d['name']:
            continue
        d['parts'] = proved_decl_parts(d['full_name'])
        parts = d['parts']
        for k in range(len(parts)):
            defs[proved_key(''.join(parts[k:]))].append(d)
        if d['kind'] not in ('structure', 'inductive', 'class'):
            non_type_defs.append(d)
    stmt_refs = set()
    body_refs = set()
    for d in decls:
        if d['kind'] in LEAN_THEOREM_KINDS and not d.get('cost'):
            stmt_refs |= lean_ref_tokens(lean_theorem_statement(d['body']))
            body_refs |= lean_ref_tokens(d['body'])
    reachable = set(stmt_refs)
    visited = set()
    changed = True
    while changed:
        changed = False
        for idx, d in enumerate(non_type_defs):
            if idx in visited:
                continue
            if _lean_decl_in_tokens(d, reachable):
                visited.add(idx)
                reachable |= lean_ref_tokens(d['body'])
                changed = True
    return defs, (stmt_refs, body_refs & reachable)


def lean_decl_referenced(d, referenced):
    if isinstance(referenced, tuple):
        stmt_refs, callee_body_refs = referenced
        if _lean_decl_in_tokens(d, stmt_refs):
            return True
        if d.get('kind') in ('structure', 'inductive', 'class'):
            return False
        return _lean_decl_in_tokens(d, callee_body_refs)
    return _lean_decl_in_tokens(d, referenced)


def tla_proved_index(model_dir):
    specs = os.path.join(model_dir, 'specs')
    defs = collections.defaultdict(list)
    referenced = set()
    if not os.path.isdir(specs):
        return defs, referenced
    for dirpath, dirnames, fnames in os.walk(specs):
        dirnames.sort()
        for fn in sorted(fnames):
            if not fn.endswith('.tla'):
                continue
            with open(os.path.join(dirpath, fn), encoding='utf-8', errors='replace') as f:
                clean = strip_tla_comments(f.read())
            _, kept = extract_module_body(clean)
            lines = [ln for _, ln in kept]
            in_thm = False
            for ln in lines:
                if TLA_THEOREM_RE.match(ln):
                    in_thm = True
                elif ln[:1] not in ('', ' ', '\t'):
                    in_thm = False
                m_def = TLA_PROVED_DEF_RE.match(ln)
                if m_def and not in_thm:
                    defs[proved_key(m_def.group(1))].append({'name': m_def.group(1), 'full_name': m_def.group(1)})
                if in_thm:
                    referenced.update(re.findall(r'[A-Za-z_][A-Za-z0-9_]*', ln))
    return defs, referenced


def resolve_proved_symbol(sym, defs, referenced, scope_classes=(), class_alias=None):
    kind, cls, names = proved_symbol_parts(sym)
    if kind is None:
        return 'no_def', []
    comps = [c for c in dep_graph.strip_template_args(sym).split('::') if c]
    quals = [''.join(comps[k:-1]) for k in range(len(comps) - 1)]
    types = {
        '.'.join(d.get('parts', [d['full_name']]))
        for ds in defs.values() for d in ds if d.get('kind') in ('structure', 'inductive', 'class')
    }

    def lookup(key, pred=None):
        return [d for d in defs.get(proved_key(key), ()) if pred is None or pred(d)]

    def in_cls(d):
        return bool(cls) and any(proved_class_related(cls, c) for c in d.get('parts', [d['full_name']])[:-1])

    def is_fn(d):
        return d.get('kind') not in ('structure', 'inductive', 'class')

    others = [c for c in scope_classes if c != cls]

    mirrored = bool(cls) and not cls[:1].islower() and any(in_cls(d) for ds in defs.values() for d in ds)

    def foreign_ok(d):
        if not cls or cls[:1].islower() or in_cls(d):
            return True
        if mirrored:
            return False
        return not any(proved_class_related(o, c) for o in others for c in d.get('parts', [d['full_name']])[:-1])

    def free(d):
        parts = d.get('parts', [d['full_name']])
        return len(parts) < 2 or '.'.join(parts[:-1]) not in types or in_cls(d)

    tiers = []
    tiers.append([d for q in quals for n in names for d in lookup(q + n)])
    if kind == 'ctor':
        tiers.append([d for n in names for d in lookup(n + cls)] + lookup(cls, lambda d: is_fn(d) and d['full_name'].split('.')[-1] in (cls, cls[:1].lower() + cls[1:])))
        tiers.append([d for n in names for d in lookup(n, in_cls)])
        aliases = sorted((class_alias or {}).get(cls, ()))
        tiers.append([d for a in aliases for n in names for d in lookup(a + n) + lookup(n + a)])
    else:
        if cls:
            tiers.append([d for n in names for d in lookup(n, in_cls)])
        tiers.append([d for n in names for d in lookup(n, free)])
        tiers.append([d for n in names for d in lookup(n, foreign_ok)])
        if kind == 'fn' and not cls:
            tiers.append([d for n in names for d in lookup(n + '_impl')])
            sfx = []
            for n in names:
                toks = n.split('_')
                if len(toks) > 2:
                    sfx.append('_'.join(toks[1:]))
            tiers.append([d for n in sfx for d in lookup(n)])
    found = []
    for tier in tiers:
        for d in tier:
            if d not in found:
                found.append(d)
        if found:
            break
    if not found:
        return 'no_def', []
    names_out = sorted({d['full_name'] for d in found})
    if any(lean_decl_referenced(d, referenced) for d in found):
        return 'ok', names_out
    return 'no_theorem', names_out


def analyze_proved_scope(root_dir, model_name):
    model_dir, rel_dir = resolve_target_dir(root_dir, model_name)
    scope_path = os.path.join(model_dir, 'scope')
    if not os.path.isfile(scope_path):
        return []
    entries = []
    scope_classes = set()
    for lineno, kind, raw_file, syms, _ in repo.iter_scope_rows(scope_path, errors='replace'):
        if kind == 'proved' and syms:
            entries.append((lineno, raw_file, syms))
        for sym in syms:
            comps = [c for c in dep_graph.strip_template_args(sym).split('::') if c]
            if len(comps) >= 2:
                scope_classes.add(comps[-2])
    if not entries:
        return []
    lean_dir = os.path.join(model_dir, 'lean')
    if not os.path.isdir(lean_dir) and rel_dir.replace('\\', '/').startswith('lean/'):
        lean_dir = model_dir
    if os.path.isdir(lean_dir):
        defs, referenced = lean_proved_index(collect_lean_proved_decls(lean_dir))
    else:
        defs, referenced = tla_proved_index(model_dir)
    rel_scope = os.path.join(rel_dir, 'scope')
    classes = sorted(scope_classes)
    class_alias = collections.defaultdict(set)
    for _, _, syms in entries:
        for sym in syms:
            kind, cls, _ = proved_symbol_parts(sym)
            if kind != 'fn' or not cls:
                continue
            status, names = resolve_proved_symbol(sym, defs, referenced, classes)
            if status == 'ok':
                for n in names:
                    parts = proved_decl_parts(n)
                    if len(parts) >= 2:
                        class_alias[cls].add(parts[-2])
    errors = []
    for lineno, cpp_file, syms in entries:
        for sym in syms:
            if sym == '*':
                continue
            status, names = resolve_proved_symbol(sym, defs, referenced, classes, class_alias)
            if status == 'ok':
                continue
            errors.append({
                'file': rel_scope,
                'line': lineno,
                'cpp_file': cpp_file,
                'symbol': sym,
                'kind': status,
                'defs': names,
            })
    return errors


CFG_NAME_RE = re.compile(r'[a-z][a-z0-9]*(_[a-z0-9]+)*')
CFG_KIND_PREFIX_RE = re.compile(r'(check|bug|mutant|link|cal|skip|fix)_')


def _config_name_error(n, model):
    if not CFG_NAME_RE.fullmatch(n):
        return 'not snake_case'
    if len(n) > 24:
        return 'longer than 24'
    if CFG_KIND_PREFIX_RE.match(n):
        return 'kind prefix'
    if n.startswith(model + '_'):
        return 'model prefix'
    return ''


def analyze_config_names(root_dir, model_name, gen_cfgs):
    model_dir, rel_dir = resolve_target_dir(root_dir, model_name)
    rel = os.path.join(rel_dir, 'cfgs.py').replace('\\', '/')
    model = os.path.basename(model_dir)
    errors = []
    for n in sorted(gen_cfgs or []):
        why = _config_name_error(n, model)
        if why:
            errors.append({'file': rel, 'line': 1, 'detail': f'config name `{n}`: {why}'})
    cfgs_py = os.path.join(model_dir, 'cfgs.py')
    if gen_cfgs and os.path.isfile(cfgs_py):
        with open(cfgs_py, encoding='utf-8') as f:
            tree = ast.parse(f.read())
        for node in ast.walk(tree):
            if isinstance(node, ast.Dict):
                keys = collections.Counter(k.value for k in node.keys if isinstance(k, ast.Constant) and k.value in gen_cfgs)
                errors += [{'file': rel, 'line': node.lineno, 'detail': f'config `{k}` defined twice'} for k, c in keys.items() if c > 1]
    return errors


def analyze_link_configs(root_dir, model_name, gen_cfgs=None):
    model_dir, rel_dir = resolve_target_dir(root_dir, model_name)
    link_dir = os.path.join(model_dir, 'link')
    if not os.path.isdir(link_dir):
        return []
    cfgs_txt = os.path.join(link_dir, 'configs.txt')
    has_fuzz_tlac = any(
        fn.startswith('fuzz_tlac') and fn.endswith('.cpp')
        for fn in os.listdir(link_dir)
    )
    has_lean_fuzz = (
        os.path.isfile(os.path.join(link_dir, 'fuzz_build.sh'))
        or os.path.isfile(os.path.join(link_dir, 'fuzz_lean.cpp'))
    )
    rel_ct = os.path.join(rel_dir, 'link', 'configs.txt').replace('\\', '/')
    if not os.path.isfile(cfgs_txt):
        if has_fuzz_tlac or has_lean_fuzz:
            kind = 'fuzz_tlac' if has_fuzz_tlac else 'fuzz_lean'
            return [{
                'file': rel_ct,
                'line': 1,
                'detail': f'{kind} harness in `{rel_dir}/link` has no `configs.txt`',
            }]
        return []

    errors = []
    seen_rows = set()
    link_rows = []
    cal_rows = []
    row_cfgs = set()
    gen_set = set(gen_cfgs) if gen_cfgs is not None else None
    check_cfg_names = (
        not (has_lean_fuzz and not has_fuzz_tlac)
        and gen_set is not None
        and (bool(gen_set) or has_fuzz_tlac or os.path.isfile(os.path.join(model_dir, 'cfgs.py')))
    )

    for lineno, cname, kind, expect, extra, line in repo.iter_configs_txt(model_dir, errors='replace'):
        if cname is None:
            errors.append({
                'file': rel_ct,
                'line': lineno,
                'detail': f'malformed configs.txt row: `{line}`',
            })
            continue
        vars_str = ' '.join(extra)
        if kind not in ('link', 'cal'):
            errors.append({
                'file': rel_ct,
                'line': lineno,
                'detail': f'invalid kind `{kind}` for `{cname}` (expected `link` or `cal`)',
            })
            continue
        if kind == 'link' and expect != 'match':
            errors.append({
                'file': rel_ct,
                'line': lineno,
                'detail': f'`link` row `{cname}` must expect `match`, got `{expect}`',
            })
        elif kind == 'cal' and expect != 'mismatch':
            errors.append({
                'file': rel_ct,
                'line': lineno,
                'detail': f'`cal` row `{cname}` must expect `mismatch`, got `{expect}`',
            })
        rkey = (cname, vars_str)
        if rkey in seen_rows:
            errors.append({
                'file': rel_ct,
                'line': lineno,
                'detail': f'duplicate configs.txt row `{cname}`' + (f' ({vars_str})' if vars_str else ''),
            })
        else:
            seen_rows.add(rkey)
        row_cfgs.add(cname)
        if kind == 'link':
            link_rows.append(cname)
        else:
            cal_rows.append(cname)
        if check_cfg_names:
            if cname not in gen_set:
                errors.append({
                    'file': rel_ct,
                    'line': lineno,
                    'detail': f'config `{cname}` does not match any generated `.cfg` in `{rel_dir}/specs`',
                })
        else:
            why = _config_name_error(cname, os.path.basename(model_dir))
            if why:
                errors.append({
                    'file': rel_ct,
                    'line': lineno,
                    'detail': f'config name `{cname}`: {why}',
                })

    if not link_rows:
        errors.append({
            'file': rel_ct,
            'line': 1,
            'detail': f'`{rel_ct}` has no `link match` rows',
        })
    if (has_fuzz_tlac or has_lean_fuzz) and not cal_rows:
        kind = 'fuzz_tlac' if has_fuzz_tlac else 'fuzz_lean'
        errors.append({
            'file': rel_ct,
            'line': 1,
            'detail': f'{kind} harness `{rel_ct}` has no `cal mismatch` rows',
        })
    tlac_sh = os.path.join(link_dir, 'fuzz_tlac_build.sh')
    if os.path.isfile(tlac_sh):
        rel_tlac = os.path.join(rel_dir, 'link', 'fuzz_tlac_build.sh').replace('\\', '/')
        with open(tlac_sh, encoding='utf-8', errors='replace') as f:
            sh_text = f.read()
        for lineno, raw in enumerate(sh_text.splitlines(), 1):
            m_def = TLAC_DEFAULT_CFG_RE.match(raw)
            if not m_def:
                continue
            def_cfg = m_def.group(1)
            if def_cfg not in row_cfgs and f'{def_cfg}.cfg' not in sh_text:
                errors.append({
                    'file': rel_tlac,
                    'line': lineno,
                    'detail': f'TLAC_DEFAULT_CFG `{def_cfg}` in `{rel_tlac}` is absent from `{rel_ct}`',
                })
    return errors


TLAC_DEFAULT_CFG_RE = re.compile(
    r'^[ \t]*(?:export[ \t]+)?TLAC(?:_BFS)?_DEFAULT_CFG=["\']?([A-Za-z0-9_.-]+)["\']?(?:[ \t]*(?:#.*)?)?$'
)
SH_COMMENT_RE = re.compile(r'"(?:\\.|[^"\\])*"|\'[^\']*\'|(?:^|[ \t;|&(])#[^\n]*')
REALPATH_CMD_RE = re.compile(r'(?<![A-Za-z0-9_./-])realpath(?=[ \t]+|$)')
REALPATH_MISSING_FLAG_RE = re.compile(r'(?:^|[ \t])(?:-[A-Za-z]*m[A-Za-z]*|--canonicalize-missing)(?=[ \t]|$)')


def _sh_cmd_segment(line, start):
    in_sq = in_dq = esc = False
    depth = 0
    for idx in range(start, len(line)):
        ch = line[idx]
        if esc:
            esc = False
        elif ch == '\\' and not in_sq:
            esc = True
        elif ch == "'" and not in_dq:
            in_sq = not in_sq
        elif ch == '"' and not in_sq:
            in_dq = not in_dq
        elif not in_sq and not in_dq:
            if ch == '(':
                depth += 1
            elif ch == ')':
                if depth == 0:
                    return line[start:idx]
                depth -= 1
            elif depth == 0 and ch in ';|&`':
                return line[start:idx]
    return line[start:]


def analyze_fuzz_build_scripts(root_dir, model_name):
    model_dir, rel_dir = resolve_target_dir(root_dir, model_name)
    build_sh = os.path.join(model_dir, 'link', 'fuzz_build.sh')
    if not os.path.isfile(build_sh):
        return []
    rel_sh = os.path.join(rel_dir, 'link', 'fuzz_build.sh').replace('\\', '/')
    errors = []
    with open(build_sh, encoding='utf-8', errors='replace') as f:
        for lineno, raw in enumerate(f, 1):
            code = SH_COMMENT_RE.sub(
                lambda m: m.group(0) if m.group(0)[0] in '"\'' else ('' if m.group(0).startswith('#') else m.group(0)[0]),
                raw.rstrip('\r\n'),
            )
            for m in REALPATH_CMD_RE.finditer(code):
                if not REALPATH_MISSING_FLAG_RE.search(_sh_cmd_segment(code, m.end())):
                    errors.append({
                        'file': rel_sh,
                        'line': lineno,
                        'detail': f'`realpath` in `{rel_sh}` must pass `-m` (or `--canonicalize-missing`) so clean checkouts succeed before build dirs exist',
                    })
    return errors


def analyze_layer_boundary(root_dir, model_name):
    model_dir, rel_dir = resolve_target_dir(root_dir, model_name)
    if not os.path.isdir(model_dir):
        return []
    norm_rel = rel_dir.replace('\\', '/')
    layer = norm_rel.split('/', 1)[0]
    errors = []
    if layer == 'components':
        specs_dir = os.path.join(model_dir, 'specs')
        if_tlas = []
        if os.path.isdir(specs_dir):
            if_tlas = [fn for fn in sorted(os.listdir(specs_dir)) if fn.endswith('_If.tla')]
        if not if_tlas:
            errors.append({
                'file': norm_rel,
                'kind': 'missing_component_interface',
                'detail': f'component `{norm_rel}` exports no `*_If.tla` interface in `specs/`',
            })
        for dirpath, dirnames, fnames in os.walk(model_dir):
            dirnames[:] = [d for d in sorted(dirnames) if d not in ('.git', 'build', '.lake')]
            for fn in sorted(fnames):
                if fn.endswith('.lean'):
                    rel_f = os.path.relpath(os.path.join(dirpath, fn), root_dir).replace('\\', '/')
                    errors.append({
                        'file': rel_f,
                        'kind': 'component_contains_lean',
                        'detail': f'component `{norm_rel}` must not contain Lean file `{fn}`',
                    })
    elif layer == 'models':
        for dirpath, dirnames, fnames in os.walk(model_dir):
            dirnames[:] = [d for d in sorted(dirnames) if d not in ('.git', 'build', '.lake')]
            for fn in sorted(fnames):
                if fn.endswith('_If.tla'):
                    rel_f = os.path.relpath(os.path.join(dirpath, fn), root_dir).replace('\\', '/')
                    errors.append({
                        'file': rel_f,
                        'kind': 'model_exports_interface',
                        'detail': f'model `{norm_rel}` must not export interface `{fn}`',
                    })
                elif fn.endswith('.lean'):
                    rel_f = os.path.relpath(os.path.join(dirpath, fn), root_dir).replace('\\', '/')
                    errors.append({
                        'file': rel_f,
                        'kind': 'model_contains_lean',
                        'detail': f'model `{norm_rel}` must not contain Lean file `{fn}`',
                    })
    elif layer == 'lean':
        for dirpath, dirnames, fnames in os.walk(model_dir):
            dirnames[:] = [d for d in sorted(dirnames) if d not in ('.git', 'build', '.lake')]
            for fn in sorted(fnames):
                if fn.endswith('.tla'):
                    rel_f = os.path.relpath(os.path.join(dirpath, fn), root_dir).replace('\\', '/')
                    errors.append({
                        'file': rel_f,
                        'kind': 'lean_contains_tla',
                        'detail': f'lean package `{norm_rel}` must not contain TLA+ file `{fn}`',
                    })
    errors.sort(key=lambda x: (x['file'], x['kind']))
    return errors


def list_models(root_dir):
    by_name = collections.defaultdict(list)
    for base in ('lean', 'components', 'models'):
        mdir = os.path.join(root_dir, base)
        if os.path.isdir(mdir):
            for d in sorted(os.listdir(mdir)):
                if os.path.isdir(os.path.join(mdir, d)):
                    by_name[d].append(base)
    out = []
    for d in sorted(by_name):
        bases = by_name[d]
        if len(bases) == 1:
            out.append(d)
        else:
            for base in bases:
                out.append(f'{base}/{d}')
    return sorted(out)


def run_lint(root_dir, models, include_typeok_only=True):
    tmp_parent = os.path.join(root_dir, 'out')
    os.makedirs(tmp_parent, exist_ok=True)
    cpp_idx_cache = {}
    shared_tla_cache = {}
    results = []
    for m in models:
        tla_res = analyze_tla_model(root_dir, m, tmp_parent, shared_tla_cache=shared_tla_cache)
        gen_cfgs = tla_res.get('gen_cfgs') if (tla_res and 'error' not in tla_res) else None
        lean_res = analyze_lean_model(root_dir, m)
        harness_res = analyze_link_harness_model(root_dir, m)
        scope_errs = analyze_scope_backing(root_dir, m, cpp_idx_cache=cpp_idx_cache)
        proved_errs = analyze_proved_scope(root_dir, m)
        link_cfg_errs = (
            analyze_link_configs(root_dir, m, gen_cfgs=gen_cfgs)
            + analyze_config_names(root_dir, m, gen_cfgs)
            + analyze_fuzz_build_scripts(root_dir, m)
        )
        layer_errs = analyze_layer_boundary(root_dir, m)
        entry = {
            'model': m,
            'configs': tla_res['configs'] if tla_res and 'configs' in tla_res else 0,
            'modules': tla_res['modules'] if tla_res and 'modules' in tla_res else 0,
            'dead_ops': tla_res['dead_ops'] if tla_res else [],
            'dead_consts': tla_res['dead_consts'] if tla_res else [],
            'write_only_vars': [
                v for v in (tla_res['write_only_vars'] if tla_res else [])
                if include_typeok_only or v['kind'] == 'write_only'
            ],
            'typeok_only_vars': [
                v for v in (tla_res['write_only_vars'] if tla_res else [])
                if v['kind'] == 'typeok_only'
            ],
            'duplicate_cfgs': tla_res['duplicate_cfgs'] if tla_res else [],
            'duplicate_shared_ops': tla_res.get('duplicate_shared_ops', []) if tla_res else [],
            'cross_model_extends': tla_res.get('cross_model_extends', []) if tla_res else [],
            'dangling_instances': tla_res.get('dangling_instances', []) if tla_res else [],
            'scope_errors': scope_errs,
            'proved_errors': proved_errs,
            'link_config_errors': link_cfg_errs,
            'layer_errors': layer_errs,
            'lean_files': lean_res['lean_files'] if lean_res else 0,
            'dead_lean_defs': lean_res['dead_lean_defs'] if lean_res else [],
            'lean_soundness': lean_res.get('lean_soundness', []) if lean_res else [],
            'harness_files': harness_res['harness_files'] if harness_res else 0,
            'harness_unit_tests': harness_res['harness_unit_tests'] if harness_res else [],
        }
        if tla_res and 'error' in tla_res:
            entry['error'] = tla_res['error']
        results.append(entry)
    return results


def count_findings(results):
    total = 0
    for r in results:
        total += (
            len(r['dead_ops'])
            + len(r['dead_consts'])
            + len(r['write_only_vars'])
            + len(r['duplicate_cfgs'])
            + len(r.get('duplicate_shared_ops', []))
            + len(r.get('cross_model_extends', []))
            + len(r.get('dangling_instances', []))
            + len(r.get('scope_errors', []))
            + len(r.get('proved_errors', []))
            + len(r.get('link_config_errors', []))
            + len(r.get('layer_errors', []))
            + len(r['dead_lean_defs'])
            + len(r.get('lean_soundness', []))
            + len(r.get('harness_unit_tests', []))
            + (1 if r.get('error') else 0)
        )
    return total


def format_markdown(results):
    lines = []
    lines.append('| Model | Mods | Cfgs | Dead Ops | Dead Consts | Write-Only Vars | Dup Cfgs | Dup Shared Ops | Cross Ext | Dang Inst | Scope Errs | Proved Errs | Link Cfgs | Layer Errs | Dead Lean Defs | Lean Soundness | Harness Unit Tests |')
    lines.append('|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|')
    tot = collections.Counter()
    for r in results:
        d_op = len(r['dead_ops'])
        d_co = len(r['dead_consts'])
        wo = len(r['write_only_vars'])
        du = len(r['duplicate_cfgs'])
        ds = len(r.get('duplicate_shared_ops', []))
        ce = len(r.get('cross_model_extends', []))
        di = len(r.get('dangling_instances', []))
        se = len(r.get('scope_errors', []))
        pe = len(r.get('proved_errors', []))
        lc = len(r.get('link_config_errors', []))
        le = len(r.get('layer_errors', []))
        dl = len(r['dead_lean_defs'])
        ls = len(r.get('lean_soundness', []))
        hu = len(r.get('harness_unit_tests', []))
        tot['mods'] += r['modules']
        tot['cfgs'] += r['configs']
        tot['dead_ops'] += d_op
        tot['dead_consts'] += d_co
        tot['write_only'] += wo
        tot['dup_cfgs'] += du
        tot['dup_shared'] += ds
        tot['cross_ext'] += ce
        tot['dang_inst'] += di
        tot['scope_errs'] += se
        tot['proved_errs'] += pe
        tot['link_cfgs'] += lc
        tot['layer_errs'] += le
        tot['dead_lean'] += dl
        tot['lean_soundness'] += ls
        tot['harness_unit_tests'] += hu
        if d_op or d_co or wo or du or ds or ce or di or se or pe or lc or le or dl or ls or hu or r.get('error'):
            lines.append(
                f"| {r['model']} | {r['modules']} | {r['configs']} | {d_op} | {d_co} | {wo} | {du} | {ds} | {ce} | {di} | {se} | {pe} | {lc} | {le} | {dl} | {ls} | {hu} |"
            )
    lines.append(
        f"| **TOTAL ({len(results)} models)** | **{tot['mods']}** | **{tot['cfgs']}** | "
        f"**{tot['dead_ops']}** | **{tot['dead_consts']}** | **{tot['write_only']}** | "
        f"**{tot['dup_cfgs']}** | **{tot['dup_shared']}** | **{tot['cross_ext']}** | **{tot['dang_inst']}** | **{tot['scope_errs']}** | **{tot['proved_errs']}** | **{tot['link_cfgs']}** | "
        f"**{tot['layer_errs']}** | **{tot['dead_lean']}** | **{tot['lean_soundness']}** | **{tot['harness_unit_tests']}** |"
    )

    details = []
    for r in results:
        if r.get('error'):
            details.append(f"- `{r['model']}` ERROR: {r['error']}")
        for x in r['dead_ops']:
            details.append(f"- `[dead-op]` `{x['file']}:{x['line']}` `{x['name']}`")
        for x in r['dead_consts']:
            details.append(f"- `[dead-const]` `{x['file']}:{x['line']}` `{x['name']}`")
        for x in r['write_only_vars']:
            details.append(f"- `[write-only-var]` `{x['file']}:{x['line']}` `{x['name']}` ({x['kind']})")
        for grp in r['duplicate_cfgs']:
            details.append(f"- `[dup-cfg]` `{r['model']}`: {', '.join(grp)}")
        for x in r.get('duplicate_shared_ops', []):
            details.append(f"- `[dup-shared-op]` `{x['file']}:{x['line']}` `{x['name']}` (defined in `lib/{x['library']}.tla`)")
        for x in r.get('cross_model_extends', []):
            details.append(f"- `[cross-model-extends]` `{x['file']}` {x['kind']} `{x['target']}` (from `{x['target_file']}`)")
        for x in r.get('dangling_instances', []):
            if x['kind'] == 'unknown_instance_op':
                details.append(
                    f"- `[dangling-instance]` `{x['file']}:{x['line']}` `{x['prefix']}!{x['op']}` (`{x['op']}` not defined in `{x['target_module']}`)"
                )
            else:
                details.append(
                    f"- `[dangling-instance]` `{x['file']}:{x['line']}` `{x['prefix']}!{x['op']}` (undeclared INSTANCE prefix `{x['prefix']}`)"
                )
        for x in r.get('scope_errors', []):
            details.append(f"- `[scope-unbacked]` `{x['file']}:{x['line']}` {x['detail']}")
        for x in r.get('proved_errors', []):
            if x['kind'] == 'no_def':
                details.append(f"- `[proved-no-def]` `{x['file']}:{x['line']}` `{x['cpp_file']}` `{x['symbol']}` names no model definition")
            else:
                details.append(f"- `[proved-no-theorem]` `{x['file']}:{x['line']}` `{x['cpp_file']}` `{x['symbol']}`: no theorem references {', '.join(f'`{n}`' for n in x['defs'])}")
        for x in r.get('link_config_errors', []):
            details.append(f"- `[link-config]` `{x['file']}:{x['line']}` {x['detail']}")
        for x in r.get('layer_errors', []):
            details.append(f"- `[layer-err]` `{x['file']}` {x['detail']}")
        for x in r['dead_lean_defs']:
            details.append(f"- `[dead-lean]` `{x['file']}:{x['line']}` `{x['kind']} {x['name']}`")
        for x in r.get('lean_soundness', []):
            details.append(f"- `[lean-soundness]` `{x['file']}:{x['line']}` `{x['kind']}`")
        for x in r.get('harness_unit_tests', []):
            extra = ''
            if x['kind'] == 'assert_block':
                extra = f", {x['asserts']} asserts/{x['distinct_asserts']} distinct"
            elif x['kind'] == 'boundary_check_fn' and x.get('asserts'):
                extra = f", {x['asserts']} asserts"
            details.append(f"- `[harness-unit-test]` `{x['file']}:{x['line']}` `{x['name']}` ({x['kind']}{extra})")
    if details:
        lines.append('')
        lines.extend(details)
    return '\n'.join(lines)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('models', nargs='*')
    ap.add_argument('--root', default=ROOT)
    ap.add_argument('--json', action='store_true')
    ap.add_argument('--strict', action='store_true')
    ap.add_argument('--no-typeok-only', action='store_true')
    args = ap.parse_args()

    if args.models:
        missing = []
        for m in args.models:
            mdir, rdir = resolve_target_dir(args.root, m)
            if not os.path.isdir(mdir):
                missing.append((m, rdir))
        if missing:
            for m, rdir in missing:
                sys.stderr.write(f'error: unknown model `{m}` (directory not found: {rdir})\n')
            return 2
        models = args.models
    else:
        models = list_models(args.root)
    results = run_lint(
        args.root,
        models,
        include_typeok_only=not args.no_typeok_only,
    )
    if args.json:
        print(json.dumps(results, indent=2))
    else:
        print(format_markdown(results))
    if args.strict and count_findings(results) > 0:
        return 1
    return 0


if __name__ == '__main__':
    sys.exit(main())

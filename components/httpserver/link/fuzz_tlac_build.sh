#!/usr/bin/env bash
set -euo pipefail
L=$(cd "$(dirname "$0")" && pwd)
source "$L/../../../tools/fuzz_tlac_common.sh"

TLAC_NAME=httpserver
TLAC_DEFAULT_CFG=single_request_shutdown
tlac_fuzz_init

tlac_run_cfgs "$CFG"
tlac_init_obj

python3 -I - "$SPEC_DIR/$SPEC_MOD.tla" "$CFG" "$SPEC_DIR/HTTPServer.tla" << 'PY' | tlac_write_if_changed "$OBJ/http_cfg.h"
import re, sys

s = open(sys.argv[1]).read()
cfg = sys.argv[2]

TOK = re.compile(r'\s*(<<|>>|\|->|\[|\]|,|"[^"]*"|-?\d+|[A-Za-z_][A-Za-z0-9_]*)')

def parse_value(text):
    toks = TOK.findall(text)
    pos = [0]
    def nxt():
        t = toks[pos[0]]
        pos[0] += 1
        return t
    def val():
        t = nxt()
        if t == '[':
            d = {}
            while True:
                k = nxt()
                nxt()
                d[k] = val()
                if nxt() == ']':
                    return d
        if t == '<<':
            out = []
            if toks[pos[0]] == '>>':
                nxt()
                return out
            while True:
                out.append(val())
                if nxt() == '>>':
                    return out
        if t.startswith('"'):
            return t[1:-1]
        if t in ('TRUE', 'FALSE'):
            return t == 'TRUE'
        return int(t)
    return val()

vals = {}
for line in s.splitlines():
    m = re.match(r'^MC_(\w+) == (.*)$', line)
    if m:
        vals[m.group(1)] = parse_value(m.group(2))

body_mode = 0
if cfg == 'split_request_close':
    body_mode = 2
elif cfg == 'request_body_split':
    body_mode = 1
elif cfg == 'methods_and_versions':
    body_mode = 5
elif cfg == 'split_chunk_crlf':
    body_mode = 6

out_map = {'ok': 0, 'throw': 1, 'silent': 2, 'bad': 3, 'nocontent': 4, 'toolarge': 6, 'big': 7, 'frag': 8, 'cfrag': 9}
clock = re.search(r'^ClockNow == (\d+)$', open(sys.argv[3]).read(), re.M).group(1)
out = sys.stdout
out.write('\x23pragma once\n\x23include <vector>\n')
out.write('struct HttpScriptReq { bool cl; int sz; int out_kind; int v; };\n')
out.write(f'\x23define HTTP_NC {vals["NC"]}\n')
out.write(f'\x23define HTTP_NW {vals["NW"]}\n')
out.write(f'\x23define HTTP_MAX_CONN {vals["MaxConn"]}\n')
out.write(f'\x23define HTTP_Q_DEPTH {vals["QDepth"]}\n')
out.write(f'\x23define HTTP_K_CAP {vals["KCap"]}\n')
out.write(f'\x23define HTTP_TIMEOUT_ON {1 if vals["TimeoutOn"] else 0}\n')
out.write(f'\x23define HTTP_SLOW_ON {1 if vals["SlowOn"] else 0}\n')
out.write(f'\x23define HTTP_BODY_MODE {body_mode}\n')
out.write(f'\x23define HTTP_CLOCK_NOW {clock}\n')
out.write('static inline std::vector<std::vector<HttpScriptReq>> http_script() {\n    return {\n')
for cli in vals['Script']:
    items = ', '.join('{%s, %d, %d, %d}' % ('true' if q['cl'] else 'false', q['sz'], out_map[q['out']], q['v']) for q in cli)
    out.write(f'        {{{items}}},\n')
out.write('    };\n}\n')
PY

TLAC_SAN_EXTRA_SRCS=(httpserver.cpp)
TLAC_WRAP_FLAGS=(-Wl,--wrap=pthread_mutex_lock -Wl,--wrap=pthread_mutex_unlock)
tlac_use_node_libs

tlac_fuzz_build

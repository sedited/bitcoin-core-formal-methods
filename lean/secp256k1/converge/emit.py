import sys, pickle, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from cert import edges, walk

B40 = 2 ** 40

def zl(z): return "Int.ofNat %d" % z if z >= 0 else "Int.negSucc %d" % (-z - 1)

def emit_list(name, E):
    out = []
    parts = []
    for ci in range(0, len(E), 200):
        nm = "%s_%d" % (name, ci // 200)
        parts.append(nm)
        out.append("def %s : List Edge := [\n  " % nm + ",\n  ".join("(%s, %s, %s)" % (zl(x), zl(y), zl(e)) for x, y, e in E[ci:ci + 200]) + "]")
    out.append("def %s : List Edge := %s" % (name, " ++ ".join(parts)))
    return "\n\n".join(out)

def wcheck(tgt, src, A, bl, K):
    u_of = lambda nx, ny: (bl * (A[0][0] * nx + A[1][0] * ny), bl * (A[0][1] * nx + A[1][1] * ny))
    return walk(tgt, src, u_of, K) is not None

def ichk(src, tgt): return wcheck(tgt, src, ((1, 0), (0, 1)), 1, 1)

def tchk(r, a, src, tgt, j, c):
    L = 2 * j + r
    return wcheck(tgt, src, ((0, 2 ** (L - j)), (-(2 ** j), 1 + 2 * c)), B40 ** L, 2 ** L * a ** L)

def iabs(z): return abs(z)

def innerOK(bx, by, E): return all(e - (abs(nx) * bx + abs(ny) * by) >= 0 for nx, ny, e in E)

def write(path, s):
    os.makedirs(os.path.dirname(path), exist_ok=True)
    open(path, "w").write(s)

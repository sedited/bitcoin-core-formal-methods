import sys, math, pickle, os
from fractions import Fraction

def hull(pts):
    pts = sorted(set(pts))
    if len(pts) <= 2: return pts
    def half(seq):
        out = []
        for p in seq:
            while len(out) >= 2 and (out[-1][0]-out[-2][0])*(p[1]-out[-2][1]) - (out[-1][1]-out[-2][1])*(p[0]-out[-2][0]) <= 0:
                out.pop()
            out.append(p)
        return out
    lo = half(pts); up = half(pts[::-1])
    return lo[:-1] + up[:-1]

def edges(h):
    out = []
    for i in range(len(h)):
        a = h[i]; b = h[(i + 1) % len(h)]
        n = (b[1] - a[1], a[0] - b[0])
        out.append((n[0], n[1], n[0] * a[0] + n[1] * a[1]))
    return out

def cross(a, b): return a[0] * b[1] - a[1] * b[0]

def walk(tgt, src, u_of, K):
    m = len(src)
    S = src + src + src
    i = 0
    first = True
    worst = Fraction(0)
    for (nx, ny, e) in tgt:
        u = u_of(nx, ny)
        if first:
            while i < m and not (cross((S[i][0], S[i][1]), u) >= 0 and cross(u, (S[i + 1][0], S[i + 1][1])) >= 0):
                i += 1
            if i >= m: return None
            first = False
        else:
            while i < 3 * m - 1 and cross(u, (S[i + 1][0], S[i + 1][1])) < 0:
                i += 1
            if i >= 3 * m - 1: return None
        n1 = S[i]; n2 = S[i + 1]
        l1 = cross(u, (n2[0], n2[1])); l2 = cross((n1[0], n1[1]), u); mu = cross((n1[0], n1[1]), (n2[0], n2[1]))
        if not (l1 >= 0 and l2 >= 0 and mu > 0): return None
        lhs = l1 * n1[2] + l2 * n2[2]; rhs = mu * K * e
        if lhs > rhs: return None
        worst = max(worst, Fraction(lhs, rhs))
    return worst

if __name__ == "__main__":
    mode = sys.argv[1]; K = int(sys.argv[2]); PER = int(sys.argv[3]); eps = float(sys.argv[4]); JX = int(sys.argv[5])
    alpha, C = pickle.load(open(os.path.join(sys.argv[6], "closed_%s.pkl" % mode), "rb"))
    W = 2 ** 40
    a = math.ceil(alpha * (1 + eps) * 2 ** 40)
    U = {}
    for p in range(PER):
        h = C.get(p)
        if h:
            U[p] = hull([(math.floor(x * (1 + 1e-9) * W + (0.5 if x >= 0 else -0.5)), math.floor(y * (1 + 1e-9) * W + (0.5 if y >= 0 else -0.5))) for x, y in h])
    E = {p: edges(U[p]) for p in U}
    hd = mode == "hd"
    cyc = (lambda j: 2 * j + 1) if hd else (lambda j: 2 * j + 2)
    cmax = (lambda j: 2 ** j - 1) if hd else (lambda j: 2 ** (j + 1) - 1)
    stats = []
    for p in sorted(U):
        for j in range(JX + 1):
            q = (p + cyc(j)) % PER
            L = cyc(j)
            for c in sorted(set([0, cmax(j)])):
                A = ((0, 2 ** (L - j)), (-(2 ** j), 1 + 2 * c))
                bl = (2 ** 40) ** L
                u_of = lambda nx, ny: (bl * (A[0][0] * nx + A[1][0] * ny), bl * (A[0][1] * nx + A[1][1] * ny))
                Kf = 2 ** L * a ** L
                r = walk(E[q], E[p], u_of, Kf)
                stats.append((p, j, c, r))
                if r is None: print("FAIL", p, j, c)
    ok = [s for s in stats if s[3] is not None]
    print("a", a, "checks", len(stats), "ok", len(ok))
    for j in range(JX + 1):
        ws = [float(s[3]) for s in ok if s[1] == j]
        if ws: print("j", j, "max ratio", max(ws), "min", min(ws))
    print("V", [len(U[p]) for p in sorted(U)])
    pickle.dump((a, U), open(os.path.join(sys.argv[6], "cert_%s.pkl" % mode), "wb"))

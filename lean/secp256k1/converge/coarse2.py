import sys, pickle, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from cert import edges, walk

def fl(E): return [(float(a), float(b), float(c)) for a, b, c in E]

def outer(E, tau):
    keep = list(range(len(E)))
    F = fl(E)
    Vf = None
    def gauge(v): return max((a * v[0] + b * v[1]) / c for a, b, c in F)
    changed = True
    while changed and len(keep) > 6:
        changed = False
        m = len(keep)
        best = None
        for i in range(m):
            p, n = F[keep[i - 1]], F[keep[(i + 1) % m]]
            d = p[0] * n[1] - p[1] * n[0]
            if d <= 1e-30 * (abs(p[0]) + abs(p[1])) * (abs(n[0]) + abs(n[1])): continue
            v = ((p[2] * n[1] - n[2] * p[1]) / d, (p[0] * n[2] - n[0] * p[2]) / d)
            g = gauge(v)
            if g <= 1 + tau and (best is None or g < best[0]): best = (g, i)
        if best is not None:
            keep.pop(best[1]); changed = True
    return [E[i] for i in keep]

def inner(V, tau):
    keep = list(range(len(V)))
    Vf = [(float(x), float(y)) for x, y in V]
    def ok(idx):
        Ef = fl(edges([V[i] for i in idx]))
        return max(max((a * v[0] + b * v[1]) / c for a, b, c in Ef) for v in Vf)
    while len(keep) > 6:
        best = None
        m = len(keep)
        for i in range(m):
            cand = keep[:i] + keep[i + 1:]
            a, b, c = Vf[keep[i - 1]], Vf[keep[i]], Vf[keep[(i + 1) % m]]
            nx, ny = c[1] - a[1], a[0] - c[0]
            e = nx * a[0] + ny * a[1]
            lo, hi = keep[i - 1], keep[(i + 1) % m]
            rng = range(lo + 1, hi) if lo < hi else list(range(lo + 1, len(V))) + list(range(0, hi))
            g = max([(nx * Vf[t][0] + ny * Vf[t][1]) / e for t in rng] + [0])
            if g <= 1 + tau and (best is None or g < best[0]): best = (g, i)
        if best is None: break
        keep.pop(best[1])
    return [V[i] for i in keep]

if __name__ == "__main__":
    mode = sys.argv[1]; PER = int(sys.argv[2]); tau = float(sys.argv[3]); J0 = int(sys.argv[4]); J1 = int(sys.argv[5])
    a, U = pickle.load(open(os.path.join(sys.argv[6], "cert_%s.pkl" % mode), "rb"))
    hd = mode == "hd"
    cyc = (lambda j: 2 * j + 1) if hd else (lambda j: 2 * j + 2)
    mexp = (lambda j: j) if hd else (lambda j: j + 1)
    O = {}; I = {}
    for p in sorted(U):
        E = edges(U[p])
        O[p] = outer(E, tau)
        I[p] = edges(inner(U[p], tau))
    print("O sizes", [len(O[p]) for p in sorted(U)])
    print("I sizes", [len(I[p]) for p in sorted(U)])
    fails = 0
    for p in sorted(U):
        for j in range(J0, J1 + 1):
            L = cyc(j); q = (p + L) % PER
            for c in sorted(set([0, 2 ** mexp(j) - 1])):
                A = ((0, 2 ** (L - j)), (-(2 ** j), 1 + 2 * c))
                bl = (2 ** 40) ** L
                u_of = lambda nx, ny: (bl * (A[0][0] * nx + A[1][0] * ny), bl * (A[0][1] * nx + A[1][1] * ny))
                if walk(I[q], O[p], u_of, 2 ** L * a ** L) is None: fails += 1; print("FAIL", p, j, c)
    idu = lambda nx, ny: (nx, ny)
    for p in sorted(U):
        if walk(O[p], edges(U[p]), idu, 1) is None: print("FAIL outer", p); fails += 1
        if walk(edges(U[p]), I[p], idu, 1) is None: print("FAIL inner", p); fails += 1
    print("fails", fails)
    pickle.dump((O, I), open(os.path.join(sys.argv[6], "coarse_%s.pkl" % mode), "wb"))

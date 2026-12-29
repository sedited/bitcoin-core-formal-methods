import sys, math, pickle, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from cert import hull
mode = sys.argv[1]; K = int(sys.argv[2]); PER = int(sys.argv[3]); eps = float(sys.argv[4]); ITER = int(sys.argv[5])
alpha, N = pickle.load(open(os.path.join(sys.argv[6], "renew_%s_%d.pkl" % (mode, K)), "rb"))
hd = mode == "hd"
cyc = (lambda j: 2 * j + 1) if hd else (lambda j: 2 * j + 2)
cmax = (lambda j: 2 ** j - 1) if hd else (lambda j: 2 ** (j + 1) - 1)
def T(j, c, f, g): return (g / 2 ** j, (g * (1 + 2 * c) - 2 ** j * f) / 2 ** cyc(j))
ap = alpha * (1 + eps)
U = {p: hull([q for k in range(0, K + 1) if k % PER == p for q in N[k]]) for p in range(PER)}
U = {p: U[p] for p in U if U[p]}
for it in range(ITER):
    grow = 0
    for p in sorted(U):
        pts = list(U[p])
        for j in range(40):
            p0 = (p - cyc(j)) % PER
            if p0 not in U: continue
            s = ap ** (-cyc(j))
            for c in (0, cmax(j)):
                pts.extend((s * a, s * b) for a, b in (T(j, c, f, g) for f, g in U[p0]))
        h = hull(pts)
        if h != U[p]: grow += 1
        U[p] = h
    print(it, grow, max(len(U[p]) for p in U), flush=True)
    if grow == 0: break
pickle.dump((alpha, U), open(os.path.join(sys.argv[6], "closed_%s.pkl" % mode), "wb"))

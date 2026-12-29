import sys, math, os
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

mode = sys.argv[1]
K = int(sys.argv[2])
if mode == "hd":
    D = 273548757304312537
    alpha = ((1591853137 + 3 * math.sqrt(D)) / 2 ** 55) ** (1 / 54)
    def cyc(j): return 2 * j + 1
    def T(j, c, f, g): return (g / 2 ** j, (g * (1 + 2 * c) - 2 ** j * f) / 2 ** (2 * j + 1))
    def cmax(j): return 2 ** j - 1
else:
    alpha = ((561 + math.sqrt(249185)) / 2 ** 15) ** (1 / 14)
    def cyc(j): return 2 * j + 2
    def T(j, c, f, g): return (g / 2 ** j, (g * (1 + 2 * c) - 2 ** j * f) / 2 ** (2 * j + 2))
    def cmax(j): return 2 ** (j + 1) - 1
JM = 80
N = {0: [(1.0, 0.0), (1.0, 1.0)]}
for k in range(1, K + 1):
    pts = []
    for j in range(JM):
        k0 = k - cyc(j)
        if k0 < 0: break
        s = alpha ** (-cyc(j))
        for c in (0, cmax(j)):
            pts.extend((s * a, s * b) for a, b in (T(j, c, f, g) for f, g in N[k0]))
    N[k] = hull(pts)
    if k % 100 == 0 or k == K:
        h = N[k]
        print(k, len(h), max(abs(p[0]) for p in h), max(abs(p[1]) for p in h), flush=True)
import pickle
pickle.dump((alpha, N), open(os.path.join(sys.argv[3], "renew_%s_%d.pkl" % (mode, K)), "wb"))

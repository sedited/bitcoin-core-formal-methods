import sys, pickle, math, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from emit import *

ROOT = sys.argv[2]

P = 2 ** 256 - 4294968273
PER = 54; R = 1; B = 590; JT = 13; JTIGHT = 2
a, U = pickle.load(open(os.path.join(sys.argv[1], "cert_hd.pkl"), "rb"))
O, I = pickle.load(open(os.path.join(sys.argv[1], "coarse_hd.pkl"), "rb"))
EU = {p: edges(U[p]) for p in range(PER)}
YB = {p: max(abs(v[1]) for v in U[p]) for p in range(PER)}
XB = {p: max(abs(v[0]) for v in U[p]) for p in range(PER)}
BX = max(max(abs(v[0]) for v in U[p]) for p in range(PER))
BY = max(YB.values())
best = None
for tnum in range(1, 80):
    t = tnum / 20
    s = min(min(e / (abs(nx) * t + abs(ny)) for nx, ny, e in EU[p]) for p in range(PER))
    bx, by = int(t * s * 0.999), int(s * 0.999)
    L = 2 * JT + R; m = JT + R - 1
    if B40 ** L * BY <= 2 ** JT * a ** L * bx and B40 ** L * (2 ** (m + 1) * BY + 2 ** JT * BX) <= 2 ** L * a ** L * by:
        best = (bx, by); break
bx, by = best
assert B40 ** 2 <= 2 * a * a
cyc = lambda j: 2 * j + R
mexp = lambda j: j + R - 1
boxE = [(1, 0, BX), (0, 1, BY), (-1, 0, BX), (0, -1, BY)]
fails = []
for p in range(PER):
    if not ichk(I[p], EU[p]): fails.append(("iu", p))
    if not ichk(EU[p], O[p]): fails.append(("uo", p))
    if not ichk(EU[p], boxE): fails.append(("bo", p))
    if not ichk(EU[p], [(1, 0, XB[p]), (0, 1, YB[p]), (-1, 0, XB[p]), (0, -1, YB[p])]): fails.append(("yb", p))
    if not innerOK(bx, by, EU[p]): fails.append(("in", p))
    for j in range(JT):
        q = (p + cyc(j)) % PER
        for c in sorted(set([0, 2 ** mexp(j) - 1])):
            ok = tchk(R, a, EU[p], EU[q], j, c) if j <= JTIGHT else tchk(R, a, O[p], I[q], j, c)
            if not ok: fails.append(("t", p, j, c))
assert all(e > 0 for p in range(PER) for _, _, e in EU[p])
print("fails", fails)
assert not fails

NS = "Converge.Hd"
D_PER = 9
for k in range(PER // D_PER):
    body = []
    for p in range(k * D_PER, (k + 1) * D_PER):
        body += [emit_list("U%d" % p, EU[p]), emit_list("O%d" % p, O[p]), emit_list("I%d" % p, I[p])]
    write(ROOT + "/Hd/D%d.lean" % k, "import Converge.Glue\n\nnamespace %s\n\nopen Converge\n\n" % NS + "\n\n".join(body) + "\n\nend %s\n" % NS)

fam = ["import Converge.Hd.D%d" % k for k in range(PER // D_PER)]
fam += ["", "namespace %s" % NS, "", "open Converge", ""]
fam += ["def E : Nat → List Edge"] + ["  | %d => U%d" % (p, p) for p in range(PER)] + ["  | _ => []", ""]
fam += ["theorem e%d : E %d = U%d := rfl" % (p, p, p) for p in range(PER)] + [""]
fam += ["def YN : Nat → Nat"] + ["  | %d => %d" % (p, YB[p]) for p in range(PER)] + ["  | _ => 0", ""]
fam += ["def aN : Nat := %d" % a, "", "def MN : Nat := %d" % P, ""]
fam += ["def F : Fam := ⟨%d, %d, E, (aN : Int), %d, (MN : Int)⟩" % (R, PER, B40), ""]
fam += ["def BXv : Int := %d" % BX, "", "def BYv : Int := %d" % BY, "", "def bxv : Int := %d" % bx, "", "def byv : Int := %d" % by, ""]
fam += ["end %s" % NS]
write(ROOT + "/Hd/Fam.lean", "\n".join(fam) + "\n")

PRE = 2
pp = PER // PRE
for k in range(PRE):
    L = ["import Converge.Hd.Pre%d" % (k - 1) if k else "import Converge.Hd.Fam", "", "namespace %s" % NS, "", "open Converge", ""]
    for p in range(k * pp, (k + 1) * pp):
        L += ["theorem iu%d : ichk I%d U%d = true := by decide +kernel" % (p, p, p), ""]
        L += ["theorem uo%d : ichk U%d O%d = true := by decide +kernel" % (p, p, p), ""]
        L += ["theorem bo%d : ichk U%d (boxE BXv BYv) = true := by decide +kernel" % (p, p), ""]
        L += ["theorem yb%d : ichk U%d (boxE %d %d) = true := by decide +kernel" % (p, p, XB[p], YB[p]), ""]
        L += ["theorem in%d : innerOK bxv byv U%d = true := by decide +kernel" % (p, p), ""]
    if k == PRE - 1:
        L += ["theorem inner_all : ∀ q, q < %d → innerOK bxv byv (F.E q) = true" % PER]
        L += ["  | %d, _ => in%d" % (p, p) for p in range(PER)]
        L += ["  | _ + %d, h => absurd h (by omega)" % PER, ""]
        L += ["theorem ybound_all : ∀ p, p < %d → ∀ X Y s : Int, 0 < s → Holds (F.E p) X Y s →" % PER,
              "    Y ≤ s * (YN p : Int) ∧ -Y ≤ s * (YN p : Int)"]
        L += ["  | %d, _, _, _, _, hs, h => (holds_box (incl_id (ichk_sound yb%d) hs.le h)).2.2" % (p, p) for p in range(PER)]
        L += ["  | _ + %d, h, _, _, _, _, _ => absurd h (by omega)" % PER, ""]
        L += ["theorem tail : Fam.TailHyp F %d BXv BYv bxv byv :=" % JT,
              "  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,",
              "    by decide +kernel, by decide +kernel, by decide +kernel⟩", ""]
    L += ["end %s" % NS]
    write(ROOT + "/Hd/Pre%d.lean" % k, "\n".join(L) + "\n")

PH = 6
phs = [list(range(PER))[i::PH] for i in range(PH)]
phs = [list(range(i * ((PER + PH - 1) // PH), min(PER, (i + 1) * ((PER + PH - 1) // PH)))) for i in range(PH)]
for k, plist in enumerate(phs):
    L = ["import Converge.Hd.Pre%d" % (PRE - 1), "", "namespace %s" % NS, "", "open Converge", ""]
    for p in plist:
        for j in range(JT):
            q = (p + cyc(j)) % PER
            for c in sorted(set([0, 2 ** mexp(j) - 1])):
                if j <= JTIGHT:
                    L += ["theorem t%d_%d_%d : tchk F.r F.a F.b U%d U%d %d %d = true := by decide +kernel" % (p, j, c, p, q, j, c), ""]
                else:
                    L += ["theorem t%d_%d_%d : tchk F.r F.a F.b O%d I%d %d %d = true := by decide +kernel" % (p, j, c, p, q, j, c), ""]
        L += ["theorem ph%d (j : Nat) (c : Int) (hc0 : 0 ≤ c) (hc1 : c < 2 ^ F.m j) : F.TransOK %d j c := by" % (p, p)]
        L += ["  rcases (by omega : %s ∨ %d ≤ j) with %s | hj" % (" ∨ ".join("j = %d" % i for i in range(JT)), JT, " | ".join(["rfl"] * JT))]
        for j in range(JT):
            q = (p + cyc(j)) % PER
            C = 2 ** mexp(j) - 1
            L += ["  · have hC : (2 : Int) ^ F.m %d = %d := by decide +kernel" % (j, C + 1)]
            L += ["    rw [hC] at hc1"]
            if j <= JTIGHT:
                L += ["    have hq : F.E ((%d + F.L %d) %% F.per) = U%d := by rw [show (%d + F.L %d) %% F.per = %d from rfl]; exact e%d" % (p, j, q, p, j, q, q)]
                L += ["    exact Fam.trans_affine (C := %d) (Fam.trans_of_tchk (e%d) hq t%d_%d_0)" % (C, p, p, j)]
                L += ["      (Fam.trans_of_tchk (e%d) hq t%d_%d_%d) hc0 (by omega)" % (p, p, j, C)]
            else:
                L += ["    have hq : F.E ((%d + F.L %d) %% F.per) = U%d := by rw [show (%d + F.L %d) %% F.per = %d from rfl]; exact e%d" % (p, j, q, p, j, q, q)]
                L += ["    exact Fam.trans_affine (C := %d)" % C]
                L += ["      (Fam.trans_coarse (by decide) (e%d) hq (ichk_sound uo%d) (ichk_sound iu%d) t%d_%d_0)" % (p, p, q, p, j)]
                L += ["      (Fam.trans_coarse (by decide) (e%d) hq (ichk_sound uo%d) (ichk_sound iu%d) t%d_%d_%d) hc0 (by omega)" % (p, p, q, p, j, C)]
        L += ["  · exact Fam.trans_tail tail hj (by show Incl (E %d) _ _ _ _ _ _ _; rw [e%d]; exact ichk_sound bo%d) (inner_all _ (Nat.mod_lt _ (by decide))) hc0 hc1" % (p, p, p), ""]
    L += ["end %s" % NS]
    write(ROOT + "/Hd/Ph%d.lean" % k, "\n".join(L) + "\n")

L = ["import Converge.Hd.Fam", "", "namespace %s" % NS, "", "open Converge", ""]
L += ["theorem fin : finAll %d %d %d MN aN %d YN %d = true := by decide +kernel" % (B, R, PER, B40, B), ""]
L += ["theorem start : startOK %d (MN : Int) U0 = true := by decide +kernel" % B40, ""]
L += ["end %s" % NS]
write(ROOT + "/Hd/End.lean", "\n".join(L) + "\n")
print("BX BY bx by", BX, BY, bx, by)

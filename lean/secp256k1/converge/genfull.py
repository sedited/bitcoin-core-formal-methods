import sys, pickle, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from emit import *

ROOT = sys.argv[2]

P = 2 ** 256 - 4294968273
N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
PER = 14; R = 2; B = 724; JT = 7
a, U = pickle.load(open(os.path.join(sys.argv[1], "cert_full.pkl"), "rb"))
live = sorted(U)
assert live == list(range(0, PER, 2))
EU = {p: edges(U[p]) for p in live}
YB = {p: max(abs(v[1]) for v in U[p]) for p in live}
XB = {p: max(abs(v[0]) for v in U[p]) for p in live}
BX = max(XB.values()); BY = max(YB.values())
best = None
for tnum in range(1, 80):
    t = tnum / 20
    s = min(min(e / (abs(nx) * t + abs(ny)) for nx, ny, e in EU[p]) for p in live)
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
for p in live:
    if not ichk(EU[p], boxE): fails.append(("bo", p))
    if not ichk(EU[p], [(1, 0, XB[p]), (0, 1, YB[p]), (-1, 0, XB[p]), (0, -1, YB[p])]): fails.append(("yb", p))
    if not innerOK(bx, by, EU[p]): fails.append(("in", p))
    for j in range(JT):
        q = (p + cyc(j)) % PER
        for c in (0, 2 ** mexp(j) - 1):
            if not tchk(R, a, EU[p], EU[q], j, c): fails.append(("t", p, j, c))
print("fails", fails)
assert not fails

NS = "Converge.Full"
body = [emit_list("U%d" % p, EU[p]) for p in live]
write(ROOT + "/Full/D.lean", "import Converge.Glue\n\nnamespace %s\n\nopen Converge\n\n" % NS + "\n\n".join(body) + "\n\nend %s\n" % NS)

fam = ["import Converge.Full.D", "", "namespace %s" % NS, "", "open Converge", ""]
fam += ["def E : Nat → List Edge"] + ["  | %d => U%d" % (p, p) for p in live] + ["  | _ => marker", ""]
fam += ["theorem e%d : E %d = U%d := rfl" % (p, p, p) for p in live] + [""]
fam += ["theorem eodd (p : Nat) (hp : p % 2 = 1) : E p = marker := by", "  unfold E", "  split <;> first | rfl | omega", ""]
fam += ["def YN : Nat → Nat"] + ["  | %d => %d" % (p, YB[p]) for p in live] + ["  | _ => 0", ""]
fam += ["def aN : Nat := %d" % a, ""]
fam += ["def F (M : Int) : Fam := ⟨%d, %d, E, (aN : Int), %d, M⟩" % (R, PER, B40), ""]
fam += ["def BXv : Int := %d" % BX, "", "def BYv : Int := %d" % BY, "", "def bxv : Int := %d" % bx, "", "def byv : Int := %d" % by, ""]
fam += ["end %s" % NS]
write(ROOT + "/Full/Fam.lean", "\n".join(fam) + "\n")

L = ["import Converge.Full.Fam", "", "namespace %s" % NS, "", "open Converge", ""]
for p in live:
    L += ["theorem bo%d : ichk U%d (boxE BXv BYv) = true := by decide +kernel" % (p, p), ""]
    L += ["theorem yb%d : ichk U%d (boxE %d %d) = true := by decide +kernel" % (p, p, XB[p], YB[p]), ""]
    L += ["theorem in%d : innerOK bxv byv U%d = true := by decide +kernel" % (p, p), ""]
L += ["theorem inner_all : ∀ q, q < %d → q %% 2 = 0 → innerOK bxv byv (E q) = true" % PER]
L += ["  | %d, _, _ => in%d" % (p, p) for p in live]
L += ["  | %d, _, h => absurd h (by decide)" % p for p in range(PER) if p % 2]
L += ["  | _ + %d, h, _ => absurd h (by omega)" % PER, ""]
L += ["theorem ybound_all (M : Int) : ∀ p, p < %d → ∀ X Y s : Int, 0 < s → Holds ((F M).E p) X Y s →" % PER,
      "    Y ≤ s * (YN p : Int) ∧ -Y ≤ s * (YN p : Int)"]
L += ["  | %d, _, _, _, _, hs, h => (holds_box (incl_id (ichk_sound yb%d) hs.le h)).2.2" % (p, p) for p in live]
L += ["  | %d, _, _, _, _, hs, h => absurd (marker_false hs h) id" % p for p in range(PER) if p % 2]
L += ["  | _ + %d, h, _, _, _, _, _ => absurd h (by omega)" % PER, ""]
L += ["theorem tail0 : Fam.TailHyp (F 0) %d BXv BYv bxv byv :=" % JT,
      "  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,",
      "    by decide +kernel, by decide +kernel, by decide +kernel⟩", "",
      "theorem tail (M : Int) : Fam.TailHyp (F M) %d BXv BYv bxv byv :=" % JT,
      "  ⟨tail0.a, tail0.b, tail0.r, tail0.bx0, tail0.by0, tail0.c1, tail0.c2, tail0.ab⟩", ""]
for p in live:
    for j in range(JT):
        q = (p + cyc(j)) % PER
        for c in (0, 2 ** mexp(j) - 1):
            L += ["theorem t%d_%d_%d : tchk %d (aN : Int) %d U%d U%d %d %d = true := by decide +kernel" % (p, j, c, R, B40, p, q, j, c), ""]
for p in live:
    L += ["theorem ph%d (M : Int) (j : Nat) (c : Int) (hc0 : 0 ≤ c) (hc1 : c < 2 ^ (F M).m j) : (F M).TransOK %d j c := by" % (p, p)]
    L += ["  rcases (by omega : %s ∨ %d ≤ j) with %s | hj" % (" ∨ ".join("j = %d" % i for i in range(JT)), JT, " | ".join(["rfl"] * JT))]
    for j in range(JT):
        q = (p + cyc(j)) % PER
        C = 2 ** mexp(j) - 1
        L += ["  · have hC : (2 : Int) ^ (F M).m %d = %d := (by decide +kernel : (2 : Int) ^ (F 0).m %d = %d)" % (j, C + 1, j, C + 1)]
        L += ["    rw [hC] at hc1"]
        L += ["    have hq : (F M).E ((%d + (F M).L %d) %% (F M).per) = U%d := by" % (p, j, q)]
        L += ["      rw [show (%d + (F M).L %d) %% (F M).per = %d from (by decide : (%d + (F 0).L %d) %% (F 0).per = %d)]" % (p, j, q, p, j, q)]
        L += ["      exact e%d" % q]
        L += ["    exact Fam.trans_affine (C := %d) (Fam.trans_of_tchk (e%d) hq t%d_%d_0)" % (C, p, p, j)]
        L += ["      (Fam.trans_of_tchk (e%d) hq t%d_%d_%d) hc0 (by omega)" % (p, p, j, C)]
    L += ["  · exact Fam.trans_tail (tail M) hj (by show Incl (E %d) _ _ _ _ _ _ _; rw [e%d]; exact ichk_sound bo%d)" % (p, p, p)]
    L += ["      (inner_all _ (Nat.mod_lt _ (by show 0 < 14; decide)) (by show (%d + (2 * j + 2)) %% 14 %% 2 = 0; omega)) hc0 hc1" % p, ""]
L += ["theorem trans_odd (M : Int) (p j : Nat) (c : Int) (hp : p % 2 = 1) : (F M).TransOK p j c := by",
      "  intro X Y s hs h",
      "  exact absurd (marker_false hs (by rw [show (F M).E p = marker from eodd p hp] at h; exact h)) id", ""]
L += ["theorem trans_all (M : Int) (p j : Nat) (c : Int) (hp : p < %d) (hc0 : 0 ≤ c) (hc1 : c < 2 ^ (F M).m j) :" % PER,
      "    (F M).TransOK p j c := by",
      "  rcases (by omega : %s ∨ p %% 2 = 1) with %s | ho" % (" ∨ ".join("p = %d" % p for p in live), " | ".join(["rfl"] * len(live)))]
L += ["  · exact ph%d M j c hc0 hc1" % p for p in live]
L += ["  · exact trans_odd M p j c ho", ""]
L += ["theorem finP : finAll %d %d %d %d aN %d YN %d = true := by decide +kernel" % (B, R, PER, P, B40, B), ""]
L += ["theorem finN : finAll %d %d %d %d aN %d YN %d = true := by decide +kernel" % (B, R, PER, N, B40, B), ""]
L += ["theorem startP : startOK %d %d U0 = true := by decide +kernel" % (B40, P), ""]
L += ["theorem startN : startOK %d %d U0 = true := by decide +kernel" % (B40, N), ""]
L += ["end %s" % NS]
write(ROOT + "/Full/Chk.lean", "\n".join(L) + "\n")
print("ok")

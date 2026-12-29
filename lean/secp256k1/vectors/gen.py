import csv
import json
import os
import sys


def der(sig):
    b = bytes.fromhex(sig)
    if len(b) < 8 or b[0] != 0x30 or b[1] != len(b) - 2 or b[1] >= 0x80:
        return None
    pos = 2
    out = []
    for _ in range(2):
        if pos + 2 > len(b) or b[pos] != 0x02:
            return None
        ln = b[pos + 1]
        if ln == 0 or ln >= 0x80 or pos + 2 + ln > len(b):
            return None
        v = b[pos + 2:pos + 2 + ln]
        if v[0] & 0x80:
            return None
        if ln > 1 and v[0] == 0 and not (v[1] & 0x80):
            return None
        out.append(int.from_bytes(v, "big"))
        pos += 2 + ln
    if pos != len(b):
        return None
    return out


def wyche(path):
    d = json.load(open(path))
    keep, skipped = [], 0
    for g in d["testGroups"]:
        pk = g["publicKey"]["uncompressed"]
        for t in g["tests"]:
            rs = der(t["sig"])
            if rs is None:
                skipped += 1
                continue
            keep.append((t["tcId"], pk, t["msg"], rs[0], rs[1], t["result"] == "valid"))
    return keep, skipped


HEAD = "import Spec.Vec\n\nnamespace Spec\n"


def bip_chunk(nm, rows):
    items = ['    ("%s", "%s", "%s", %s)' % (r["public key"], r["message"], r["signature"],
                                          "true" if r["verification result"] == "TRUE" else "false") for r in rows]
    return ["def %s : List (String × String × String × Bool) := [\n%s]\n" % (nm, ",\n".join(items)),
            "theorem %s_exec : %s.all (fun v => bip340E (hexv v.1) (hexv v.2.1) (hexv v.2.2.1) == v.2.2.2) = true := by\n"
            "  decide +kernel\n" % (nm, nm),
            "theorem %s_spec : ∀ v ∈ %s, bip340Valid (hexv v.1) (hexv v.2.1) (hexv v.2.2.1) = v.2.2.2 :=\n"
            "  bip_of_exec %s %s_exec\n" % (nm, nm, nm, nm)]


def wy_chunk(nm, sel, low):
    fn = "ecdsaVecLowE" if low else "ecdsaVecE"
    sp = "ecdsaVecLow" if low else "ecdsaVec"
    items = ['    (%d, "%s", "%s", %d, %d, %s)' % (k[0], k[1], k[2], k[3], k[4], "true" if k[5] else "false")
             for k in sel]
    return ["def %s : List (ℕ × String × String × ℕ × ℕ × Bool) := [\n%s]\n" % (nm, ",\n".join(items)),
            "theorem %s_exec : %s.all (fun v => %s v.2.1 v.2.2.1 v.2.2.2.1 v.2.2.2.2.1 == v.2.2.2.2.2) = true := by\n"
            "  decide +kernel\n" % (nm, nm, fn),
            "theorem %s_spec : ∀ v ∈ %s, %s v.2.1 v.2.2.1 v.2.2.2.1 v.2.2.2.2.1 = v.2.2.2.2.2 :=\n"
            "  %s_of_exec %s %s_exec\n" % (nm, nm, sp, sp, nm, nm)]


def split(rows, name, per_thm, per_mod, outdir, chunk):
    mods = []
    for m, m0 in enumerate(range(0, len(rows), per_mod)):
        sel = rows[m0:m0 + per_mod]
        stem = "%s%d" % (name, m)
        out = [HEAD]
        for j, j0 in enumerate(range(0, len(sel), per_thm)):
            out += chunk("%s%s_%d" % (stem[0].lower(), stem[1:], j), sel[j0:j0 + per_thm])
        out.append("end Spec")
        mod = "Vec" + stem
        with open(os.path.join(outdir, mod + ".lean"), "w") as f:
            f.write("\n".join(out) + "\n")
        mods.append(mod)
    return mods


def main():
    kind = sys.argv[1]
    if kind == "count":
        keep, skipped = wyche(sys.argv[2])
        print(len(keep), skipped, sum(1 for k in keep if k[5]))
        return
    if kind == "bip":
        rows = list(csv.DictReader(open(sys.argv[2])))
        name, per_thm, per_mod, outdir = sys.argv[3], int(sys.argv[4]), int(sys.argv[5]), sys.argv[6]
        mods = split(rows, name, per_thm, per_mod, outdir, bip_chunk)
    else:
        rows, _ = wyche(sys.argv[2])
        name, low = sys.argv[3], sys.argv[4] == "low"
        per_thm, per_mod, outdir = int(sys.argv[5]), int(sys.argv[6]), sys.argv[7]
        mods = split(rows, name, per_thm, per_mod, outdir, lambda nm, sel: wy_chunk(nm, sel, low))
    for mod in mods:
        print("import Spec." + mod)


main()

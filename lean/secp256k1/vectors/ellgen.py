import csv
import os
import re
import sys


HEAD = "import Ell.VecBase\n\nnamespace Spec\n"


def hx(s):
    return "0x" + (s if s else "0")


def inv_chunk(nm, rows):
    items = []
    for r in rows:
        ts = ", ".join("some %s" % hx(r["case%d_t" % c]) if r["case%d_t" % c] else "none" for c in range(8))
        items.append("    (%s, %s, [%s])" % (hx(r["u"]), hx(r["x"]), ts))
    return ["def %s : List (ℕ × ℕ × List (Option ℕ)) := [\n%s]\n" % (nm, ",\n".join(items)),
            "theorem %s_exec : invCheck %s = true := by\n  decide +kernel\n" % (nm, nm),
            "theorem %s_spec : ∀ v ∈ %s, ∀ c < 8, xswiftecInv (v.2.1 : F) (v.1 : F) c =\n"
            "    (v.2.2.getD c none).map (fun r : ℕ => (r : F)) :=\n"
            "  inv_of_exec %s %s_exec\n" % (nm, nm, nm, nm)]


def dec_chunk(nm, rows):
    items = ['    ("%s", %s)' % (r["ellswift"], hx(r["x"])) for r in rows]
    return ["def %s : List (String × ℕ) := [\n%s]\n" % (nm, ",\n".join(items)),
            "theorem %s_exec : decCheck %s = true := by\n  decide +kernel\n" % (nm, nm),
            "theorem %s_spec : ∀ v ∈ %s,\n"
            "    xswiftec (beNat ((hexv v.1).take 32) : F) (beNat ((hexv v.1).drop 32) : F) = (v.2 : F) :=\n"
            "  dec_of_exec %s %s_exec\n" % (nm, nm, nm, nm)]


def xdh_rows(path):
    text = open(path).read()
    body = text[text.index("ellswift_xdh_tests_bip324[] = {"):]
    body = body[:body.index("};")]
    pat = re.compile(r"\{\{([^}]*)\}, \{([^}]*)\}, \{([^}]*)\}, (\d), \{([^}]*)\}\}")
    out = []
    for m in pat.finditer(body):
        h = ["".join("%02x" % int(x, 16) for x in m.group(i).replace(" ", "").split(",")) for i in (1, 2, 3, 5)]
        out.append({"priv": h[0], "ours": h[1], "theirs": h[2], "init": m.group(4) == "1", "shared": h[3]})
    return out


def xdh_chunk(nm, rows):
    items = ['    ("%s", "%s", "%s", %s, "%s")' % (r["priv"], r["ours"], r["theirs"], "true" if r["init"] else "false",
                                                    r["shared"]) for r in rows]
    return ["def %s : List (String × String × String × Bool × String) := [\n%s]\n" % (nm, ",\n".join(items)),
            "theorem %s_exec : xdhCheck %s = true := by\n  decide +kernel\n" % (nm, nm),
            "theorem %s_spec : ∀ v ∈ %s,\n"
            "    v2Ecdh (beNat (hexv v.1)) (hexv v.2.2.1) (hexv v.2.1) v.2.2.2.1 = some (hexv v.2.2.2.2) :=\n"
            "  xdh_of_exec %s %s_exec\n" % (nm, nm, nm, nm)]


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
    kind, src, per_thm, per_mod, outdir = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4]), sys.argv[5]
    if kind == "inv":
        mods = split(list(csv.DictReader(open(src))), "Inv", per_thm, per_mod, outdir, inv_chunk)
    elif kind == "dec":
        mods = split(list(csv.DictReader(open(src))), "Dec", per_thm, per_mod, outdir, dec_chunk)
    else:
        mods = split(xdh_rows(src), "Xdh", per_thm, per_mod, outdir, xdh_chunk)
    for mod in mods:
        print("import Ell." + mod)


main()

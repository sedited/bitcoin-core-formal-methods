import os, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))

STEPS = [
    ("renew.py", "hd", "700"),
    ("renew.py", "full", "800"),
    ("closure.py", "hd", "700", "54", "2e-6", "60"),
    ("closure.py", "full", "800", "14", "2e-6", "60"),
    ("cert.py", "hd", "700", "54", "3e-6", "14"),
    ("cert.py", "full", "800", "14", "3e-6", "14"),
    ("coarse2.py", "hd", "54", "0.015", "3", "12"),
]

def run(args):
    print("==", " ".join(args), flush=True)
    subprocess.run([sys.executable, os.path.join(HERE, args[0])] + list(args[1:]), check=True)

def main():
    out = os.path.abspath(sys.argv[1]) if len(sys.argv) > 1 else os.path.join(os.path.dirname(HERE), "lean", "Converge")
    with tempfile.TemporaryDirectory() as tmp:
        work = os.path.abspath(sys.argv[2]) if len(sys.argv) > 2 else tmp
        os.makedirs(work, exist_ok=True)
        for s in STEPS:
            run(s + (work,))
        run(("genhd.py", work, out))
        run(("genfull.py", work, out))

main()

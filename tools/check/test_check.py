import io
import os
from pathlib import Path
import shutil
import stat
import subprocess
import sys
import tempfile
import time
import unittest
from unittest import mock

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, HERE)
import check


def write_executable(path, content):
    path.write_text(content)
    path.chmod(path.stat().st_mode | stat.S_IXUSR)


class CheckTest(unittest.TestCase):
    def test_verdict_requires_matching_exit(self):
        self.assertEqual(check.verdict(0, 'Model checking completed. No error has been found.'), ('pass', ''))
        self.assertEqual(check.verdict(0, 'Model checking completed. No error has been found.', '5 distinct states found'), ('pass', ''))
        self.assertEqual(check.verdict(0, 'Model checking completed. No error has been found.', '0 distinct states found'), ('error', 'zero reachable states'))
        self.assertEqual(check.verdict(0, 'Stopped at state limit (7 distinct states)', '7 distinct states found'), ('error', 'Stopped at state limit (7 distinct states)'))
        self.assertEqual(check.verdict(7, 'Model checking completed. No error has been found.'), ('error', 'exit 7'))
        self.assertEqual(check.verdict(12, 'Invariant CappedAt is violated.'), ('invariant', 'CappedAt'))
        self.assertEqual(check.verdict(0, 'Invariant Inv is violated.'), ('error', 'exit 0'))
        self.assertEqual(check.verdict(13, 'Action property P is violated.'), ('property', 'P'))
        self.assertEqual(check.verdict(13, 'Temporal properties were violated.'), ('temporal', ''))
        self.assertEqual(check.verdict(11, 'Deadlock reached.'), ('deadlock', ''))
        self.assertEqual(check.verdict(124, 'capped at 300s'), ('capped', ''))
        self.assertEqual(check.verdict(1, 'Error: parse failure'), ('error', 'Error: parse failure'))

    def test_parse_lines(self):
        text = (
            'S_a (Demo) | exit 0 | Model checking completed. No error has been found. | 3 distinct states found | trace 0 states\n'
            'S_zero (Demo) | exit 0 | Model checking completed. No error has been found. | 0 distinct states found | trace 0 states\n'
            'S_stop (Demo) | exit 0 | Stopped at state limit (5 distinct states) | 5 distinct states found | trace 0 states\n'
            'W_b (Demo) | exit 12 | Invariant Inv is violated. | 4 distinct states found | trace 2 states | unchanged\n'
            'S_c | no unique module (none)\n'
            'demo: 3 configs | 1 no error | 1 violated | 0 capped | 1 other errors | out\n'
        )
        self.assertEqual(check.parse_lines(text), {
            'S_a': ('pass', ''),
            'S_zero': ('error', 'zero reachable states'),
            'S_stop': ('error', 'Stopped at state limit (5 distinct states)'),
            'W_b': ('invariant', 'Inv'),
            'S_c': ('error', 'no unique module'),
        })

    def test_check_lean_rejects_sorry(self):
        with tempfile.TemporaryDirectory() as td:
            fake_ok = mock.Mock(returncode=0, stdout='Build completed successfully.\n')
            with mock.patch.object(check.subprocess, 'run', return_value=fake_ok):
                self.assertEqual(check.check_lean('pkg', td), (1, []))
            fake_sorry = mock.Mock(
                returncode=0,
                stdout="warning: Foo.lean:12:8: declaration uses 'sorry'\nBuild completed successfully.\n",
            )
            with mock.patch.object(check.subprocess, 'run', return_value=fake_sorry):
                ok, fails = check.check_lean('pkg', td)
                self.assertEqual(ok, 0)
                self.assertEqual(len(fails), 1)
                self.assertIn('sorry found', fails[0])
                self.assertIn("declaration uses 'sorry'", fails[0])

    def test_check_and_record(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / 'tools' / 'check').mkdir(parents=True)
            (root / 'tools' / 'tlac' / 'rt').mkdir(parents=True)
            (root / 'tools' / 'tla2tools.jar').write_text('jar')
            specs = root / 'models' / 'demo' / 'specs'
            specs.mkdir(parents=True)
            (specs / 'Demo.tla').write_text('---- MODULE Demo ----\nInit == TRUE\nNext == TRUE\n====\n')
            (specs / 'S_old.cfg').write_text('')
            (root / 'models' / 'demo' / 'cfgs.py').write_text(
                'from pathlib import Path\n'
                'for c in ("S_ok", "W_bad", "S_big", "S_new"):\n'
                '    (Path(__file__).parent / "specs" / (c + ".cfg")).write_text("INIT Init\\nNEXT Next\\n")\n'
            )
            log = root / 'tlac.log'
            write_executable(
                root / 'tools' / 'tlac' / 'tlac.sh',
                '#!/bin/bash\n'
                f'echo "$1 $2 $3 BUILD=${{TLAC_BUILD_ONLY:-}} RUN=${{TLAC_RUN_ONLY:-}} SKIP_GC=${{TLAC_SKIP_GC:-}}" >> "{log}"\n'
                'if [ -n "$TLAC_BUILD_ONLY" ]; then echo "$3 | built | ok"; exit 0; fi\n'
                'case $3 in\n'
                '  W_*) echo "$3 | exit 12 | Invariant Inv is violated. | 2 distinct states found | trace 2 states"; exit 12 ;;\n'
                '  *) echo "$3 | exit 0 | Model checking completed. No error has been found. | 2 distinct states found | trace 0 states"; exit 0 ;;\n'
                'esac\n',
            )
            expected = root / 'tools' / 'check' / 'expected.tsv'
            expected.write_text(
                'model\tconfig\tverdict\tname\n'
                'demo\tS_big\tskip\t\n'
                'demo\tS_gone\tpass\t\n'
                'demo\tS_ok\tpass\t\n'
                'demo\tW_bad\tinvariant\tOther\n'
            )
            env_patch = {
                'TLA_OUT': str(root / 'out'),
                'TLA2TOOLS': str(root / 'tools' / 'tla2tools.jar'),
                'CHECKER': 'auto',
                'FRESH': '',
                'TLAC_BUILD_JOBS': '2',
            }

            def run(*argv):
                out = io.StringIO()
                with mock.patch.dict(os.environ, env_patch), \
                        mock.patch.object(check, 'ROOT', str(root)), mock.patch.object(check, 'EXPECTED', str(expected)), \
                        mock.patch('sys.stdout', out), self.assertRaises(SystemExit) as cm:
                    check.main(list(argv))
                return cm.exception.code, out.getvalue()

            rc, out = run('demo')
            self.assertEqual(rc, 1, out)
            self.assertIn('FAIL demo S_gone: expected but not generated', out)
            self.assertIn('FAIL demo W_bad: UNEXPECTED: fails Inv (expected bug Other)', out)
            self.assertIn('demo S_ok: ok: pass', out)
            self.assertIn('FAIL demo S_new: no expectation, got pass', out)
            self.assertIn('1 ok, 3 failed, 1 skipped', out)
            self.assertFalse((specs / 'S_old.cfg').exists())
            calls = log.read_text().splitlines()
            self.assertEqual(len(calls), 6, calls)
            self.assertEqual(sorted(calls[:3]), [
                'demo Demo S_new BUILD=1 RUN= SKIP_GC=1',
                'demo Demo S_ok BUILD=1 RUN= SKIP_GC=1',
                'demo Demo W_bad BUILD=1 RUN= SKIP_GC=1',
            ])
            self.assertEqual(calls[3:], [
                'demo Demo S_new BUILD= RUN=1 SKIP_GC=',
                'demo Demo S_ok BUILD= RUN=1 SKIP_GC=',
                'demo Demo W_bad BUILD= RUN=1 SKIP_GC=',
            ])

            log.unlink()
            rc, out = run('--record', 'demo')
            self.assertEqual(rc, 0, out)
            self.assertFalse(log.exists())
            self.assertEqual(expected.read_text(),
                             'model\tconfig\tverdict\tname\n'
                             'demo\tS_big\tskip\t\n'
                             'demo\tS_new\tpass\t\n'
                             'demo\tS_ok\tpass\t\n'
                             'demo\tW_bad\tinvariant\tInv\n')

            rc, out = run('demo')
            self.assertEqual(rc, 0, out)
            self.assertIn('3 ok, 0 failed, 1 skipped', out)
            self.assertFalse(log.exists())

            rc, out = run('demo', 'S_big')
            self.assertEqual(rc, 0, out)
            self.assertIn('demo S_big: pass (skip)', out)
            self.assertIn('0 ok, 0 failed, 1 skipped', out)
            self.assertEqual(log.read_text().splitlines(), ['demo Demo S_big BUILD= RUN= SKIP_GC='])

            out = io.StringIO()
            with mock.patch.object(check, 'ROOT', str(root)), mock.patch('sys.stdout', out):
                check.main(['--list'])
            self.assertEqual(out.getvalue().split(), ['demo', 'tla', 'models/demo'])

            out = io.StringIO()
            with mock.patch.object(check, 'ROOT', str(root)), mock.patch('sys.stdout', out):
                check.main(['--dirs', 'demo'])
            self.assertEqual(out.getvalue(), 'demo models/demo\n')

            (root / 'models' / 'demo' / 'link').mkdir()
            (root / 'models' / 'demo' / 'link' / 'configs.txt').write_text('K_a link match\nK_a cal mismatch MUT=x\nK_b link match\n')
            for argv, want in ((['--list-configs', 'demo'], 'S_big  skip\nS_new  pass\nS_ok   pass\nW_bad  bug Inv\n'), (['--list-configs', '--link', 'models/demo/'], 'K_a  link\nK_b  link\n')):
                out = io.StringIO()
                with mock.patch.object(check, 'ROOT', str(root)), mock.patch.object(check, 'EXPECTED', str(expected)), mock.patch('sys.stdout', out):
                    check.main(argv)
                self.assertEqual(out.getvalue(), want)

            rc, out = run('nothing')
            self.assertEqual(rc, 'unknown name: nothing (see just models)')

    def test_check_edge_cases_lean_stale_and_list_configs(self):
        sys.path.insert(0, os.path.join(ROOT, 'tools'))
        import spec_lint

        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / 'tools' / 'check').mkdir(parents=True)
            (root / 'tools' / 'tlac' / 'rt').mkdir(parents=True)
            (root / 'tools' / 'tla2tools.jar').write_text('jar')
            specs = root / 'models' / 'demo' / 'specs'
            specs.mkdir(parents=True)
            (specs / 'Demo.tla').write_text('---- MODULE Demo ----\nInit == TRUE\nNext == TRUE\n====\n')
            (root / 'models' / 'demo' / 'cfgs.py').write_text(
                'from pathlib import Path\n'
                '(Path(__file__).parent / "specs" / "S_ok.cfg").write_text("INIT Init\\nNEXT Next\\n")\n'
            )
            (root / 'lean' / 'lpkg').mkdir(parents=True)
            (root / 'lean' / 'lpkg' / 'lakefile.toml').write_text('name = "lpkg"\n')
            comp_specs = root / 'components' / 'compdemo' / 'specs'
            comp_specs.mkdir(parents=True)
            (comp_specs / 'Comp.tla').write_text('---- MODULE Comp ----\nInit == TRUE\nNext == TRUE\n====\n')
            (root / 'components' / 'compdemo' / 'cfgs.py').write_text(
                'from pathlib import Path\n'
                '(Path(__file__).parent / "specs" / "P_ok.cfg").write_text("INIT Init\\nNEXT Next\\n")\n'
            )
            write_executable(
                root / 'tools' / 'tlac' / 'tlac.sh',
                '#!/bin/bash\n'
                'if [ -n "$TLAC_BUILD_ONLY" ]; then echo "$3 | built | ok"; exit 0; fi\n'
                'echo "$3 | exit 0 | Model checking completed. No error has been found. | 1 distinct states found | trace 0 states"\n'
                'exit 0\n',
            )
            expected = root / 'tools' / 'check' / 'expected.tsv'
            expected.write_text(
                'model\tconfig\tverdict\tname\n'
                'demo\tS_ok\tpass\t\n'
                'ghost\tG_old\tpass\t\n'
                'compdemo\tP_ok\tpass\t\n'
            )
            env_patch = {
                'TLA_OUT': str(root / 'out'),
                'TLA2TOOLS': str(root / 'tools' / 'tla2tools.jar'),
                'CHECKER': 'auto',
                'FRESH': '',
                'TLAC_BUILD_JOBS': '2',
            }

            def run(*argv):
                out = io.StringIO()
                with mock.patch.dict(os.environ, env_patch), \
                        mock.patch.object(check, 'ROOT', str(root)), mock.patch.object(check, 'EXPECTED', str(expected)), \
                        mock.patch('sys.stdout', out), self.assertRaises(SystemExit) as cm:
                    check.main(list(argv))
                return cm.exception.code, out.getvalue()

            rc, _ = run('--record', 'lpkg')
            self.assertEqual(rc, 'lpkg has no TLA+ model')
            rc, _ = run('lpkg', 'S_ok')
            self.assertEqual(rc, 'lpkg has no TLA+ model')

            with mock.patch.object(check, 'check_lean', return_value=(1, [])):
                rc, out = run()
            self.assertEqual(rc, 1, out)
            self.assertIn('FAIL ghost: expected but model not found', out)

            rc, out = run('--record')
            self.assertEqual(rc, 0, out)
            self.assertNotIn('ghost', expected.read_text())

            sentinel = specs / 'MC_keep.tla'
            sentinel.write_text('sentinel\n')
            (specs / check.cfgmeta.FILE).write_text('config\n')
            now = time.time() + 10
            os.utime(specs / 'S_ok.cfg', (now, now))
            (root / 'models' / 'demo' / 'cfgs.py').write_text('raise RuntimeError("must not run")\n')
            os.utime(root / 'models' / 'demo' / 'cfgs.py', (now - 20, now - 20))
            out = io.StringIO()
            with mock.patch.object(check, 'ROOT', str(root)), mock.patch('sys.stdout', out):
                check.main(['--list-configs', 'demo'])
            self.assertEqual(out.getvalue(), 'S_ok  no expectation\n')
            self.assertTrue(sentinel.exists())

            out = io.StringIO()
            with mock.patch.object(check, 'ROOT', str(root)), mock.patch('sys.stdout', out):
                check.main(['--list-configs'])
            self.assertEqual(out.getvalue(), '')

            out = io.StringIO()
            with mock.patch.object(check, 'ROOT', str(root)), mock.patch('sys.stdout', out):
                check.main(['--dirs', 'compdemo'])
            self.assertEqual(out.getvalue(), 'compdemo components/compdemo\n')

            pdir, prel = spec_lint.resolve_target_dir(str(root), 'compdemo')
            self.assertEqual(pdir, str(root / 'components' / 'compdemo'))
            self.assertEqual(prel, 'components/compdemo')

    def test_just_link_coverage_and_completion_dispatch(self):
        comp_path = Path(ROOT) / 'tools' / 'completion.sh'
        p_comp = subprocess.run(
            [
                'bash', '-c',
                f'eval "$(awk \'/^if /{{exit}} {{print}}\' "{comp_path}")"\n'
                'printf "%s\\n" "$(_fm_kind check)" "$(_fm_kind expect)" "$(_fm_kind expect demo)" "$(_fm_kind differential-check demo)"',
            ],
            capture_output=True,
            text=True,
        )
        self.assertEqual(p_comp.returncode, 0, p_comp.stdout + p_comp.stderr)
        self.assertEqual(p_comp.stdout.splitlines(), ['any', 'tla', 'configs demo', 'linkcfgs demo'])

        if not shutil.which('just'):
            self.skipTest('just not in PATH')

        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / 'tools' / 'check').mkdir(parents=True)
            shutil.copy2(Path(ROOT) / 'justfile', root / 'justfile')
            shutil.copy2(Path(ROOT) / 'tools' / 'check' / 'check.py', root / 'tools' / 'check' / 'check.py')
            shutil.copy2(Path(ROOT) / 'tools' / 'check' / 'cfgmeta.py', root / 'tools' / 'check' / 'cfgmeta.py')
            shutil.copy2(Path(ROOT) / 'tools' / 'repo.py', root / 'tools' / 'repo.py')
            shutil.copy2(Path(ROOT) / 'tools' / 'tlcmod.py', root / 'tools' / 'tlcmod.py')
            (root / 'models' / 'dup' / 'link').mkdir(parents=True)
            (root / 'models' / 'dup' / 'cfgs.py').write_text('')
            (root / 'models' / 'dup' / 'link' / 'configs.txt').write_text('K_tla link match\n')
            (root / 'lean' / 'dup' / 'link').mkdir(parents=True)
            (root / 'lean' / 'dup' / 'lakefile.toml').write_text('name = "dup"\n')
            (root / 'lean' / 'dup' / 'link' / 'configs.txt').write_text('L_lean link match\n')
            (root / 'components' / 'ev' / 'link').mkdir(parents=True)
            (root / 'components' / 'ev' / 'cfgs.py').write_text('')
            (root / 'components' / 'ev' / 'link' / 'configs.txt').write_text('E_a link match\n')
            (root / 'lean' / 'ev').mkdir(parents=True)
            (root / 'lean' / 'ev' / 'lakefile.toml').write_text('name = "ev"\n')
            (root / 'models' / 'nolink').mkdir(parents=True)
            (root / 'models' / 'nolink' / 'cfgs.py').write_text('')

            link_log = root / 'link.log'
            cov_log = root / 'cov.log'
            write_executable(root / 'tools' / 'link.sh', f'#!/bin/bash\necho "$*" >> "{link_log}"\nexit 0\n')
            (root / 'tools' / 'coverage.py').write_text(f'import sys\nopen({str(cov_log)!r}, "a").write(" ".join(sys.argv[1:]) + "\\n")\n')

            p1 = subprocess.run(['just', 'differential-check', 'dup', 'L_lean'], cwd=root, capture_output=True, text=True)
            self.assertEqual(p1.returncode, 0, p1.stdout + p1.stderr)
            self.assertEqual(link_log.read_text().splitlines(), ['lean/dup L_lean'])

            p2 = subprocess.run(['just', 'differential-check', 'dup', 'K_tla', 'L_lean'], cwd=root, capture_output=True, text=True)
            self.assertEqual(p2.returncode, 0, p2.stdout + p2.stderr)
            self.assertEqual(link_log.read_text().splitlines()[1:], ['models/dup K_tla', 'lean/dup L_lean'])

            p3 = subprocess.run(['just', 'differential-check', 'dup', 'NO_SUCH'], cwd=root, capture_output=True, text=True)
            self.assertEqual(p3.returncode, 1, p3.stdout + p3.stderr)
            self.assertIn('FAIL NO_SUCH', p3.stderr)

            p4 = subprocess.run(['just', 'coverage', 'ev'], cwd=root, capture_output=True, text=True)
            self.assertEqual(p4.returncode, 0, p4.stdout + p4.stderr)
            self.assertEqual(cov_log.read_text().splitlines(), ['components/ev'])

            p5 = subprocess.run(['just', 'coverage', 'nolink'], cwd=root, capture_output=True, text=True)
            self.assertEqual(p5.returncode, 2, p5.stdout + p5.stderr)
            self.assertIn('nolink has no link', p5.stderr)


class ShellToolsTest(unittest.TestCase):
    def _make_fake_repo(self, directory):
        root = Path(directory)
        tools = root / 'tools'
        check_dir = tools / 'check'
        tlac = tools / 'tlac'
        rt = tlac / 'rt'
        specs = root / 'models' / 'demo' / 'specs'
        check_dir.mkdir(parents=True)
        rt.mkdir(parents=True)
        specs.mkdir(parents=True)
        shutil.copy2(Path(ROOT) / 'tools' / 'check' / 'check.py', check_dir / 'check.py')
        shutil.copy2(Path(ROOT) / 'tools' / 'check' / 'cfgmeta.py', check_dir / 'cfgmeta.py')
        shutil.copy2(Path(ROOT) / 'tools' / 'repo.py', tools / 'repo.py')
        shutil.copy2(Path(ROOT) / 'tools' / 'tlcmod.py', tools / 'tlcmod.py')
        (check_dir / 'expected.tsv').write_text('model\tconfig\tverdict\tname\ndemo\tS_ok\tpass\t\n')
        (tools / 'tla2tools.jar').write_text('jar-v1')
        (tlac / 'Tlac.java').write_text('class Tlac {}')
        (rt / 'tlac.c').write_text('')
        (specs / 'Demo.tla').write_text('---- MODULE Demo ----\nInit == TRUE\nNext == TRUE\n====\n')
        (root / 'models' / 'demo' / 'cfgs.py').write_text(
            'from pathlib import Path\n'
            'p = Path(__file__).parent / "specs" / "S_ok.cfg"\n'
            'p.write_text("INIT Init\\nNEXT Next\\n")\n'
            'print("Demo:S_ok")\n'
        )
        log = root / 'calls.log'
        write_executable(
            tlac / 'tlac.sh',
            '#!/bin/bash\n'
            f'echo "tlac:$*:BUILD=${{TLAC_BUILD_ONLY:-}}:RUN=${{TLAC_RUN_ONLY:-}}:SKIP_GC=${{TLAC_SKIP_GC:-}}:STATS=${{TLAC_STATS:-}}:MAX=${{TLAC_MAX:-}}" >> "{log}"\n'
            'if [ -n "$TLAC_BUILD_ONLY" ]; then echo "$3 | built | ok"; exit 0; fi\n'
            'echo "$3 | exit 0 | Model checking completed. No error has been found. | 1 distinct states found | trace 0 states"\n'
            'exit 0\n',
        )
        return root, log

    def test_tlc_all_cache_keys_and_jobs_validation(self):
        with tempfile.TemporaryDirectory() as directory:
            root, log = self._make_fake_repo(directory)
            out = root / 'out'
            script = str(root / 'tools' / 'check' / 'check.py')
            sum_file = out / 'demo' / 'check-all.txt'
            base_env = dict(
                os.environ,
                TLA_OUT=str(out),
                TLA2TOOLS=str(root / 'tools' / 'tla2tools.jar'),
                CHECKER='tlac',
                CHECK_CAP='10',
            )
            for var in ('FRESH', 'TLAC_MAX', 'TLAC_NOFAST', 'TLAC_STATS', 'TLAC_COUNT', 'TLAC_ORACLE', 'TLAC_DISK', 'TLAC_DISK_MEM', 'TLAC_BUILD_JOBS'):
                base_env.pop(var, None)

            p = subprocess.run([sys.executable, '-I', script, 'demo'], env=dict(base_env, TLA2TOOLS=str(root / 'missing.jar')), capture_output=True, text=True)
            self.assertEqual(p.returncode, 2)
            self.assertIn('missing.jar', p.stdout + p.stderr)

            for bad in ('0', '-1', 'abc'):
                p = subprocess.run([sys.executable, '-I', script, 'demo'], env=dict(base_env, TLAC_BUILD_JOBS=bad), capture_output=True, text=True)
                self.assertEqual(p.returncode, 2)
                self.assertIn('invalid TLAC_BUILD_JOBS', p.stderr)

            p1 = subprocess.run([sys.executable, '-I', script, 'demo'], env=base_env, capture_output=True, text=True)
            self.assertEqual(p1.returncode, 0, p1.stdout + p1.stderr)
            self.assertNotIn('| unchanged', sum_file.read_text())
            self.assertEqual(log.read_text().splitlines(), ['tlac:demo Demo S_ok 10:BUILD=:RUN=:SKIP_GC=:STATS=:MAX='])

            p2 = subprocess.run([sys.executable, '-I', script, 'demo'], env=base_env, capture_output=True, text=True)
            self.assertEqual(p2.returncode, 0, p2.stdout + p2.stderr)
            self.assertIn('| unchanged', sum_file.read_text())
            self.assertEqual(len(log.read_text().splitlines()), 1)

            p3 = subprocess.run([sys.executable, '-I', script, 'demo'], env=dict(base_env, TLAC_STATS='1'), capture_output=True, text=True)
            self.assertEqual(p3.returncode, 0, p3.stdout + p3.stderr)
            self.assertNotIn('| unchanged', sum_file.read_text())

            p4 = subprocess.run([sys.executable, '-I', script, 'demo'], env=dict(base_env, TLAC_STATS='1'), capture_output=True, text=True)
            self.assertEqual(p4.returncode, 0, p4.stdout + p4.stderr)
            self.assertIn('| unchanged', sum_file.read_text())

            p5 = subprocess.run([sys.executable, '-I', script, 'demo'], env=base_env, capture_output=True, text=True)
            self.assertEqual(p5.returncode, 0, p5.stdout + p5.stderr)
            self.assertNotIn('| unchanged', sum_file.read_text())

            p6 = subprocess.run([sys.executable, '-I', script, 'demo'], env=base_env, capture_output=True, text=True)
            self.assertEqual(p6.returncode, 0, p6.stdout + p6.stderr)
            self.assertIn('| unchanged', sum_file.read_text())

            lib_dir = root / 'lib'
            lib_dir.mkdir(exist_ok=True)
            (lib_dir / 'Helper.tla').write_text('---- MODULE Helper ----\nId(v) == v\n====\n')
            p7 = subprocess.run([sys.executable, '-I', script, 'demo'], env=dict(base_env, TLAC_STATS='1'), capture_output=True, text=True)
            self.assertEqual(p7.returncode, 0, p7.stdout + p7.stderr)
            self.assertNotIn('| unchanged', sum_file.read_text())

            p8 = subprocess.run([sys.executable, '-I', script, 'demo'], env=dict(base_env, TLAC_STATS='1'), capture_output=True, text=True)
            self.assertEqual(p8.returncode, 0, p8.stdout + p8.stderr)
            self.assertIn('| unchanged', sum_file.read_text())

            p9 = subprocess.run([sys.executable, '-I', script, 'demo'], env=dict(base_env, TLAC_STATS='1', FRESH='1'), capture_output=True, text=True)
            self.assertEqual(p9.returncode, 0, p9.stdout + p9.stderr)
            self.assertNotIn('| unchanged', sum_file.read_text())

    def test_lib_with_instantiation_across_two_models(self):
        jar = os.environ.get('TLA2TOOLS') or str(Path(ROOT) / 'tools' / 'tla2tools.jar')
        if not os.path.isfile(jar):
            self.skipTest('tla2tools.jar not found')
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            tools = root / 'tools'
            check_dir = tools / 'check'
            lib_dir = root / 'lib'
            check_dir.mkdir(parents=True)
            lib_dir.mkdir(parents=True)
            shutil.copy2(Path(ROOT) / 'tools' / 'check' / 'check.py', check_dir / 'check.py')
            shutil.copy2(Path(ROOT) / 'tools' / 'check' / 'cfgmeta.py', check_dir / 'cfgmeta.py')
            shutil.copy2(Path(ROOT) / 'tools' / 'repo.py', tools / 'repo.py')
            shutil.copy2(Path(ROOT) / 'tools' / 'tlcmod.py', tools / 'tlcmod.py')
            (check_dir / 'expected.tsv').write_text(
                'model\tconfig\tverdict\tname\n'
                'alpha\tS_a\tpass\t\n'
                'beta\tS_b\tpass\t\n'
            )
            tlac_dir = tools / 'tlac'
            tlac_dir.mkdir(parents=True)
            for item in (Path(ROOT) / 'tools' / 'tlac').iterdir():
                if item.name in ('tlac.sh', 'build_cache.sh', 'tlac_client.c', 'rt') or item.suffix == '.java':
                    os.symlink(item, tlac_dir / item.name)
            (lib_dir / 'Shift.tla').write_text(
                '---- MODULE Shift ----\n'
                'EXTENDS Integers\n'
                'CONSTANT Delta\n'
                'Bump(v) == v + Delta\n'
                '====\n'
            )
            alpha_specs = root / 'models' / 'alpha' / 'specs'
            beta_specs = root / 'models' / 'beta' / 'specs'
            alpha_specs.mkdir(parents=True)
            beta_specs.mkdir(parents=True)
            (alpha_specs / 'Alpha.tla').write_text(
                '---- MODULE Alpha ----\n'
                'EXTENDS Integers\n'
                'CONSTANT Step\n'
                'VARIABLE x\n'
                'S == INSTANCE Shift WITH Delta <- Step\n'
                'Init == x = 0\n'
                'Next == x\' = IF x < 4 THEN S!Bump(x) ELSE x\n'
                'Bounded == x <= 4\n'
                '====\n'
            )
            (alpha_specs / 'S_a.cfg').write_text('CONSTANT Step = 1\nINIT Init\nNEXT Next\nINVARIANT Bounded\n')
            (root / 'models' / 'alpha' / 'cfgs.py').write_text(
                'from pathlib import Path\n'
                '(Path(__file__).parent / "specs" / "S_a.cfg").write_text("CONSTANT Step = 1\\nINIT Init\\nNEXT Next\\nINVARIANT Bounded\\n")\n'
            )
            (beta_specs / 'Beta.tla').write_text(
                '---- MODULE Beta ----\n'
                'EXTENDS Integers\n'
                'CONSTANT Jump\n'
                'VARIABLE y\n'
                'S == INSTANCE Shift WITH Delta <- Jump\n'
                'Init == y = 0\n'
                'Next == y\' = IF y < 4 THEN S!Bump(y) ELSE y\n'
                'Bounded == y <= 4\n'
                '====\n'
            )
            (beta_specs / 'S_b.cfg').write_text('CONSTANT Jump = 2\nINIT Init\nNEXT Next\nINVARIANT Bounded\n')
            (root / 'models' / 'beta' / 'cfgs.py').write_text(
                'from pathlib import Path\n'
                '(Path(__file__).parent / "specs" / "S_b.cfg").write_text("CONSTANT Jump = 2\\nINIT Init\\nNEXT Next\\nINVARIANT Bounded\\n")\n'
            )

            env = dict(os.environ, TLA_OUT=str(root / 'out'), TLA2TOOLS=jar, CHECKER='tlac', TLAC_NO_DAEMON='1', CHECK_CAP='60')
            env.pop('TLA_LIBRARY', None)

            pm_a = subprocess.run([sys.executable, '-I', str(tools / 'tlcmod.py'), str(alpha_specs), str(alpha_specs / 'S_a.cfg')], env=env, capture_output=True, text=True)
            self.assertEqual(pm_a.stdout.strip(), 'Alpha')
            pm_b = subprocess.run([sys.executable, '-I', str(tools / 'tlcmod.py'), str(beta_specs), str(beta_specs / 'S_b.cfg')], env=env, capture_output=True, text=True)
            self.assertEqual(pm_b.stdout.strip(), 'Beta')

            pa = subprocess.run([sys.executable, '-I', str(check_dir / 'check.py'), 'alpha', 'S_a'], env=env, capture_output=True, text=True)
            self.assertEqual(pa.returncode, 0, pa.stdout + pa.stderr)
            self.assertIn('5 distinct states found', (root / 'out' / 'alpha' / 'check-all.txt').read_text())

            pb = subprocess.run([sys.executable, '-I', str(check_dir / 'check.py'), 'beta', 'S_b'], env=env, capture_output=True, text=True)
            self.assertEqual(pb.returncode, 0, pb.stdout + pb.stderr)
            self.assertIn('3 distinct states found', (root / 'out' / 'beta' / 'check-all.txt').read_text())

    def test_spec_lint_flags_redefined_shared_ops(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / 'tools').mkdir()
            (root / 'lib').mkdir()
            (root / 'lib' / 'Util.tla').write_text(
                '---- MODULE Util ----\n'
                'EXTENDS Integers\n'
                'Min(a, b) == IF a <= b THEN a ELSE b\n'
                '====\n'
            )
            good_specs = root / 'models' / 'good' / 'specs'
            bad_specs = root / 'models' / 'bad' / 'specs'
            good_specs.mkdir(parents=True)
            bad_specs.mkdir(parents=True)
            (good_specs / 'Good.tla').write_text(
                '---- MODULE Good ----\n'
                'EXTENDS Integers, Util\n'
                'VARIABLE x\n'
                'Init == x = 0\n'
                'Next == x\' = Min(x + 1, 2)\n'
                'TypeOK == x \\in 0..2\n'
                'Bounded == x <= 2\n'
                '====\n'
            )
            (good_specs / 's_ok.cfg').write_text('INIT Init\nNEXT Next\nINVARIANTS TypeOK Bounded\n')
            (bad_specs / 'Bad.tla').write_text(
                '---- MODULE Bad ----\n'
                'EXTENDS Integers\n'
                'VARIABLE x\n'
                'Min(a, b) == IF a < b THEN a ELSE b\n'
                'Init == x = 0\n'
                'Next == x\' = Min(x + 1, 2)\n'
                'TypeOK == x \\in 0..2\n'
                'Bounded == x <= 2\n'
                '====\n'
            )
            (bad_specs / 's_bad.cfg').write_text('INIT Init\nNEXT Next\nINVARIANTS TypeOK Bounded\n')

            lint = Path(ROOT) / 'tools' / 'spec_lint.py'
            p_good = subprocess.run([sys.executable, '-I', str(lint), '--root', str(root), '--strict', 'good'], capture_output=True, text=True)
            self.assertEqual(p_good.returncode, 0, p_good.stdout + p_good.stderr)

            p_bad = subprocess.run([sys.executable, '-I', str(lint), '--root', str(root), '--strict', 'bad'], capture_output=True, text=True)
            self.assertEqual(p_bad.returncode, 1, p_bad.stdout + p_bad.stderr)
            self.assertIn('[dup-shared-op]', p_bad.stdout)
            self.assertIn('`Min`', p_bad.stdout)

    def test_check_regenerates_stale_cfg_and_rejects_missing_cfg(self):
        with tempfile.TemporaryDirectory() as directory:
            root, _ = self._make_fake_repo(directory)
            specs = root / 'models' / 'demo' / 'specs'
            cfg = specs / 'S_ok.cfg'
            cfgs = root / 'models' / 'demo' / 'cfgs.py'
            cfg.write_text('STALE CONTENT\n')
            old = time.time() - 10
            os.utime(cfg, (old, old))
            os.utime(cfgs, (old + 5, old + 5))
            env = dict(os.environ, TLA_OUT=str(root / 'out'), TLA2TOOLS=str(root / 'tools' / 'tla2tools.jar'), CHECKER='tlac', CHECK_CAP='10')
            script = str(root / 'tools' / 'check' / 'check.py')
            p = subprocess.run([sys.executable, '-I', script, 'demo', 'S_ok'], env=env, capture_output=True, text=True)
            self.assertEqual(p.returncode, 0, p.stdout + p.stderr)
            self.assertEqual(cfg.read_text(), 'INIT Init\nNEXT Next\n')

            p2 = subprocess.run([sys.executable, '-I', script, 'demo', 'S_missing'], env=env, capture_output=True, text=True)
            self.assertEqual(p2.returncode, 1)
            self.assertIn('demo S_missing: not generated', p2.stdout + p2.stderr)


class LinkShTest(unittest.TestCase):
    def _make_fake_link_repo(self, directory, include_fuzz_lean=False):
        root = Path(directory)
        tools = root / 'tools'
        link_dir = root / ('lean' if include_fuzz_lean else 'models') / 'demo' / 'link'
        tools.mkdir(parents=True)
        link_dir.mkdir(parents=True)
        shutil.copy2(Path(ROOT) / 'tools' / 'link.sh', tools / 'link.sh')
        shutil.copy2(Path(ROOT) / 'tools' / 'env.sh', tools / 'env.sh')
        (link_dir / 'configs.txt').write_text(
            'base link match\n'
            '\n'
            'dup cal mismatch MUT=first\n'
            'dup cal mismatch MUT=second\n'
            'tail link match'
        )
        if not include_fuzz_lean:
            (root / 'models' / 'demo' / 'cfgs.py').write_text(
                f'from pathlib import Path\n'
                f'Path({str(root / "cfgs.log")!r}).open("a").write("cfgs\\n")\n'
            )
        build_log = root / 'build.log'
        run_log = root / 'run.log'
        if include_fuzz_lean:
            fuzz_bin = root / 'out' / 'demo' / 'demo_fuzz_lean'
            write_executable(
                link_dir / 'fuzz_build.sh',
                '#!/bin/bash\n'
                f'echo "fuzz_build" >> "{build_log}"\n'
                f'mkdir -p "{root / "out" / "demo"}"\n'
                f'cat > "{fuzz_bin}" <<\'EOF\'\n'
                '#!/bin/bash\n'
                f'echo "fuzz:MODE=${{FUZZ_MODE:-}}:MUT=${{MUT:-}}:ASAN=${{ASAN_OPTIONS:-}}" >> "{run_log}"\n'
                'if [ -n "${MUT:-}" ]; then\n'
                '  if [ -n "${FAKE_CRASH_ONLY:-}" ]; then\n'
                '    echo "ERROR: AddressSanitizer: heap-buffer-overflow"\n'
                '  elif [ -n "${FAKE_ALLOC_MISMATCH:-}" ]; then\n'
                '    echo "ERROR: AddressSanitizer: alloc-dealloc-mismatch"\n'
                '  elif [ -n "${FAKE_LOWER_MISMATCH:-}" ]; then\n'
                '    echo "BNB status mismatch: core=0 lean=1"\n'
                '  else\n'
                '    echo "MISMATCH in demo: core_len=4 lean_len=5"\n'
                '  fi\n'
                '  echo "Done 12 runs in 1 second(s)"\n'
                '  exit 1\n'
                'fi\n'
                'echo "Done 42 runs in 1 second(s)"\n'
                'exit 0\n'
                'EOF\n'
                f'chmod +x "{fuzz_bin}"\n'
                f'echo "{fuzz_bin}"\n',
            )
        if not include_fuzz_lean:
            write_executable(link_dir / 'fuzz_tlac_build.sh', '#!/bin/bash\nexit 0\n')
            write_executable(
                tools / 'fuzz_tlac.sh',
                '#!/bin/bash\n'
                'N=$3\n'
                f'echo "bfs:$N:MUT=${{MUT:-}}:CHECKER=${{CHECKER:-}}:CFGS=${{LINK_CFGS_READY:-}}" >> "{run_log}"\n'
                'if [ -n "${MUT:-}" ]; then\n'
                '  echo "tlac-bfs-link: behaviours=5 states=10 mismatches=1 ok"\n'
                '  exit 1\n'
                'elif [ -n "${FORCE_FAIL_RC:-}" ]; then\n'
                '  echo "tlac-bfs-link: behaviours=5 states=10 mismatches=0 ok"\n'
                '  exit 1\n'
                'else\n'
                '  echo "tlac-bfs-link: behaviours=5 states=10 mismatches=0 ok"\n'
                '  exit 0\n'
                'fi\n',
            )
        return root, build_log, run_log

    def _clean_env(self, root, **extra):
        env = dict(os.environ, TLA_OUT=str(root / 'out'))
        for var in ('LINK_ROW', 'LINK_KINDS', 'LINK_CFG_JOBS', 'LINK_JOBS', 'LINK_CAP', 'LINK_NO_REBUILD', 'CHECKER'):
            env.pop(var, None)
        env.update(extra)
        return env

    def test_calibration_selectors_do_not_leak(self):
        with tempfile.TemporaryDirectory() as directory:
            root, _, run_log = self._make_fake_link_repo(directory)
            script = str(root / 'tools' / 'link.sh')
            for row, expected in [('1', ''), ('3', 'first'), ('4', 'second')]:
                env = self._clean_env(root, LINK_ROW=row, MUT='inherited', CHECKER='tlc')
                p = subprocess.run(['bash', script, 'demo'], env=env, capture_output=True, text=True)
                self.assertEqual(p.returncode, 0, p.stdout + p.stderr)
                self.assertIn(f':MUT={expected}:CHECKER=tlc:', run_log.read_text().splitlines()[-1])
            run_log.unlink()
            p = subprocess.run(['bash', script, 'demo'], env=self._clean_env(root, MUT='inherited'), capture_output=True, text=True)
            self.assertEqual(p.returncode, 0, p.stdout + p.stderr)
            self.assertEqual(sorted(line.split(':CHECKER=')[0] for line in run_log.read_text().splitlines()), [
                'bfs:base:MUT=', 'bfs:dup:MUT=first', 'bfs:dup:MUT=second', 'bfs:tail:MUT=',
            ])

    def test_row_selection_duplicates_and_log_isolation(self):
        with tempfile.TemporaryDirectory() as directory:
            root, build_log, run_log = self._make_fake_link_repo(directory)
            script = str(root / 'tools' / 'link.sh')

            p = subprocess.run(['bash', script, 'demo'], env=self._clean_env(root, LINK_CFG_JOBS='2'), capture_output=True, text=True)
            self.assertEqual(p.returncode, 0, p.stdout + p.stderr)
            lines = run_log.read_text().splitlines()
            self.assertEqual(len(lines), 4)
            self.assertEqual(sorted(line.split(':CFGS=')[0] for line in lines), [
                'bfs:base:MUT=:CHECKER=',
                'bfs:dup:MUT=first:CHECKER=',
                'bfs:dup:MUT=second:CHECKER=',
                'bfs:tail:MUT=:CHECKER=',
            ])
            self.assertTrue(all(line.endswith(':CFGS=1') for line in lines))
            self.assertFalse(build_log.exists())
            logs = root / 'out' / 'demo' / 'link-logs'
            for expected in ('1-base.log', '3-dup.log', '4-dup.log', '5-tail.log'):
                self.assertTrue((logs / expected).is_file(), expected)

            run_log.unlink()
            p3 = subprocess.run(['bash', script, 'demo', 'dup'], env=self._clean_env(root, LINK_ROW='3', CHECKER='tlc'), capture_output=True, text=True)
            self.assertEqual(p3.returncode, 0, p3.stdout + p3.stderr)
            self.assertEqual(run_log.read_text().splitlines(), ['bfs:dup:MUT=first:CHECKER=tlc:CFGS='])
            self.assertIn('PASS dup cal mismatch MUT=first', p3.stdout)
            self.assertTrue((logs / '3-dup.log').is_file())

            run_log.unlink()
            p4 = subprocess.run(['bash', script, 'demo', 'dup'], env=self._clean_env(root, LINK_ROW='4'), capture_output=True, text=True)
            self.assertEqual(p4.returncode, 0, p4.stdout + p4.stderr)
            self.assertEqual(run_log.read_text().splitlines(), ['bfs:dup:MUT=second:CHECKER=:CFGS='])
            self.assertIn('PASS dup cal mismatch MUT=second', p4.stdout)
            self.assertTrue((logs / '3-dup.log').is_file())
            self.assertTrue((logs / '4-dup.log').is_file())

            run_log.unlink()
            p5 = subprocess.run(['bash', script, 'demo'], env=self._clean_env(root, LINK_ROW='5', LINK_CFG_JOBS='1'), capture_output=True, text=True)
            self.assertEqual(p5.returncode, 0, p5.stdout + p5.stderr)
            self.assertEqual(run_log.read_text().splitlines(), ['bfs:tail:MUT=:CHECKER=:CFGS='])

    def test_row_selection_errors_fail_before_build(self):
        with tempfile.TemporaryDirectory() as directory:
            root, build_log, run_log = self._make_fake_link_repo(directory)
            script = str(root / 'tools' / 'link.sh')

            for bad in ('0', '-1', 'abc', ' ', '01', '1 2', '+1', '1.5'):
                p = subprocess.run(['bash', script, 'demo'], env=self._clean_env(root, LINK_ROW=bad), capture_output=True, text=True)
                self.assertEqual(p.returncode, 2, bad)
                self.assertIn('invalid LINK_ROW', p.stderr)

            for bad in ('0', '-1', 'abc', ' '):
                p = subprocess.run(['bash', script, 'demo'], env=self._clean_env(root, LINK_CFG_JOBS=bad), capture_output=True, text=True)
                self.assertEqual(p.returncode, 2, bad)
                self.assertIn('invalid LINK_CFG_JOBS', p.stderr)

            for args, extra in (
                (['demo'], {'LINK_ROW': '2'}),
                (['demo'], {'LINK_ROW': '6'}),
                (['demo'], {'LINK_ROW': '99999999999999999999999999'}),
                (['demo', 'base'], {'LINK_ROW': '3'}),
                (['demo'], {'LINK_ROW': '3', 'LINK_KINDS': 'link'}),
                (['demo', 'missing'], {'LINK_ROW': '3'}),
            ):
                p = subprocess.run(['bash', script, *args], env=self._clean_env(root, **extra), capture_output=True, text=True)
                self.assertEqual(p.returncode, 1, (args, extra, p.stdout, p.stderr))
                self.assertIn(f'no selected configuration at row {extra["LINK_ROW"]}', p.stdout)

            p_empty = subprocess.run(['bash', script, 'demo', ''], env=self._clean_env(root), capture_output=True, text=True)
            self.assertEqual(p_empty.returncode, 1)
            self.assertIn('not in demo/link/configs.txt', p_empty.stdout)

            self.assertFalse(build_log.exists())
            self.assertFalse(run_log.exists())

    def test_row_selection_with_mixed_valid_and_missing_arg_and_bfs_mode(self):
        with tempfile.TemporaryDirectory() as directory:
            root, build_log, run_log = self._make_fake_link_repo(directory)
            script = str(root / 'tools' / 'link.sh')

            p = subprocess.run(['bash', script, 'demo', 'dup', 'missing'], env=self._clean_env(root, LINK_ROW='3'), capture_output=True, text=True)
            self.assertEqual(p.returncode, 1, p.stdout + p.stderr)
            self.assertIn('FAIL missing | not in demo/link/configs.txt', p.stdout)
            self.assertIn('PASS dup cal mismatch MUT=first', p.stdout)
            self.assertEqual(run_log.read_text().splitlines(), ['bfs:dup:MUT=first:CHECKER=:CFGS='])
            self.assertFalse(build_log.exists())

    def test_link_fuzz_tlac_dispatch_and_rc_check(self):
        with tempfile.TemporaryDirectory() as directory:
            root, build_log, run_log = self._make_fake_link_repo(directory)
            script = str(root / 'tools' / 'link.sh')

            p = subprocess.run(['bash', script, 'demo'], env=self._clean_env(root, LINK_CFG_JOBS='2'), capture_output=True, text=True)
            self.assertEqual(p.returncode, 0, p.stdout + p.stderr)
            self.assertIn('PASS base link match', p.stdout)
            self.assertIn('PASS dup cal mismatch MUT=first', p.stdout)
            self.assertIn('PASS tail link match', p.stdout)
            self.assertEqual(sorted(run_log.read_text().splitlines()), [
                'bfs:base:MUT=:CHECKER=:CFGS=1',
                'bfs:dup:MUT=first:CHECKER=:CFGS=1',
                'bfs:dup:MUT=second:CHECKER=:CFGS=1',
                'bfs:tail:MUT=:CHECKER=:CFGS=1',
            ])
            self.assertFalse(build_log.exists())

            p_rc = subprocess.run(['bash', script, 'demo', 'base'], env=self._clean_env(root, FORCE_FAIL_RC='1'), capture_output=True, text=True)
            self.assertEqual(p_rc.returncode, 1)
            self.assertIn('FAIL base link match', p_rc.stdout)

    def test_mutate_fuzz_tlac_helpers(self):
        sys.path.insert(0, os.path.join(ROOT, 'tools'))
        import mutate
        self.assertEqual(
            mutate.parse_bfs_summary('tlac-bfs-link: states=27 edges=50 behaviours=25 skipped=0 compared=121 mismatches=0 depth=5 truncated=0 rc=0 time=0.024s\n'),
            (25, 0),
        )
        self.assertEqual(
            mutate.parse_bfs_summary('tlac-bfs-link: states=24 edges=40 behaviours=1 skipped=0 compared=3 mismatches=1 depth=5 truncated=0 rc=1 time=0.001s\n'),
            (1, 1),
        )
        self.assertIsNone(mutate.parse_bfs_summary('no summary here\n'))
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            link_dir = root / 'models' / 'demo' / 'link'
            link_dir.mkdir(parents=True)
            (root / 'models' / 'demo' / 'scope').write_text('linked foo.cpp Bar\n')
            (link_dir / 'configs.txt').write_text(
                'L_a link match\n'
                'L_b cal mismatch\n'
                'L_c link match\n'
            )
            self.assertFalse(mutate.has_fuzz_tlac(str(root), 'demo'))
            (link_dir / 'fuzz_tlac_build.sh').write_text('#!/bin/bash\n')
            self.assertEqual(mutate.default_configs_from_txt(str(root / 'models' / 'demo')), ['L_a', 'L_c'])
            self.assertTrue(mutate.has_fuzz_tlac(str(root), 'demo'))
            self.assertEqual(mutate.discover_models(str(root)), [('demo', 'fuzz_tlac', 'models/demo')])

    def test_link_fuzz_lean_dispatch_and_mode_env(self):
        with tempfile.TemporaryDirectory() as directory:
            root, build_log, run_log = self._make_fake_link_repo(directory, include_fuzz_lean=True)
            link_dir = root / 'lean' / 'demo' / 'link'
            (link_dir / 'configs.txt').write_text(
                'sanity link match FUZZ_MODE=sanity\n'
                'interpret link match FUZZ_MODE=interpret\n'
                'bad_mut cal mismatch MUT=1\n'
            )
            script = str(root / 'tools' / 'link.sh')
            p = subprocess.run(['bash', script, 'demo'], env=self._clean_env(root, LINK_CFG_JOBS='2', FUZZ_LINK_SECS='1'), capture_output=True, text=True)
            self.assertEqual(p.returncode, 0, p.stdout + p.stderr)
            self.assertIn('PASS sanity link match FUZZ_MODE=sanity | sanity | runs 42 | mismatches 0', p.stdout)
            self.assertIn('PASS interpret link match FUZZ_MODE=interpret | interpret | runs 42 | mismatches 0', p.stdout)
            self.assertIn('PASS bad_mut cal mismatch MUT=1 | bad_mut | runs 12 | mismatches 1', p.stdout)
            self.assertEqual(build_log.read_text().splitlines(), ['fuzz_build'])
            self.assertEqual(sorted(run_log.read_text().splitlines()), [
                'fuzz:MODE=:MUT=1:ASAN=detect_leaks=0',
                'fuzz:MODE=interpret:MUT=:ASAN=detect_leaks=0',
                'fuzz:MODE=sanity:MUT=:ASAN=detect_leaks=0',
            ])

            p_lower = subprocess.run(
                ['bash', script, 'demo', 'bad_mut'],
                env=self._clean_env(root, LINK_CFG_JOBS='1', FUZZ_LINK_SECS='1', FAKE_LOWER_MISMATCH='1'),
                capture_output=True,
                text=True,
            )
            self.assertEqual(p_lower.returncode, 0, p_lower.stdout + p_lower.stderr)
            self.assertIn('PASS bad_mut cal mismatch MUT=1 | bad_mut | runs 12 | mismatches 1', p_lower.stdout)

            p_crash = subprocess.run(
                ['bash', script, 'demo', 'bad_mut'],
                env=self._clean_env(root, LINK_CFG_JOBS='1', FUZZ_LINK_SECS='1', FAKE_CRASH_ONLY='1'),
                capture_output=True,
                text=True,
            )
            self.assertEqual(p_crash.returncode, 1, p_crash.stdout + p_crash.stderr)
            self.assertIn('FAIL bad_mut cal mismatch MUT=1 | bad_mut | runs 12 | crash exit 1 (no mismatch marker)', p_crash.stdout)

            p_alloc = subprocess.run(
                ['bash', script, 'demo', 'bad_mut'],
                env=self._clean_env(root, LINK_CFG_JOBS='1', FUZZ_LINK_SECS='1', FAKE_ALLOC_MISMATCH='1'),
                capture_output=True,
                text=True,
            )
            self.assertEqual(p_alloc.returncode, 1, p_alloc.stdout + p_alloc.stderr)
            self.assertIn('FAIL bad_mut cal mismatch MUT=1 | bad_mut | runs 12 | crash exit 1 (no mismatch marker)', p_alloc.stdout)

    def test_components_discovery_tla_library_and_instance(self):
        jar = os.environ.get('TLA2TOOLS') or str(Path(ROOT) / 'tools' / 'tla2tools.jar')
        if not os.path.isfile(jar):
            self.skipTest('tla2tools.jar not found')
        sys.path.insert(0, os.path.join(ROOT, 'tools'))
        import mutate
        import spec_lint
        import tlcmod
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            tools = root / 'tools'
            check_dir = tools / 'check'
            lib_dir = root / 'lib'
            check_dir.mkdir(parents=True)
            lib_dir.mkdir(parents=True)
            for fn in ('link.sh', 'fuzz_tlac.sh', 'tlcmod.py', 'env.sh', 'repo.py'):
                shutil.copy2(Path(ROOT) / 'tools' / fn, tools / fn)
            for fn in ('check.py', 'cfgmeta.py'):
                shutil.copy2(Path(ROOT) / 'tools' / 'check' / fn, check_dir / fn)
            (check_dir / 'expected.tsv').write_text(
                'model\tconfig\tverdict\tname\n'
                'alpha\ts_a\tpass\t\n'
                'alpha\ts_if\tpass\t\n'
                'client\ts_c\tpass\t\n'
            )
            tlac_dir = tools / 'tlac'
            tlac_dir.mkdir(parents=True)
            for item in (Path(ROOT) / 'tools' / 'tlac').iterdir():
                if item.name in ('tlac.sh', 'build_cache.sh', 'tlac_client.c', 'rt') or item.suffix == '.java':
                    os.symlink(item, tlac_dir / item.name)
            (lib_dir / 'Util.tla').write_text(
                '---- MODULE Util ----\n'
                'EXTENDS Integers\n'
                'Min(a, b) == IF a <= b THEN a ELSE b\n'
                '====\n'
            )

            comp_z = root / 'components' / 'zeta' / 'specs'
            comp_a = root / 'components' / 'alpha' / 'specs'
            comp_z.mkdir(parents=True)
            comp_a.mkdir(parents=True)
            (comp_z / 'Zeta_If.tla').write_text(
                '---- MODULE Zeta_If ----\n'
                'ZetaZero(v) == v = 0\n'
                '====\n'
            )
            (comp_z / 'Zeta.tla').write_text(
                '---- MODULE Zeta ----\n'
                'EXTENDS Integers, Zeta_If\n'
                'VARIABLE z\n'
                'Init == z = 0\n'
                'Next == z\' = z\n'
                'TypeOK == z \\in {0}\n'
                'Inv == ZetaZero(z)\n'
                '====\n'
            )
            (comp_z / 's_z.cfg').write_text('INIT Init\nNEXT Next\nINVARIANTS TypeOK Inv\n')
            (comp_a / 'Alpha.tla').write_text(
                '---- MODULE Alpha ----\n'
                'EXTENDS Integers, Util\n'
                'CONSTANT Lim\n'
                'VARIABLE x\n'
                'Init == x = 0\n'
                'Next == x\' = Min(x + 1, Lim)\n'
                'TypeOK == x \\in 0..Lim\n'
                'Bounded == x <= Lim\n'
                '====\n'
            )
            (comp_a / 'Alpha_If.tla').write_text(
                '---- MODULE Alpha_If ----\n'
                'EXTENDS Integers\n'
                'CONSTANT Lim\n'
                'VARIABLE x\n'
                'StepCap(v) == IF v < Lim THEN v + 1 ELSE Lim\n'
                'AtCap == x = Lim\n'
                '====\n'
            )
            (comp_a / 's_a.cfg').write_text('CONSTANT Lim = 2\nINIT Init\nNEXT Next\nINVARIANTS TypeOK Bounded\n')
            (root / 'components' / 'alpha' / 'cfgs.py').write_text(
                'from pathlib import Path\n'
                's = Path(__file__).parent / "specs"\n'
                '(s / "s_a.cfg").write_text("CONSTANT Lim = 2\\nINIT Init\\nNEXT Next\\nINVARIANTS TypeOK Bounded\\n")\n'
                '(s / "s_if.cfg").write_text("CONSTANT Lim = 2\\nINIT Init\\nNEXT Next\\nINVARIANT RefOk\\n")\n'
                '(s / "AlphaRef.tla").write_text("---- MODULE AlphaRef ----\\nEXTENDS Alpha\\nAIf == INSTANCE Alpha_If WITH Lim <- Lim, x <- x\\nRefOk == AIf!AtCap => (x = Lim) /\\\\ (AIf!StepCap(x) <= Lim)\\n====\\n")\n'
                'print("Alpha:s_a AlphaRef:s_if")\n'
            )
            comp_link = root / 'components' / 'alpha' / 'link'
            comp_link.mkdir(parents=True)
            (comp_link / 'configs.txt').write_text('s_a link match\n')
            write_executable(comp_link / 'fuzz_tlac_build.sh', '#!/bin/bash\nexit 0\n')
            (root / 'components' / 'alpha' / 'scope').write_text('linked txrequest.cpp Foo\n')

            model_m = root / 'models' / 'client' / 'specs'
            model_m.mkdir(parents=True)
            (model_m / 'Client.tla').write_text(
                '---- MODULE Client ----\n'
                'EXTENDS Integers\n'
                'CONSTANT Cap\n'
                'VARIABLE c\n'
                'A == INSTANCE Alpha_If WITH Lim <- Cap, x <- c\n'
                'Init == c = 0\n'
                'Next == c\' = A!StepCap(c)\n'
                'TypeOK == c \\in 0..Cap\n'
                'Safe == c <= Cap /\\ (A!AtCap => c = Cap)\n'
                '====\n'
            )
            (model_m / 's_c.cfg').write_text('CONSTANT Cap = 3\nINIT Init\nNEXT Next\nINVARIANTS TypeOK Safe\n')
            (root / 'models' / 'client' / 'cfgs.py').write_text(
                'from pathlib import Path\n'
                '(Path(__file__).parent / "specs" / "s_c.cfg").write_text("CONSTANT Cap = 3\\nINIT Init\\nNEXT Next\\nINVARIANTS TypeOK Safe\\n")\n'
            )

            with mock.patch.dict(os.environ, {'TLA_LIBRARY': ''}):
                expected_lib = [str(lib_dir), str(comp_a), str(comp_z)]
                self.assertEqual(tlcmod.lib_dirs(str(root)), expected_lib)
                lib_mods = tlcmod.load_lib_mods(str(root))
                self.assertEqual(tlcmod.pick(str(model_m), str(model_m / 's_c.cfg'), lib_mods=lib_mods), ['Client'])
            self.assertEqual(mutate.repo.model_dir('alpha', str(root)), str(root / 'components' / 'alpha'))
            self.assertTrue(mutate.has_fuzz_tlac(str(root), 'alpha'))
            self.assertEqual(spec_lint.list_models(str(root)), ['alpha', 'client', 'zeta'])

            env = dict(os.environ, TLA_OUT=str(root / 'out'), TLA2TOOLS=jar, CHECKER='tlac', TLAC_NO_DAEMON='1', CHECK_CAP='60')
            env.pop('TLA_LIBRARY', None)
            env.pop('BITCOIN_SRC', None)
            env.pop('BITCOIN_CORE', None)

            p_comp = subprocess.run([sys.executable, '-I', str(check_dir / 'check.py'), 'alpha', 's_a'], env=env, capture_output=True, text=True)
            self.assertEqual(p_comp.returncode, 0, p_comp.stdout + p_comp.stderr)
            self.assertIn('3 distinct states found', (root / 'out' / 'alpha' / 'check-all.txt').read_text())

            p_mod = subprocess.run([sys.executable, '-I', str(check_dir / 'check.py'), 'client', 's_c'], env=env, capture_output=True, text=True)
            self.assertEqual(p_mod.returncode, 0, p_mod.stdout + p_mod.stderr)
            self.assertIn('4 distinct states found', (root / 'out' / 'client' / 'check-all.txt').read_text())

            p_lint_ok = subprocess.run([sys.executable, '-I', str(Path(ROOT) / 'tools' / 'spec_lint.py'), '--root', str(root), '--strict'], env=env, capture_output=True, text=True)
            self.assertEqual(p_lint_ok.returncode, 0, p_lint_ok.stdout + p_lint_ok.stderr)

            bad_m = root / 'models' / 'cross' / 'specs'
            bad_m.mkdir(parents=True)
            (bad_m / 'Cross.tla').write_text(
                '---- MODULE Cross ----\n'
                'EXTENDS Client\n'
                '====\n'
            )
            p_cross = subprocess.run([sys.executable, '-I', str(Path(ROOT) / 'tools' / 'spec_lint.py'), '--root', str(root), '--strict', 'cross'], env=env, capture_output=True, text=True)
            self.assertEqual(p_cross.returncode, 1, p_cross.stdout + p_cross.stderr)
            self.assertIn('[cross-model-extends]', p_cross.stdout)

            (root / 'components' / 'zeta' / 'scope').write_text('linked missing.cpp Bar\n')
            p_scope = subprocess.run([sys.executable, '-I', str(Path(ROOT) / 'tools' / 'spec_lint.py'), '--root', str(root), '--strict', 'zeta'], env=env, capture_output=True, text=True)
            self.assertEqual(p_scope.returncode, 1, p_scope.stdout + p_scope.stderr)
            self.assertIn('[scope-unbacked]', p_scope.stdout)

            (comp_z / 'Zeta.tla').write_text(
                '---- MODULE Zeta ----\n'
                'EXTENDS Integers\n'
                'VARIABLE z\n'
                'Min(a, b) == IF a < b THEN a ELSE b\n'
                'Init == z = 0\n'
                'Next == z\' = Min(z, 0)\n'
                'TypeOK == z \\in {0}\n'
                'Inv == z = 0\n'
                '====\n'
            )
            p_dup = subprocess.run([sys.executable, '-I', str(Path(ROOT) / 'tools' / 'spec_lint.py'), '--root', str(root), '--strict', 'zeta'], env=env, capture_output=True, text=True)
            self.assertEqual(p_dup.returncode, 1, p_dup.stdout + p_dup.stderr)
            self.assertIn('[dup-shared-op]', p_dup.stdout)


class TlcAllFixTest(unittest.TestCase):
    def _make_repo(self, directory):
        root = Path(directory)
        tools = root / 'tools'
        check_dir = tools / 'check'
        tlac = tools / 'tlac'
        rt = tlac / 'rt'
        specs = root / 'models' / 'demo' / 'specs'
        comp_specs = root / 'components' / 'alpha' / 'specs'
        check_dir.mkdir(parents=True)
        rt.mkdir(parents=True)
        specs.mkdir(parents=True)
        comp_specs.mkdir(parents=True)
        shutil.copy2(Path(ROOT) / 'tools' / 'check' / 'check.py', check_dir / 'check.py')
        shutil.copy2(Path(ROOT) / 'tools' / 'check' / 'cfgmeta.py', check_dir / 'cfgmeta.py')
        shutil.copy2(Path(ROOT) / 'tools' / 'repo.py', tools / 'repo.py')
        shutil.copy2(Path(ROOT) / 'tools' / 'tlcmod.py', tools / 'tlcmod.py')
        (check_dir / 'expected.tsv').write_text('model\tconfig\tverdict\tname\ndemo\tS_ok\tpass\t\n')
        (tools / 'tla2tools.jar').write_text('jar-v1')
        (tlac / 'Tlac.java').write_text('class Tlac {}')
        (tlac / 'TlacExpr.java').write_text('class TlacExpr {}')
        (rt / 'tlac.c').write_text('')
        (comp_specs / 'Alpha.tla').write_text('---- MODULE Alpha ----\nOp == 1\n====\n')
        (specs / 'Demo.tla').write_text('---- MODULE Demo ----\nInit == TRUE\nNext == TRUE\n====\n')
        (root / 'models' / 'demo' / 'cfgs.py').write_text(
            'from pathlib import Path\n'
            'p = Path(__file__).parent / "specs" / "S_ok.cfg"\n'
            'p.write_text("INIT Init\\nNEXT Next\\n")\n'
            'print("Demo:S_ok")\n'
        )
        log = root / 'calls.log'
        write_executable(
            tlac / 'tlac.sh',
            '#!/bin/bash\n'
            f'echo "tlac:$*:BUILD=${{TLAC_BUILD_ONLY:-}}:RUN=${{TLAC_RUN_ONLY:-}}:SKIP_GC=${{TLAC_SKIP_GC:-}}:WC=${{TLAC_WORK_CYCLE:-}}" >> "{log}"\n'
            'if [ -n "$TLAC_BUILD_ONLY" ]; then\n'
            '  if [ "${FAKE_REFUSE_BUILD:-}" = "$3" ]; then\n'
            '    echo "$3 | refused | refused: unsupported | ? | trace 0 states"\n'
            '    exit 4\n'
            '  fi\n'
            '  echo "$3 | built | ok"\n'
            '  exit 0\n'
            'fi\n'
            'mkdir -p "$TLA_OUT/tlac/$1/$3"\n'
            'echo "tlac output for $1/$3" > "$TLA_OUT/tlac/$1/$3/$3.out"\n'
            'case "${FAKE_MODE:-ok}" in\n'
            '  ok)\n'
            '    echo "$3 | exit 0 | Model checking completed. No error has been found. | 1 distinct states found | trace 0 states"\n'
            '    exit 0\n'
            '    ;;\n'
            '  viol)\n'
            '    echo "$3 | exit 12 | Invariant Inv is violated | 5 distinct states found | trace 2 states"\n'
            '    exit 12\n'
            '    ;;\n'
            '  cap)\n'
            '    echo "$3 | exit 124 | capped at 10s | 5 distinct states found | trace 0 states"\n'
            '    exit 124\n'
            '    ;;\n'
            '  err)\n'
            '    echo "$3 | exit 7 | Error: oracle mismatch | 5 distinct states found | trace 0 states"\n'
            '    exit 7\n'
            '    ;;\n'
            '  refuse)\n'
            '    echo "$3 | refused | refused: unsupported | ? | trace 0 states"\n'
            '    exit 4\n'
            '    ;;\n'
            '  refuse_sym)\n'
            '    echo "$3 | refused | refused: SYMMETRY with temporal properties | ? | trace 0 states"\n'
            '    exit 4\n'
            '    ;;\n'
            '  stopped)\n'
            '    echo "$3 | exit 0 | Stopped at state limit (7 distinct states) | 7 distinct states found | trace 0 states"\n'
            '    exit 0\n'
            '    ;;\n'
            '  zero)\n'
            '    echo "$3 | exit 0 | Model checking completed. No error has been found. | 0 distinct states found | trace 0 states"\n'
            '    exit 0\n'
            '    ;;\n'
            'esac\n',
        )
        fake_bin = root / 'fake_bin'
        fake_bin.mkdir()
        write_executable(
            fake_bin / 'java',
            '#!/bin/bash\n'
            f'echo "java:$*" >> "{log}"\n'
            'echo "Model checking completed. No error has been found."\n'
            'echo "1 distinct states found"\n'
            'exit 0\n',
        )
        return root, log, fake_bin

    def _base_env(self, root, fake_bin, **extra):
        env = dict(
            os.environ,
            TLA_OUT=str(root / 'out'),
            TLA2TOOLS=str(root / 'tools' / 'tla2tools.jar'),
            CHECK_CAP='10',
            PATH=f'{fake_bin}:{os.environ.get("PATH", "")}',
        )
        for var in (
            'CHECKER', 'FRESH', 'TLAC_MAX', 'TLAC_NOFAST',
            'TLAC_STATS', 'TLAC_COUNT', 'TLAC_ORACLE', 'TLAC_DISK',
            'TLAC_DISK_MEM', 'TLAC_DUMP_DOT', 'TLAC_BUILD_JOBS',
            'TLAC_WORK_CYCLE', 'TLAC_WORK_MACRO', 'TLAC_WORK_ACTION',
            'TLAC_MAX_STATES', 'TLAC_MAX_DEPTH', 'TLAC_TIMEOUT_SEC',
            'FAKE_MODE', 'FAKE_REFUSE_BUILD',
        ):
            env.pop(var, None)
        env.update(extra)
        return env

    def test_tlc_all_bn_variable_checker_cache_java_and_work_env(self):
        with tempfile.TemporaryDirectory() as directory:
            root, log, fake_bin = self._make_repo(directory)
            script = str(root / 'tools' / 'check' / 'check.py')
            sum_file = root / 'out' / 'demo' / 'check-all.txt'

            p_tlc = subprocess.run([sys.executable, '-I', script, 'demo'], env=self._base_env(root, fake_bin, CHECKER='tlc'), capture_output=True, text=True)
            self.assertEqual(p_tlc.returncode, 0, p_tlc.stdout + p_tlc.stderr)
            self.assertNotIn('| unchanged', sum_file.read_text())
            calls = log.read_text().splitlines()
            self.assertFalse(any(c.startswith('tlac:') for c in calls), calls)
            self.assertTrue(any(c.startswith('java:') for c in calls), calls)
            self.assertTrue((root / 'out' / 'demo' / '.tlc-S_ok.key').is_file())

            log.unlink()
            p_tlac = subprocess.run([sys.executable, '-I', script, 'demo'], env=self._base_env(root, fake_bin, CHECKER='tlac'), capture_output=True, text=True)
            self.assertEqual(p_tlac.returncode, 0, p_tlac.stdout + p_tlac.stderr)
            self.assertNotIn('| unchanged', sum_file.read_text())
            self.assertEqual((root / 'out' / 'demo' / 'S_ok.out').read_text().strip(), 'tlac output for demo/S_ok')

            p_cached = subprocess.run([sys.executable, '-I', script, 'demo'], env=self._base_env(root, fake_bin, CHECKER='tlac'), capture_output=True, text=True)
            self.assertEqual(p_cached.returncode, 0, p_cached.stdout + p_cached.stderr)
            self.assertIn('| unchanged', sum_file.read_text())

            (root / 'tools' / 'tlac' / 'TlacExpr.java').write_text('class TlacExpr { int x; }')
            p_java = subprocess.run([sys.executable, '-I', script, 'demo'], env=self._base_env(root, fake_bin, CHECKER='tlac'), capture_output=True, text=True)
            self.assertEqual(p_java.returncode, 0, p_java.stdout + p_java.stderr)
            self.assertNotIn('| unchanged', sum_file.read_text())

            p_work = subprocess.run(
                [sys.executable, '-I', script, 'demo'],
                env=self._base_env(root, fake_bin, CHECKER='tlac', TLAC_WORK_CYCLE='W/C'),
                capture_output=True,
                text=True,
            )
            self.assertEqual(p_work.returncode, 0, p_work.stdout + p_work.stderr)
            self.assertNotIn('| unchanged', sum_file.read_text())

    def test_tlc_all_exit_codes_and_refused_fallback(self):
        with tempfile.TemporaryDirectory() as directory:
            root, log, fake_bin = self._make_repo(directory)
            script = str(root / 'tools' / 'check' / 'check.py')
            expected = root / 'tools' / 'check' / 'expected.tsv'

            expected.write_text('model\tconfig\tverdict\tname\ndemo\tS_ok\tinvariant\tInv\n')
            p_viol = subprocess.run(
                [sys.executable, '-I', script, 'demo'],
                env=self._base_env(root, fake_bin, CHECKER='tlac', FRESH='1', FAKE_MODE='viol'),
                capture_output=True,
                text=True,
            )
            self.assertEqual(p_viol.returncode, 0, p_viol.stdout + p_viol.stderr)
            self.assertIn('demo S_ok: ok: bug Inv', p_viol.stdout)

            expected.write_text('model\tconfig\tverdict\tname\ndemo\tS_ok\tpass\t\n')
            p_cap = subprocess.run(
                [sys.executable, '-I', script, 'demo'],
                env=self._base_env(root, fake_bin, CHECKER='tlac', FRESH='1', FAKE_MODE='cap'),
                capture_output=True,
                text=True,
            )
            self.assertEqual(p_cap.returncode, 1, p_cap.stdout + p_cap.stderr)
            self.assertIn('capped', p_cap.stdout)

            p_err = subprocess.run(
                [sys.executable, '-I', script, 'demo'],
                env=self._base_env(root, fake_bin, CHECKER='tlac', FRESH='1', FAKE_MODE='err'),
                capture_output=True,
                text=True,
            )
            self.assertEqual(p_err.returncode, 1, p_err.stdout + p_err.stderr)
            self.assertIn('oracle mismatch', p_err.stdout)

            log.unlink()
            p_refuse_auto = subprocess.run(
                [sys.executable, '-I', script, 'demo'],
                env=self._base_env(root, fake_bin, CHECKER='auto', FRESH='1', FAKE_MODE='refuse'),
                capture_output=True,
                text=True,
            )
            self.assertEqual(p_refuse_auto.returncode, 0, p_refuse_auto.stdout + p_refuse_auto.stderr)
            calls = log.read_text().splitlines()
            self.assertTrue(any(c.startswith('tlac:') for c in calls), calls)
            self.assertTrue(any(c.startswith('java:') for c in calls), calls)

            log.unlink()
            p_refuse_tlac = subprocess.run(
                [sys.executable, '-I', script, 'demo'],
                env=self._base_env(root, fake_bin, CHECKER='tlac', FRESH='1', FAKE_MODE='refuse'),
                capture_output=True,
                text=True,
            )
            self.assertEqual(p_refuse_tlac.returncode, 1, p_refuse_tlac.stdout + p_refuse_tlac.stderr)
            calls = log.read_text().splitlines()
            self.assertTrue(any(c.startswith('tlac:') for c in calls), calls)
            self.assertFalse(any(c.startswith('java:') for c in calls), calls)

    def test_global_phase1_phase2_and_single_config_fast_path(self):
        with tempfile.TemporaryDirectory() as directory:
            root, log, fake_bin = self._make_repo(directory)
            script = str(root / 'tools' / 'check' / 'check.py')
            (root / 'models' / 'demo' / 'cfgs.py').write_text(
                'from pathlib import Path\n'
                's = Path(__file__).parent / "specs"\n'
                '(s / "S_a.cfg").write_text("INIT Init\\nNEXT Next\\n")\n'
                '(s / "S_b.cfg").write_text("INIT Init\\nNEXT Next\\n")\n'
            )
            specs2 = root / 'models' / 'demo2' / 'specs'
            specs2.mkdir(parents=True)
            (specs2 / 'Demo2.tla').write_text('---- MODULE Demo2 ----\nInit == TRUE\nNext == TRUE\n====\n')
            (root / 'models' / 'demo2' / 'cfgs.py').write_text(
                'from pathlib import Path\n'
                '(Path(__file__).parent / "specs" / "S_c.cfg").write_text("INIT Init\\nNEXT Next\\n")\n'
            )
            (root / 'tools' / 'check' / 'expected.tsv').write_text(
                'model\tconfig\tverdict\tname\n'
                'demo\tS_a\tpass\t\n'
                'demo\tS_b\tpass\t\n'
                'demo2\tS_c\tpass\t\n'
            )

            p_all = subprocess.run(
                [sys.executable, '-I', script],
                env=self._base_env(root, fake_bin, CHECKER='auto', TLAC_BUILD_JOBS='2'),
                capture_output=True,
                text=True,
            )
            self.assertEqual(p_all.returncode, 0, p_all.stdout + p_all.stderr)
            calls = log.read_text().splitlines()
            self.assertEqual(len(calls), 6, calls)
            self.assertEqual(sorted(calls[:3]), [
                'tlac:demo Demo S_a:BUILD=1:RUN=:SKIP_GC=1:WC=',
                'tlac:demo Demo S_b:BUILD=1:RUN=:SKIP_GC=1:WC=',
                'tlac:demo2 Demo2 S_c:BUILD=1:RUN=:SKIP_GC=1:WC=',
            ])
            self.assertEqual(calls[3:], [
                'tlac:demo Demo S_a 10:BUILD=:RUN=1:SKIP_GC=:WC=',
                'tlac:demo Demo S_b 10:BUILD=:RUN=1:SKIP_GC=:WC=',
                'tlac:demo2 Demo2 S_c 10:BUILD=:RUN=1:SKIP_GC=:WC=',
            ])
            self.assertEqual((root / 'out' / 'demo' / 'S_a.out').read_text().strip(), 'tlac output for demo/S_a')
            self.assertEqual((root / 'out' / 'demo2' / 'S_c.out').read_text().strip(), 'tlac output for demo2/S_c')

            log.unlink()
            p_one = subprocess.run(
                [sys.executable, '-I', script, 'demo', 'S_a'],
                env=self._base_env(root, fake_bin, CHECKER='auto', FRESH='1'),
                capture_output=True,
                text=True,
            )
            self.assertEqual(p_one.returncode, 0, p_one.stdout + p_one.stderr)
            self.assertEqual(log.read_text().splitlines(), ['tlac:demo Demo S_a 10:BUILD=:RUN=:SKIP_GC=:WC='])

            log.unlink()
            p_refuse_p1 = subprocess.run(
                [sys.executable, '-I', script, 'demo'],
                env=self._base_env(root, fake_bin, CHECKER='auto', FRESH='1', FAKE_REFUSE_BUILD='S_b', TLAC_BUILD_JOBS='2'),
                capture_output=True,
                text=True,
            )
            self.assertEqual(p_refuse_p1.returncode, 0, p_refuse_p1.stdout + p_refuse_p1.stderr)
            calls = log.read_text().splitlines()
            self.assertEqual(sorted(calls[:2]), [
                'tlac:demo Demo S_a:BUILD=1:RUN=:SKIP_GC=1:WC=',
                'tlac:demo Demo S_b:BUILD=1:RUN=:SKIP_GC=1:WC=',
            ])
            self.assertEqual(calls[2], 'tlac:demo Demo S_a 10:BUILD=:RUN=1:SKIP_GC=:WC=')
            self.assertTrue(calls[3].startswith('java:'), calls)
            self.assertIn('S_b.cfg', calls[3])

    def test_symmetry_with_properties_refuses_tlc_fallback(self):
        with tempfile.TemporaryDirectory() as directory:
            root, log, fake_bin = self._make_repo(directory)
            script = str(root / 'tools' / 'check' / 'check.py')
            (root / 'models' / 'demo' / 'specs' / 'Demo.tla').write_text(
                '---- MODULE Demo ----\nInit == TRUE\nNext == TRUE\nSym == {}\nLive == TRUE\n====\n'
            )
            (root / 'models' / 'demo' / 'cfgs.py').write_text(
                'from pathlib import Path\n'
                'p = Path(__file__).parent / "specs" / "S_ok.cfg"\n'
                'p.write_text("INIT Init\\nNEXT Next\\nSYMMETRY Sym\\nPROPERTIES Live\\n")\n'
            )
            for checker in ('auto', 'tlac', 'tlc'):
                if log.exists():
                    log.unlink()
                p = subprocess.run(
                    [sys.executable, '-I', script, 'demo'],
                    env=self._base_env(root, fake_bin, CHECKER=checker, FRESH='1'),
                    capture_output=True,
                    text=True,
                )
                self.assertEqual(p.returncode, 1, (checker, p.stdout, p.stderr))
                self.assertIn('SYMMETRY with PROPERTIES', p.stdout)
                self.assertFalse(log.exists(), f'checker {checker} should not invoke tlac or java')

            (root / 'models' / 'demo' / 'cfgs.py').write_text(
                'from pathlib import Path\n'
                'p = Path(__file__).parent / "specs" / "S_ok.cfg"\n'
                'p.write_text("INIT Init\\nNEXT Next\\n")\n'
            )
            p_refuse = subprocess.run(
                [sys.executable, '-I', script, 'demo'],
                env=self._base_env(root, fake_bin, CHECKER='auto', FRESH='1', FAKE_MODE='refuse_sym'),
                capture_output=True,
                text=True,
            )
            self.assertEqual(p_refuse.returncode, 1, p_refuse.stdout + p_refuse.stderr)
            self.assertIn('SYMMETRY with temporal properties', p_refuse.stdout)
            calls = log.read_text().splitlines()
            self.assertFalse(any(c.startswith('java:') for c in calls), calls)

    def test_tlac_search_caps_not_cached_and_keyed_and_zero_states_rejected(self):
        with tempfile.TemporaryDirectory() as directory:
            root, log, fake_bin = self._make_repo(directory)
            script = str(root / 'tools' / 'check' / 'check.py')
            sum_file = root / 'out' / 'demo' / 'check-all.txt'

            p_stop = subprocess.run(
                [sys.executable, '-I', script, 'demo'],
                env=self._base_env(root, fake_bin, CHECKER='tlac', TLAC_MAX_STATES='5', FAKE_MODE='stopped'),
                capture_output=True,
                text=True,
            )
            self.assertEqual(p_stop.returncode, 1, p_stop.stdout + p_stop.stderr)
            self.assertIn('Stopped at state limit', p_stop.stdout)

            p_ok = subprocess.run(
                [sys.executable, '-I', script, 'demo'],
                env=self._base_env(root, fake_bin, CHECKER='tlac', FAKE_MODE='ok'),
                capture_output=True,
                text=True,
            )
            self.assertEqual(p_ok.returncode, 0, p_ok.stdout + p_ok.stderr)
            self.assertNotIn('| unchanged', sum_file.read_text())

            p_cached = subprocess.run(
                [sys.executable, '-I', script, 'demo'],
                env=self._base_env(root, fake_bin, CHECKER='tlac', FAKE_MODE='ok'),
                capture_output=True,
                text=True,
            )
            self.assertEqual(p_cached.returncode, 0, p_cached.stdout + p_cached.stderr)
            self.assertIn('| unchanged', sum_file.read_text())

            for var, val in (('TLAC_MAX_STATES', '5'), ('TLAC_MAX_DEPTH', '3'), ('TLAC_TIMEOUT_SEC', '1')):
                p_lim = subprocess.run(
                    [sys.executable, '-I', script, 'demo'],
                    env=self._base_env(root, fake_bin, CHECKER='tlac', FAKE_MODE='stopped', **{var: val}),
                    capture_output=True,
                    text=True,
                )
                self.assertEqual(p_lim.returncode, 1, (var, p_lim.stdout, p_lim.stderr))
                self.assertNotIn('| unchanged', sum_file.read_text())

            p_zero = subprocess.run(
                [sys.executable, '-I', script, 'demo'],
                env=self._base_env(root, fake_bin, CHECKER='tlac', FRESH='1', FAKE_MODE='zero'),
                capture_output=True,
                text=True,
            )
            self.assertEqual(p_zero.returncode, 1, p_zero.stdout + p_zero.stderr)
            self.assertIn('zero reachable states', p_zero.stdout)


class FuzzTlacCommonAndLinkTest(unittest.TestCase):
    def test_print_bfs_summary_failure_conditions(self):
        cxx = os.environ.get('CXX') or shutil.which('clang++') or shutil.which('g++') or shutil.which('c++')
        if not cxx:
            self.skipTest('no C++ compiler available')
        src = (
            '#include "fuzz_tlac_common.h"\n'
            '#include <cstdlib>\n'
            'extern "C" void tlac_fuzz_stats_report(FILE*) {}\n'
            'int main(int argc, char** argv) {\n'
            '    if (argc != 7) return 2;\n'
            '    tlac_bfs_stats st{};\n'
            '    st.states = 10;\n'
            '    st.edges = 20;\n'
            '    st.behaviours = std::strtoull(argv[1], nullptr, 10);\n'
            '    st.skipped_behaviours = std::strtoull(argv[2], nullptr, 10);\n'
            '    st.truncated = std::atoi(argv[3]);\n'
            '    size_t compared = std::strtoull(argv[4], nullptr, 10);\n'
            '    size_t mismatches = std::strtoull(argv[5], nullptr, 10);\n'
            '    int rc = std::atoi(argv[6]);\n'
            '    return tlac_common::print_bfs_summary(st, compared, mismatches, rc, 0.01);\n'
            '}\n'
        )
        with tempfile.TemporaryDirectory() as directory:
            d = Path(directory)
            cpp = d / 'test_summary.cpp'
            bin_path = d / 'test_summary'
            cpp.write_text(src)
            cmd = [
                cxx, '-std=c++20',
                f'-I{Path(ROOT) / "tools"}',
                f'-I{Path(ROOT) / "tools" / "tlac" / "rt"}',
                str(cpp), '-o', str(bin_path), '-ldl',
            ]
            p_build = subprocess.run(cmd, capture_output=True, text=True)
            self.assertEqual(p_build.returncode, 0, p_build.stdout + p_build.stderr)

            clean_env = dict(os.environ)
            for k in ('TLAC_BFS_MAX_STATES', 'TLAC_BFS_MAX_DEPTH', 'TLAC_BFS_MAX_EDGES', 'TLAC_BFS_ALLOW_TRUNCATED', 'TLAC_STATS'):
                clean_env.pop(k, None)

            def run_case(behaviours, skipped, truncated, compared, mismatches, rc, extra_env=None):
                e = dict(clean_env)
                if extra_env:
                    e.update(extra_env)
                return subprocess.run(
                    [str(bin_path), str(behaviours), str(skipped), str(truncated), str(compared), str(mismatches), str(rc)],
                    env=e,
                    capture_output=True,
                    text=True,
                ).returncode

            self.assertEqual(run_case(5, 0, 0, 10, 0, 0), 0)
            self.assertEqual(run_case(5, 4, 0, 10, 0, 0), 1)
            self.assertEqual(run_case(5, 1, 0, 10, 0, 0), 1)
            self.assertEqual(run_case(5, 0, 1, 10, 0, 0), 1)
            self.assertEqual(run_case(5, 0, 1, 10, 0, 0, {'TLAC_BFS_MAX_STATES': '100'}), 1)
            self.assertEqual(run_case(5, 0, 1, 10, 0, 0, {'TLAC_BFS_MAX_STATES': '100', 'TLAC_BFS_ALLOW_TRUNCATED': '1'}), 0)
            self.assertEqual(run_case(5, 0, 1, 10, 0, 0, {'TLAC_BFS_ALLOW_TRUNCATED': '1'}), 1)
            self.assertEqual(run_case(5, 0, 1, 10, 0, 0, {'TLAC_BFS_MAX_STATES': '100', 'TLAC_BFS_ALLOW_TRUNCATED': '0'}), 1)
            self.assertEqual(run_case(5, 0, 0, 0, 0, 0), 1)
            self.assertEqual(run_case(5, 5, 0, 10, 0, 0), 1)
            self.assertEqual(run_case(0, 0, 0, 10, 0, 0), 1)
            self.assertEqual(run_case(5, 0, 0, 10, 1, 0), 1)
            self.assertEqual(run_case(5, 0, 0, 10, 0, 1), 1)

    def test_link_sh_requires_rc0_on_non_bfs_match_and_fails_on_zero_total(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            tools = root / 'tools'
            link_dir = root / 'models' / 'demo' / 'link'
            lean_dir = root / 'lean' / 'fuzzdemo' / 'link'
            tools.mkdir(parents=True)
            link_dir.mkdir(parents=True)
            lean_dir.mkdir(parents=True)
            shutil.copy2(Path(ROOT) / 'tools' / 'link.sh', tools / 'link.sh')
            shutil.copy2(Path(ROOT) / 'tools' / 'env.sh', tools / 'env.sh')
            (link_dir / 'configs.txt').write_text('C_ok link match\n')
            write_executable(link_dir / 'fuzz_tlac_build.sh', '#!/bin/bash\nexit 0\n')
            write_executable(
                tools / 'fuzz_tlac.sh',
                '#!/bin/bash\n'
                'echo "tlac-bfs-link: behaviours=5 states=10 mismatches=0 ok"\n'
                'exit "${FAKE_RC:-0}"\n',
            )
            (lean_dir / 'configs.txt').write_text('TL_ok link match\n')
            fuzz_bin = root / 'out' / 'fuzzdemo' / 'fuzzdemo_fuzz_lean'
            write_executable(
                lean_dir / 'fuzz_build.sh',
                '#!/bin/bash\n'
                f'mkdir -p "{root / "out" / "fuzzdemo"}"\n'
                f'cat > "{fuzz_bin}" <<\'EOF\'\n'
                '#!/bin/bash\n'
                'echo "Done 10 runs in 1 second(s)"\n'
                'exit "${FAKE_RC:-0}"\n'
                'EOF\n'
                f'chmod +x "{fuzz_bin}"\n'
                f'echo "{fuzz_bin}"\n',
            )
            base_env = dict(os.environ, TLA_OUT=str(root / 'out'), ALLOW_CORE_REV_MISMATCH='1')
            for k in ('LINK_ROW', 'LINK_KINDS', 'LINK_CFG_JOBS', 'LINK_JOBS', 'LINK_CAP', 'LINK_NO_REBUILD', 'FAKE_RC'):
                base_env.pop(k, None)

            p_ok = subprocess.run(['bash', str(tools / 'link.sh'), 'demo'], env=base_env, capture_output=True, text=True)
            self.assertEqual(p_ok.returncode, 0, p_ok.stdout + p_ok.stderr)

            p_lean_ok = subprocess.run(['bash', str(tools / 'link.sh'), 'fuzzdemo'], env=base_env, capture_output=True, text=True)
            self.assertEqual(p_lean_ok.returncode, 0, p_lean_ok.stdout + p_lean_ok.stderr)
            self.assertIn('PASS TL_ok link match | TL_ok | runs 10 | mismatches 0', p_lean_ok.stdout)

            p_crash_run = subprocess.run(['bash', str(tools / 'link.sh'), 'demo', 'C_ok'], env=dict(base_env, FAKE_RC='7'), capture_output=True, text=True)
            self.assertEqual(p_crash_run.returncode, 1, p_crash_run.stdout + p_crash_run.stderr)
            self.assertIn('FAIL C_ok link match', p_crash_run.stdout)

            p_crash_lean = subprocess.run(['bash', str(tools / 'link.sh'), 'fuzzdemo', 'TL_ok'], env=dict(base_env, FAKE_RC='1'), capture_output=True, text=True)
            self.assertEqual(p_crash_lean.returncode, 1, p_crash_lean.stdout + p_crash_lean.stderr)
            self.assertIn('FAIL TL_ok link match | TL_ok | runs 10 | crash exit 1 (no mismatch marker)', p_crash_lean.stdout)

            p_zero = subprocess.run(['bash', str(tools / 'link.sh'), 'demo'], env=dict(base_env, LINK_KINDS='cal'), capture_output=True, text=True)
            self.assertEqual(p_zero.returncode, 1, p_zero.stdout + p_zero.stderr)
            self.assertIn('FAIL demo | no configurations matched', p_zero.stdout)

            (link_dir / 'fuzz_tlac_build.sh').unlink()
            p_none = subprocess.run(['bash', str(tools / 'link.sh'), 'demo'], env=base_env, capture_output=True, text=True)
            self.assertEqual(p_none.returncode, 2, p_none.stdout + p_none.stderr)
            self.assertIn('demo: no link harness', p_none.stdout)


class LeanFuzzLinkTest(unittest.TestCase):
    def test_link_sh_reuses_lean_fuzz_binary(self):
        mapping = {
            'pow_arith': ('pow_arith', 'PL_pow'),
            'txgraph_core': ('txgraph_core', 'TL_txg'),
            'v2crypto': ('v2crypto', 'VL_v2'),
        }
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            tools = root / 'tools'
            tools.mkdir(parents=True)
            shutil.copy2(Path(ROOT) / 'tools' / 'link.sh', tools / 'link.sh')
            shutil.copy2(Path(ROOT) / 'tools' / 'env.sh', tools / 'env.sh')
            for model, (out_dir, cfg) in mapping.items():
                ldir = root / 'lean' / model / 'link'
                ldir.mkdir(parents=True)
                (ldir / 'configs.txt').write_text(f'{cfg} link match\n')
                build_log = root / f'{model}_build.log'
                bsh = ldir / 'fuzz_build.sh'
                write_executable(bsh, f'#!/bin/bash\necho built >> "{build_log}"\n')
                bin_dir = root / 'out' / out_dir
                bin_dir.mkdir(parents=True, exist_ok=True)
                bin_file = bin_dir / f'{out_dir}_fuzz_lean'
                write_executable(bin_file, '#!/bin/bash\necho "Done 7 runs in 1 second(s)"\nexit 0\n')
                env = dict(os.environ, TLA_OUT=str(root / 'out'), ALLOW_CORE_REV_MISMATCH='1', LINK_CFG_JOBS='1', LINK_NO_REBUILD='1')
                for k in ('LINK_ROW', 'LINK_KINDS'):
                    env.pop(k, None)
                p = subprocess.run(['bash', str(tools / 'link.sh'), f'lean/{model}'], env=env, capture_output=True, text=True)
                self.assertEqual(p.returncode, 0, p.stdout + p.stderr)
                self.assertIn(f'PASS {cfg} link match | {cfg} | runs 7 | mismatches 0', p.stdout)
                self.assertFalse(build_log.exists(), f'unexpected rebuild for {model}')

    def test_link_sh_respects_custom_tla_out_and_empty_vars(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory) / 'repo'
            custom_out = Path(directory) / 'custom-out'
            tools = root / 'tools'
            lean_dir = root / 'lean' / 'demo_lean' / 'link'
            tla_dir = root / 'models' / 'demo_tla' / 'link'
            tools.mkdir(parents=True)
            lean_dir.mkdir(parents=True)
            tla_dir.mkdir(parents=True)
            shutil.copy2(Path(ROOT) / 'tools' / 'link.sh', tools / 'link.sh')
            shutil.copy2(Path(ROOT) / 'tools' / 'env.sh', tools / 'env.sh')
            (lean_dir / 'configs.txt').write_text('L_plain link match\n')
            write_executable(lean_dir / 'fuzz_build.sh', '#!/bin/bash\nexit 99\n')
            bin_dir = custom_out / 'demo_lean'
            bin_dir.mkdir(parents=True)
            write_executable(bin_dir / 'demo_lean_fuzz_lean', '#!/bin/bash\necho "Done 5 runs in 1 second(s)"\nexit 0\n')
            (tla_dir / 'configs.txt').write_text('T_plain link match\n')
            write_executable(tla_dir / 'fuzz_tlac_build.sh', '#!/bin/bash\nexit 0\n')
            write_executable(
                tools / 'fuzz_tlac.sh',
                '#!/bin/bash\n'
                'echo "tlac-bfs-link: behaviours=3 states=4 mismatches=0 ok"\n'
                'exit 0\n',
            )
            env = dict(
                os.environ,
                TLA_OUT=str(custom_out),
                ALLOW_CORE_REV_MISMATCH='1',
                LINK_CFG_JOBS='1',
                LINK_NO_REBUILD='1',
                TLAC_BFS_JOBS='2',
            )
            for k in ('LINK_ROW', 'LINK_KINDS', 'LINK_JOBS', 'LINK_CAP'):
                env.pop(k, None)

            p_lean = subprocess.run(['bash', '-u', str(tools / 'link.sh'), 'lean/demo_lean'], env=env, capture_output=True, text=True)
            self.assertEqual(p_lean.returncode, 0, p_lean.stdout + p_lean.stderr)
            self.assertIn('PASS L_plain link match | L_plain | runs 5 | mismatches 0', p_lean.stdout)
            self.assertTrue((custom_out / 'lean' / 'demo_lean' / 'link-logs' / '1-L_plain.log').is_file())
            self.assertFalse((root / 'out').exists())

            p_tla = subprocess.run(['bash', '-u', str(tools / 'link.sh'), 'demo_tla'], env=env, capture_output=True, text=True)
            self.assertEqual(p_tla.returncode, 0, p_tla.stdout + p_tla.stderr)
            self.assertIn('PASS T_plain link match | T_plain | behaviours 3', p_tla.stdout)
            self.assertTrue((custom_out / 'demo_tla' / 'link-logs' / '1-T_plain.log').is_file())


class TlcmodMetaTiebreakTest(unittest.TestCase):
    def test_tlcmod_meta_module_tiebreak(self):
        sys.path.insert(0, os.path.join(ROOT, 'tools'))
        import tlcmod
        with tempfile.TemporaryDirectory() as td:
            specs = Path(td)
            for mod in ('MCBase', 'MCBase2', 'MCBase3'):
                (specs / f'{mod}.tla').write_text(
                    f'---- MODULE {mod} ----\n'
                    'CONSTANT K\n'
                    'VARIABLE x\n'
                    'Init == x = K\n'
                    'Next == x\' = x\n'
                    '====\n'
                )
            (specs / 'MC_wrapped.tla').write_text(
                '---- MODULE MC_wrapped ----\n'
                'EXTENDS MCBase\n'
                '====\n'
            )
            for cfg in ('plain', 'truc_sibling', 'wrapped'):
                (specs / f'{cfg}.cfg').write_text('CONSTANT K = 1\nINIT Init\nNEXT Next\n')
            (specs / 'configs.meta.tsv').write_text(
                'config\tkind\tmut\tfix\twitness\tbound\tprop\tmodule\n'
                'plain\t\t\t\t\t\t\tMCBase\n'
                'truc_sibling\t\t\t\t\t\t\tMCBase3\n'
                'wrapped\t\t\t\t\t\t\tMCBase\n'
            )
            self.assertEqual(tlcmod.pick(str(specs), str(specs / 'plain.cfg')), ['MCBase'])
            self.assertEqual(tlcmod.pick(str(specs), str(specs / 'truc_sibling.cfg')), ['MCBase3'])
            self.assertEqual(tlcmod.pick(str(specs), str(specs / 'wrapped.cfg')), ['MC_wrapped'])


class CheckCoreRevTest(unittest.TestCase):
    def test_check_core_rev_validates_build_stamp_and_dirty_src(self):
        with tempfile.TemporaryDirectory() as td:
            base = Path(td)
            root = base / 'repo'
            core = base / 'core'
            build = core / 'build-links'
            (root / 'tools').mkdir(parents=True)
            shutil.copy2(Path(ROOT) / 'tools' / 'env.sh', root / 'tools' / 'env.sh')
            (core / 'src').mkdir(parents=True)
            (build / 'src').mkdir(parents=True)
            git_env = {
                **os.environ,
                'GIT_AUTHOR_NAME': 'Test',
                'GIT_AUTHOR_EMAIL': 'test@example.com',
                'GIT_COMMITTER_NAME': 'Test',
                'GIT_COMMITTER_EMAIL': 'test@example.com',
            }
            subprocess.run(['git', '-C', str(core), 'init', '-q'], check=True, env=git_env)
            (core / 'src' / 'a.cpp').write_text('int a = 1;\n')
            subprocess.run(['git', '-C', str(core), 'add', '.'], check=True, env=git_env)
            subprocess.run(['git', '-C', str(core), 'commit', '-q', '-m', 'init'], check=True, env=git_env)
            rev = subprocess.run(['git', '-C', str(core), 'rev-parse', 'HEAD'], capture_output=True, text=True, check=True).stdout.strip()
            (root / 'tools' / 'core-rev').write_text(rev + '\n')

            def run_rev(extra=None):
                env = dict(os.environ, BITCOIN_CORE=str(core), BITCOIN_BUILD=str(build))
                env.pop('ALLOW_CORE_REV_MISMATCH', None)
                if extra:
                    env.update(extra)
                return subprocess.run(
                    ['bash', '-eu', '-c', f'source "{root / "tools" / "env.sh"}"; check_core_rev'],
                    env=env,
                    capture_output=True,
                    text=True,
                )

            (build / 'src' / 'bitcoin-build-info.h').write_text(f'#define BUILD_GIT_COMMIT "{rev[:12]}"\n')
            p_ok = run_rev()
            self.assertEqual(p_ok.returncode, 0, p_ok.stderr)

            (build / 'src' / 'bitcoin-build-info.h').write_text('#define BUILD_GIT_COMMIT "000000000000"\n')
            p_stale = run_rev()
            self.assertEqual(p_stale.returncode, 2)
            self.assertIn('build revision mismatch', p_stale.stderr)

            (build / 'src' / 'bitcoin-build-info.h').write_text(f'#define BUILD_GIT_COMMIT "{rev[:12]}-dirty"\n')
            p_dirty_build = run_rev()
            self.assertEqual(p_dirty_build.returncode, 2)
            self.assertIn('build revision mismatch', p_dirty_build.stderr)

            (build / 'src' / 'bitcoin-build-info.h').write_text(f'#define BUILD_GIT_COMMIT "{rev[:12]}"\n')
            (core / 'src' / 'a.cpp').write_text('int a = 2;\n')
            p_dirty_src = run_rev()
            self.assertEqual(p_dirty_src.returncode, 2)
            self.assertIn('uncommitted changes', p_dirty_src.stderr)

            p_override = run_rev({'ALLOW_CORE_REV_MISMATCH': '1'})
            self.assertEqual(p_override.returncode, 0, p_override.stderr)

    def test_streaming_progress_logging(self):
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            specs = root / 'models' / 'demo' / 'specs'
            specs.mkdir(parents=True)
            (root / 'models' / 'demo' / 'cfgs.py').write_text(
                'from pathlib import Path\n'
                'for c in ("S_a", "S_b"):\n'
                '    (Path(__file__).parent / "specs" / (c + ".cfg")).write_text("INIT Init\\nNEXT Next\\n")\n'
            )
            (specs / 'Demo.tla').write_text('---- MODULE Demo ----\nInit == TRUE\nNext == TRUE\n====\n')
            (root / 'tools' / 'tlac').mkdir(parents=True)
            (root / 'tools' / 'tla2tools.jar').write_text('jar')
            expected = root / 'expected.tsv'
            expected.write_text('model\tconfig\tverdict\tname\ndemo\tS_a\tpass\t\ndemo\tS_b\tpass\t\n')

            out = io.StringIO()
            err = io.StringIO()
            saw_a_before_b = []

            def fake_run_tlac(tlac_sh, arg, m, c, cap, env, specs_dir=None):
                if env.get('TLAC_BUILD_ONLY') == '1':
                    return 0, f'{c} | exit 0 | built | ? | trace 0 states'
                if c == 'S_b':
                    saw_a_before_b.append('demo S_a: ok: pass' in out.getvalue())
                return 0, f'{c} | exit 0 | Model checking completed. No error has been found. | 3 distinct states found | trace 0 states'

            env_patch = {'TLA_OUT': str(root / 'out'), 'TLA2TOOLS': str(root / 'tools' / 'tla2tools.jar'), 'TLAC_BUILD_JOBS': '2'}
            with mock.patch.dict(os.environ, env_patch), \
                    mock.patch.object(check, 'ROOT', str(root)), \
                    mock.patch.object(check, 'EXPECTED', str(expected)), \
                    mock.patch.object(check, '_run_tlac', side_effect=fake_run_tlac), \
                    mock.patch.object(check, '_copy_tlac_out'), \
                    mock.patch('sys.stdout', out), \
                    mock.patch('sys.stderr', err), \
                    self.assertRaises(SystemExit) as cm:
                check.main(['demo'])

            self.assertEqual(cm.exception.code, 0, out.getvalue() + err.getvalue())
            self.assertEqual(saw_a_before_b, [True], 'S_a verdict should stream to stdout before S_b runs')
            stderr_text = err.getvalue()
            self.assertIn('[check] demo: 2 to run, 0 cached', stderr_text)
            self.assertIn('[build] building 2 configs (2 jobs)...', stderr_text)
            self.assertIn('[build 1/2]', stderr_text)
            self.assertIn('[build 2/2]', stderr_text)
            self.assertIn('[run 1/2] demo S_a ...', stderr_text)
            self.assertIn('[run 2/2] demo S_b ...', stderr_text)


if __name__ == '__main__':
    unittest.main()

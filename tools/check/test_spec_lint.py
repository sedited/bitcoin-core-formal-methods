import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
TOOLS = os.path.join(ROOT, 'tools')
LINT = os.path.join(TOOLS, 'spec_lint.py')
if TOOLS not in sys.path:
    sys.path.insert(0, TOOLS)

import repo
import spec_lint


def run_spec_lint(root, *args, env_override=None):
    env = dict(os.environ)
    env.pop('BITCOIN_SRC', None)
    env.pop('BITCOIN_CORE', None)
    if env_override:
        env.update(env_override)
    return subprocess.run(
        [sys.executable, '-I', LINT, '--root', str(root), *args],
        env=env,
        capture_output=True,
        text=True,
        check=False,
    )


class SpecLintHardeningTest(unittest.TestCase):
    def test_lean_soundness_catches_decide_plus_native_and_attribute_implemented_by(self):
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            ldir = root / 'lean' / 'badpkg' / 'lean'
            ldir.mkdir(parents=True)
            (ldir / 'Bad.lean').write_text(
                'theorem t1 : 1 + 1 = 2 := by decide +native\n'
                'def f (x : Nat) : Nat := x\n'
                'def g (x : Nat) : Nat := x\n'
                'attribute [implemented_by g] f\n'
                'attribute [extern "c_fn"] g\n'
            )
            res = spec_lint.analyze_lean_model(str(root), 'lean/badpkg')
            kinds = sorted(x['kind'] for x in res['lean_soundness'])
            self.assertEqual(kinds, ['extern', 'implemented_by', 'native_decide'])

    def test_lean_char_double_quote_does_not_swallow_following_soundness_escape(self):
        src = (
            'def isQuote (c : Char) : Bool := c == \'"\'\n'
            'theorem bogus : False := by sorry\n'
        )
        clean = repo.strip_lean_comments(src, blank_strings=True)
        self.assertIn('sorry', clean)
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            ldir = root / 'lean' / 'qpkg' / 'lean'
            ldir.mkdir(parents=True)
            (ldir / 'Q.lean').write_text(src)
            res = spec_lint.analyze_lean_model(str(root), 'lean/qpkg')
            self.assertEqual([x['kind'] for x in res['lean_soundness']], ['sorry'])

    def test_lean_primed_identifiers_do_not_hide_soundness_escape(self):
        src = (
            'theorem primed (a\' b\' : Nat) (h : a\' = b\') : a\' = b\' := by\n'
            '  have x\'y\' := h\n'
            '  sorry\n'
        )
        clean = repo.strip_lean_comments(src, blank_strings=True)
        self.assertIn('sorry', clean)

    def test_bitcoin_core_env_fallback_validates_scope_symbols(self):
        with tempfile.TemporaryDirectory() as td:
            root = Path(td) / 'repo'
            core = Path(td) / 'core'
            (core / 'src').mkdir(parents=True)
            (core / 'src' / 'foo.cpp').write_text('int GoodFn() { return 1; }\n')
            mdir = root / 'models' / 'm'
            (mdir / 'link').mkdir(parents=True)
            (mdir / 'link' / 'configs.txt').write_text('s link match\n')
            (mdir / 'scope').write_text('linked foo.cpp GoodFn MissingFn\n')

            p = run_spec_lint(root, '--strict', '--json', 'models/m', env_override={'BITCOIN_CORE': str(core)})
            self.assertEqual(p.returncode, 1, p.stdout + p.stderr)
            errs = json.loads(p.stdout)[0]['scope_errors']
            self.assertEqual(len(errs), 1)
            self.assertIn('MissingFn', errs[0]['detail'])

            (mdir / 'scope').write_text('linked foo.cpp GoodFn\n')
            p_ok = run_spec_lint(root, '--strict', '--json', 'models/m', env_override={'BITCOIN_CORE': str(core)})
            self.assertEqual(p_ok.returncode, 0, p_ok.stdout + p_ok.stderr)

    def test_cli_unknown_model_fails_loudly(self):
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            (root / 'models').mkdir()
            p = run_spec_lint(root, '--strict', 'does_not_exist')
            self.assertNotEqual(p.returncode, 0)
            self.assertIn('unknown model', p.stderr)
            self.assertIn('does_not_exist', p.stderr)

    def test_leftover_scope_txt_caught(self):
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            mdir = root / 'models' / 'm'
            (mdir / 'link').mkdir(parents=True)
            (mdir / 'link' / 'configs.txt').write_text('s link match\n')
            (mdir / 'scope.txt').write_text('linked foo.cpp Bar\n')
            p = run_spec_lint(root, '--strict', '--json', 'models/m')
            self.assertEqual(p.returncode, 1, p.stdout + p.stderr)
            errs = json.loads(p.stdout)[0]['scope_errors']
            self.assertEqual(len(errs), 1)
            self.assertIn('scope.txt', errs[0]['detail'])

    def test_tlac_default_cfg_absent_from_configs_txt_caught(self):
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            mdir = root / 'models' / 'm'
            (mdir / 'specs').mkdir(parents=True)
            (mdir / 'link').mkdir(parents=True)
            (mdir / 'specs' / 'M.tla').write_text(
                '---- MODULE M ----\n'
                'CONSTANT Bad\n'
                'VARIABLE x\n'
                'Init == x = 0\n'
                'Next == x\' = IF Bad = 1 THEN 1 ELSE 0\n'
                'Inv == x = 0\n'
                '====\n'
            )
            (mdir / 'specs' / 'good_cfg.cfg').write_text('CONSTANT Bad = 0\nINIT Init\nNEXT Next\nINVARIANT Inv\n')
            (mdir / 'specs' / 'bad_core.cfg').write_text('CONSTANT Bad = 1\nINIT Init\nNEXT Next\nINVARIANT Inv\n')
            (mdir / 'link' / 'fuzz_tlac.cpp').write_text('int main() { return 0; }\n')
            (mdir / 'link' / 'configs.txt').write_text('good_cfg link match\nbad_core cal mismatch\n')
            (mdir / 'link' / 'fuzz_tlac_build.sh').write_text(
                '#!/usr/bin/env bash\n'
                'TLAC_DEFAULT_CFG=stale_cfg\n'
            )
            p_bad = run_spec_lint(root, '--strict', '--json', 'models/m')
            self.assertEqual(p_bad.returncode, 1, p_bad.stdout + p_bad.stderr)
            lerrs = json.loads(p_bad.stdout)[0]['link_config_errors']
            self.assertTrue(any('stale_cfg' in e['detail'] for e in lerrs), lerrs)

            (mdir / 'link' / 'fuzz_tlac_build.sh').write_text(
                '#!/usr/bin/env bash\n'
                'TLAC_DEFAULT_CFG=good_cfg\n'
            )
            p_ok = run_spec_lint(root, '--strict', '--json', 'models/m')
            self.assertEqual(p_ok.returncode, 0, p_ok.stdout + p_ok.stderr)

            (mdir / 'link' / 'fuzz_tlac_build.sh').write_text(
                '#!/usr/bin/env bash\n'
                'TLAC_DEFAULT_CFG=Fuzz_M\n'
                'cat > "$O/Fuzz_M.cfg" << EOF\n'
                'EOF\n'
            )
            p_inline = run_spec_lint(root, '--strict', '--json', 'models/m')
            self.assertEqual(p_inline.returncode, 0, p_inline.stdout + p_inline.stderr)

    def test_tactic_body_only_uncalled_def_and_type_rejected(self):
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            mdir = root / 'lean' / 'm'
            ldir = mdir / 'lean'
            ldir.mkdir(parents=True)
            (ldir / 'M.lean').write_text(
                'structure MyStruct where\n'
                '  x : Nat\n'
                'def MyStruct.empty : MyStruct := ⟨0⟩\n'
                'def decoy (n : Nat) : Nat := n\n'
                'def realFn (n : Nat) : Nat := n\n'
                'theorem real_thm (n : Nat) : realFn n = n := by\n'
                '  have _ := decoy\n'
                '  have _ := MyStruct.empty\n'
                '  rfl\n'
            )
            (mdir / 'scope').write_text('proved m.cpp RealFn Decoy MyStruct\n')
            errs = spec_lint.analyze_proved_scope(str(root), 'lean/m')
            self.assertEqual(
                sorted((e['symbol'], e['kind']) for e in errs),
                [('Decoy', 'no_theorem'), ('MyStruct', 'no_theorem')],
            )


if __name__ == '__main__':
    unittest.main()

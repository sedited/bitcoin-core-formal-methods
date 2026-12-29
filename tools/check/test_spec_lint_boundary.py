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

import spec_lint


def run_spec_lint(root, *args, strip_bitcoin_src=True):
    env = dict(os.environ)
    if strip_bitcoin_src:
        env.pop('BITCOIN_SRC', None)
        env.pop('BITCOIN_CORE', None)
    return subprocess.run(
        [sys.executable, '-I', LINT, '--root', str(root), *args],
        env=env,
        capture_output=True,
        text=True,
        check=False,
    )


def make_linked_model(root, layer, name, scope_text):
    mdir = root / layer / name
    (mdir / 'link').mkdir(parents=True, exist_ok=True)
    (mdir / 'link' / 'configs.txt').write_text('s link match\n')
    if layer == 'components':
        specs = mdir / 'specs'
        specs.mkdir(parents=True, exist_ok=True)
        mod = name.capitalize() + '_If'
        (specs / f'{mod}.tla').write_text(
            f'---- MODULE {mod} ----\n'
            '====\n'
        )
        (specs / 's.cfg').write_text('\n')
    (mdir / 'scope').write_text(scope_text)


def proved_lean_source(scope_text):
    names = []
    for ln in scope_text.splitlines():
        parts = ln.split()
        if len(parts) >= 3 and parts[0] == 'proved':
            for sym in parts[2:]:
                last = sym.split('::')[-1]
                names.append(last[:1].lower() + last[1:])
    out = ''.join(f'def {n} : Nat := 0\n' for n in names)
    refs = ' ∧ '.join(f'{n} = 0' for n in names) or 'True'
    return out + f'theorem trivial_ok : {refs} := by simp\n'


def make_proved_model(root, layer, name, scope_text):
    mdir = root / layer / name
    src = proved_lean_source(scope_text)
    if layer == 'lean':
        mdir.mkdir(parents=True, exist_ok=True)
        (mdir / 'Proof.lean').write_text(src)
    else:
        (mdir / 'lean').mkdir(parents=True, exist_ok=True)
        (mdir / 'lean' / 'Proof.lean').write_text(src)
    if layer == 'components':
        specs = mdir / 'specs'
        specs.mkdir(parents=True, exist_ok=True)
        mod = name.capitalize() + '_If'
        (specs / f'{mod}.tla').write_text(
            f'---- MODULE {mod} ----\n'
            '====\n'
        )
        (specs / 's.cfg').write_text('\n')
    (mdir / 'scope').write_text(scope_text)


class SpecLintBoundaryTest(unittest.TestCase):
    def test_component_cross_target_non_if_instance_and_extends_rejected(self):
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            comp_a = root / 'components' / 'compa' / 'specs'
            comp_a.mkdir(parents=True)
            (comp_a / 'CompA_If.tla').write_text(
                '---- MODULE CompA_If ----\n'
                'EXTENDS Naturals\n'
                'Ok(x) == x >= 0\n'
                '====\n'
            )
            (comp_a / 'CompARef.tla').write_text(
                '---- MODULE CompARef ----\n'
                'EXTENDS Naturals\n'
                'VARIABLE a\n'
                'If == INSTANCE CompA_If\n'
                'Init == a = 0\n'
                'Next == a\' = a\n'
                'Inv == If!Ok(a)\n'
                '====\n'
            )
            (comp_a / 's_a.cfg').write_text('INIT Init\nNEXT Next\nINVARIANT Inv\n')

            comp_b = root / 'components' / 'compb' / 'specs'
            comp_b.mkdir(parents=True)
            (comp_b / 'CompB_If.tla').write_text(
                '---- MODULE CompB_If ----\n'
                'EXTENDS Naturals\n'
                '====\n'
            )
            (comp_b / 'CompB.tla').write_text(
                '---- MODULE CompB ----\n'
                'EXTENDS Naturals\n'
                'VARIABLE b\n'
                'R == INSTANCE CompARef WITH a <- b\n'
                'Init == b = 0\n'
                'Next == b\' = b\n'
                'Inv == R!Inv\n'
                '====\n'
            )
            (comp_b / 's_b.cfg').write_text('INIT Init\nNEXT Next\nINVARIANT Inv\n')

            mod_m = root / 'models' / 'modm' / 'specs'
            mod_m.mkdir(parents=True)
            (mod_m / 'ModM.tla').write_text(
                '---- MODULE ModM ----\n'
                'EXTENDS Naturals\n'
                'VARIABLE m\n'
                'R == INSTANCE CompARef WITH a <- m\n'
                'Init == m = 0\n'
                'Next == m\' = m\n'
                'Inv == R!Inv\n'
                '====\n'
            )
            (mod_m / 's_m.cfg').write_text('INIT Init\nNEXT Next\nINVARIANT Inv\n')

            p_b = run_spec_lint(root, '--strict', '--json', 'components/compb')
            self.assertEqual(p_b.returncode, 1, p_b.stdout + p_b.stderr)
            ce_b = json.loads(p_b.stdout)[0]['cross_model_extends']
            self.assertEqual(len(ce_b), 1)
            self.assertEqual(ce_b[0]['target'], 'CompARef')
            self.assertEqual(ce_b[0]['kind'], 'INSTANCE')

            p_m = run_spec_lint(root, '--strict', '--json', 'models/modm')
            self.assertEqual(p_m.returncode, 1, p_m.stdout + p_m.stderr)
            ce_m = json.loads(p_m.stdout)[0]['cross_model_extends']
            self.assertEqual(len(ce_m), 1)
            self.assertEqual(ce_m[0]['target'], 'CompARef')

            (mod_m / 'ModM.tla').write_text(
                '---- MODULE ModM ----\n'
                'EXTENDS Naturals\n'
                'VARIABLE m\n'
                'A == INSTANCE CompA_If\n'
                'Init == m = 0\n'
                'Next == m\' = m\n'
                'Inv == A!Ok(m)\n'
                '====\n'
            )
            p_ok = run_spec_lint(root, '--strict', '--json', 'models/modm')
            self.assertEqual(p_ok.returncode, 0, p_ok.stdout + p_ok.stderr)
            self.assertEqual(json.loads(p_ok.stdout)[0]['cross_model_extends'], [])

    def test_dangling_instance_prefix_and_unknown_op_flagged(self):
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            comp = root / 'components' / 'banman' / 'specs'
            comp.mkdir(parents=True)
            (comp / 'BanMan_If.tla').write_text(
                '---- MODULE BanMan_If ----\n'
                'EXTENDS Naturals\n'
                'IsBanned(x) == x > 0\n'
                '====\n'
            )

            mod = root / 'models' / 'netevict' / 'specs'
            mod.mkdir(parents=True)
            (mod / 'NetEvict.tla').write_text(
                '---- MODULE NetEvict ----\n'
                'EXTENDS Naturals\n'
                'VARIABLE p\n'
                'Init == p = 1\n'
                'Next == p\' = p\n'
                'Inv == BM!IsBanned(p)\n'
                '====\n'
            )
            (mod / 's.cfg').write_text('INIT Init\nNEXT Next\nINVARIANT Inv\n')

            p_dang = run_spec_lint(root, '--strict', '--json', 'models/netevict')
            self.assertEqual(p_dang.returncode, 1, p_dang.stdout + p_dang.stderr)
            di = json.loads(p_dang.stdout)[0]['dangling_instances']
            self.assertEqual(len(di), 1)
            self.assertEqual(di[0]['kind'], 'dangling_prefix')
            self.assertEqual(di[0]['prefix'], 'BM')
            self.assertEqual(di[0]['op'], 'IsBanned')

            p_md = run_spec_lint(root, '--strict', 'models/netevict')
            self.assertIn('[dangling-instance]', p_md.stdout)

            (mod / 'NetEvict.tla').write_text(
                '---- MODULE NetEvict ----\n'
                'EXTENDS Naturals\n'
                'VARIABLE p\n'
                'BM == INSTANCE BanMan_If\n'
                'Init == p = 1\n'
                'Next == p\' = p\n'
                'Inv == BM!MissingOp(p)\n'
                '====\n'
            )
            p_unk = run_spec_lint(root, '--strict', '--json', 'models/netevict')
            self.assertEqual(p_unk.returncode, 1, p_unk.stdout + p_unk.stderr)
            di_u = json.loads(p_unk.stdout)[0]['dangling_instances']
            self.assertEqual(len(di_u), 1)
            self.assertEqual(di_u[0]['kind'], 'unknown_instance_op')
            self.assertEqual(di_u[0]['op'], 'MissingOp')
            self.assertEqual(di_u[0]['target_module'], 'BanMan_If')

            (mod / 'NetEvict.tla').write_text(
                '---- MODULE NetEvict ----\n'
                'EXTENDS Naturals\n'
                'VARIABLE p\n'
                'BM == INSTANCE BanMan_If\n'
                'Init == p = 1\n'
                'Next == p\' = p\n'
                'Inv == BM!IsBanned(p)\n'
                '====\n'
            )
            p_ok = run_spec_lint(root, '--strict', '--json', 'models/netevict')
            self.assertEqual(p_ok.returncode, 0, p_ok.stdout + p_ok.stderr)
            self.assertEqual(json.loads(p_ok.stdout)[0]['dangling_instances'], [])

    def test_checked_scope_kind_rejected_as_malformed(self):
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            make_linked_model(root, 'models', 'bad', 'linked foo.cpp Bar\nchecked foo.cpp Baz\n')
            p = run_spec_lint(root, '--strict', '--json', 'models/bad')
            self.assertEqual(p.returncode, 1, p.stdout + p.stderr)
            errs = json.loads(p.stdout)[0]['scope_errors']
            self.assertEqual(len(errs), 1)
            self.assertIn('malformed scope entry', errs[0]['detail'])
            self.assertIn('checked foo.cpp Baz', errs[0]['detail'])

    def test_duplicate_linked_and_proved_owners_allowed(self):
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            make_linked_model(root, 'components', 'alpha', 'linked foo.cpp Bar\n')
            make_linked_model(root, 'models', 'beta', 'linked foo.cpp Bar\n')
            make_proved_model(root, 'lean', 'prover', 'proved foo.cpp Bar\n')
            make_linked_model(root, 'models', 'wild', 'linked foo.cpp\n')

            p = run_spec_lint(root, '--strict', '--json')
            self.assertEqual(p.returncode, 0, p.stdout + p.stderr)
            for row in json.loads(p.stdout):
                self.assertNotIn('duplicate_owners', row)
                self.assertEqual(row['scope_errors'], [])
                self.assertEqual(row['layer_errors'], [])

            p_md = run_spec_lint(root, '--strict')
            self.assertEqual(p_md.returncode, 0, p_md.stdout + p_md.stderr)
            self.assertNotIn('Dup Owners', p_md.stdout)
            self.assertNotIn('[dup-owner]', p_md.stdout)

    def test_bound_scope_kind_rejected_as_malformed(self):
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            make_linked_model(root, 'models', 'binder', 'linked foo.cpp Bar\nbound foo.cpp Bar\n')

            p = run_spec_lint(root, '--strict', '--json', 'models/binder')
            self.assertEqual(p.returncode, 1, p.stdout + p.stderr)
            errs = json.loads(p.stdout)[0]['scope_errors']
            self.assertEqual(len(errs), 1)
            self.assertIn('malformed scope entry', errs[0]['detail'])
            self.assertIn('bound foo.cpp Bar', errs[0]['detail'])

            p_md = run_spec_lint(root, 'models/binder')
            self.assertNotIn('Cost Caps', p_md.stdout)
            self.assertNotIn('Uncosted Oracles', p_md.stdout)

    def test_layer_errs_and_clean_lean(self):
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            specs = root / 'components' / 'x' / 'specs'
            specs.mkdir(parents=True)
            (specs / 'X.tla').write_text(
                '---- MODULE X ----\n'
                'VARIABLE v\n'
                'Init == v = 0\n'
                'Next == v\' = v\n'
                'Inv == v = 0\n'
                '====\n'
            )
            (specs / 's.cfg').write_text('INIT Init\nNEXT Next\nINVARIANT Inv\n')
            p = run_spec_lint(root, '--strict', '--json', 'components/x')
            self.assertEqual(p.returncode, 1, p.stdout + p.stderr)
            self.assertEqual(json.loads(p.stdout)[0]['layer_errors'][0]['kind'], 'missing_component_interface')

            m_specs = root / 'models' / 'y' / 'specs'
            m_specs.mkdir(parents=True)
            (m_specs / 'Y_If.tla').write_text('---- MODULE Y_If ----\n====\n')
            p_m = run_spec_lint(root, '--strict', '--json', 'models/y')
            self.assertEqual(p_m.returncode, 1, p_m.stdout + p_m.stderr)
            self.assertEqual(json.loads(p_m.stdout)[0]['layer_errors'][0]['kind'], 'model_exports_interface')

            ldir = root / 'lean' / 'z'
            ldir.mkdir(parents=True)
            (ldir / 'Pure.lean').write_text('theorem ok : True := trivial\n')
            (ldir / 'Bad.tla').write_text('---- MODULE Bad ----\n====\n')
            p_l = run_spec_lint(root, '--strict', '--json', 'lean/z')
            self.assertEqual(p_l.returncode, 1, p_l.stdout + p_l.stderr)
            self.assertEqual(json.loads(p_l.stdout)[0]['layer_errors'][0]['kind'], 'lean_contains_tla')

            make_proved_model(root, 'lean', 'purepkg', 'proved crypto/foo.cpp Bar\n')
            p_ok = run_spec_lint(root, '--strict', '--json', 'lean/purepkg')
            self.assertEqual(p_ok.returncode, 0, p_ok.stdout + p_ok.stderr)
            self.assertEqual(json.loads(p_ok.stdout)[0]['layer_errors'], [])

    def test_scope_symbol_existence_and_header_vs_cpp(self):
        with tempfile.TemporaryDirectory() as td:
            root = Path(td) / 'repo'
            core_src = Path(td) / 'core_src'
            core_src.mkdir(parents=True)
            (core_src / 'perms.h').write_text(
                'class NetPermissions {\n'
                'public:\n'
                '    static inline void ClearFlag(int& flags) { flags = 0; }\n'
                '};\n'
            )
            (core_src / 'perms.cpp').write_text(
                '#include "perms.h"\n'
                'int Apply(int x) {\n'
                '    NetPermissions::ClearFlag(x);\n'
                '    return x;\n'
                '}\n'
            )
            make_linked_model(
                root,
                'models',
                'bad',
                'linked perms.cpp Apply NonExistent NetPermissions::ClearFlag\n',
            )
            env = dict(os.environ, BITCOIN_SRC=str(core_src))
            p_bad = subprocess.run(
                [sys.executable, '-I', LINT, '--root', str(root), '--strict', '--json', 'models/bad'],
                env=env,
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(p_bad.returncode, 1, p_bad.stdout + p_bad.stderr)
            details = [e['detail'] for e in json.loads(p_bad.stdout)[0]['scope_errors']]
            self.assertEqual(len(details), 2)
            self.assertTrue(any('NonExistent' in d for d in details), details)
            self.assertTrue(any('NetPermissions::ClearFlag' in d and 'perms.h' in d for d in details), details)

            (root / 'models' / 'bad' / 'scope').write_text(
                'linked perms.cpp Apply\n'
                'linked perms.h NetPermissions::ClearFlag\n'
            )
            p_ok = subprocess.run(
                [sys.executable, '-I', LINT, '--root', str(root), '--strict', '--json', 'models/bad'],
                env=env,
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(p_ok.returncode, 0, p_ok.stdout + p_ok.stderr)
            self.assertEqual(json.loads(p_ok.stdout)[0]['scope_errors'], [])

    def test_link_configs_validation_and_lean_fuzz_configs(self):
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            mdir = root / 'models' / 'demo'
            specs = mdir / 'specs'
            link = mdir / 'link'
            specs.mkdir(parents=True)
            link.mkdir(parents=True)
            (specs / 'Demo.tla').write_text(
                '---- MODULE Demo ----\n'
                'EXTENDS Naturals\n'
                'CONSTANT Bad\n'
                'VARIABLE x\n'
                'Init == x = 0\n'
                'Next == x\' = IF Bad = 1 THEN 1 ELSE 0\n'
                'Inv == x = 0\n'
                '====\n'
            )
            (specs / 'basic.cfg').write_text('CONSTANT Bad = 0\nINIT Init\nNEXT Next\nINVARIANT Inv\n')
            (specs / 'bad_core.cfg').write_text('CONSTANT Bad = 1\nINIT Init\nNEXT Next\nINVARIANT Inv\n')
            (link / 'fuzz_tlac.cpp').write_text('int main() { return 0; }\n')
            (link / 'configs.txt').write_text('basic link match\nbad_core cal mismatch\n')
            p_ok = run_spec_lint(root, '--strict', '--json', 'models/demo')
            self.assertEqual(p_ok.returncode, 0, p_ok.stdout + p_ok.stderr)
            self.assertEqual(json.loads(p_ok.stdout)[0]['link_config_errors'], [])

            (link / 'configs.txt').write_text('basic link match\n')
            p_del = run_spec_lint(root, '--strict', '--json', 'models/demo')
            self.assertEqual(p_del.returncode, 1, p_del.stdout + p_del.stderr)
            del_details = [e['detail'] for e in json.loads(p_del.stdout)[0]['link_config_errors']]
            self.assertTrue(any('no `cal mismatch` rows' in d for d in del_details), del_details)

            llink = root / 'lean' / 'demo_lean' / 'link'
            llink.mkdir(parents=True)
            (llink / 'fuzz_build.sh').write_text('#!/bin/bash\nexit 0\n')
            (llink / 'configs.txt').write_text('mode_a link match FUZZ_MODE=a\n')
            p_lbad = run_spec_lint(root, '--strict', '--json', 'lean/demo_lean')
            self.assertEqual(p_lbad.returncode, 1, p_lbad.stdout + p_lbad.stderr)
            lbad_details = [e['detail'] for e in json.loads(p_lbad.stdout)[0]['link_config_errors']]
            self.assertTrue(any('fuzz_lean' in d and 'no `cal mismatch` rows' in d for d in lbad_details), lbad_details)

            (llink / 'configs.txt').write_text(
                'mode_a link match FUZZ_MODE=a\n'
                'bad_mode cal mismatch FUZZ_MODE=a CAL_MUT=1\n'
            )
            p_lok = run_spec_lint(root, '--strict', '--json', 'lean/demo_lean')
            self.assertEqual(p_lok.returncode, 0, p_lok.stdout + p_lok.stderr)
            self.assertEqual(json.loads(p_lok.stdout)[0]['link_config_errors'], [])

    def test_analyze_link_configs_requires_lean_cal_mismatch(self):
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            llink = root / 'lean' / 'pkg' / 'link'
            llink.mkdir(parents=True)
            (llink / 'fuzz_lean.cpp').write_text('int main() { return 0; }\n')

            missing = spec_lint.analyze_link_configs(str(root), 'lean/pkg')
            self.assertEqual(len(missing), 1, missing)
            self.assertIn('fuzz_lean', missing[0]['detail'])
            self.assertIn('no `configs.txt`', missing[0]['detail'])

            (llink / 'configs.txt').write_text('mode_ok link match\n')
            no_cal = spec_lint.analyze_link_configs(str(root), 'lean/pkg')
            self.assertEqual(len(no_cal), 1, no_cal)
            self.assertIn('fuzz_lean', no_cal[0]['detail'])
            self.assertIn('no `cal mismatch` rows', no_cal[0]['detail'])

            (llink / 'configs.txt').write_text(
                'mode_ok link match\n'
                'bad_mut cal mismatch LEAN_CAL_MUT=1\n'
            )
            self.assertEqual(spec_lint.analyze_link_configs(str(root), 'lean/pkg'), [])

    def test_analyze_fuzz_build_scripts_requires_realpath_m(self):
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            llink = root / 'lean' / 'pkg' / 'link'
            llink.mkdir(parents=True)
            (llink / 'configs.txt').write_text(
                'mode_ok link match\n'
                'bad_mut cal mismatch LEAN_CAL_MUT=1\n'
            )
            (llink / 'fuzz_build.sh').write_text(
                '#!/bin/bash\n'
                'set -e\n'
                'GOOD=$(realpath -m --relative-to="$LEAN_DIR/.lake/build/ir" "$ROOT/lean/other/lean/.lake/build/ir")\n'
                'GOOD2=$(realpath --canonicalize-missing "$ROOT/a")\n'
                'GOOD3=$(realpath -mq "$ROOT/b")\n'
                '# realpath --relative-to="$A" "$B"\n'
                'ARR+=("$(realpath -m --relative-to="$A" "$B")")\n'
                'BAD=$(realpath --relative-to="$LEAN_DIR/.lake/build/ir" "$ROOT/lean/other/lean/.lake/build/ir")\n'
                'ARR+=("$(realpath --relative-to="$A" "$B")")\n'
                'X=$(realpath "$A" "#foo") && Y=$(realpath -m "$B")\n'
                "Z=$(realpath '$A' '#bar') && W=$(realpath -m \"$B\")\n"
            )
            errs = spec_lint.analyze_fuzz_build_scripts(str(root), 'lean/pkg')
            self.assertEqual([e['line'] for e in errs], [8, 9, 10, 11], errs)
            self.assertTrue(all('realpath' in e['detail'] and '-m' in e['detail'] for e in errs))

            p_bad = run_spec_lint(root, '--strict', '--json', 'lean/pkg')
            self.assertEqual(p_bad.returncode, 1, p_bad.stdout + p_bad.stderr)
            self.assertEqual(len(json.loads(p_bad.stdout)[0]['link_config_errors']), 4)

            (llink / 'fuzz_build.sh').write_text(
                '#!/bin/bash\n'
                'set -e\n'
                'GOOD=$(realpath -m --relative-to="$LEAN_DIR/.lake/build/ir" "$ROOT/lean/other/lean/.lake/build/ir")\n'
                'ARR+=("$(realpath -m --relative-to="$A" "$B")")\n'
            )
            p_ok = run_spec_lint(root, '--strict', '--json', 'lean/pkg')
            self.assertEqual(p_ok.returncode, 0, p_ok.stdout + p_ok.stderr)
            self.assertEqual(json.loads(p_ok.stdout)[0]['link_config_errors'], [])


if __name__ == '__main__':
    unittest.main()

import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
LINT = os.path.join(ROOT, 'tools', 'spec_lint.py')
sys.path.insert(0, os.path.join(ROOT, 'tools'))
import spec_lint


def run_spec_lint(root, *args):
    env = dict(os.environ)
    env.pop('BITCOIN_SRC', None)
    env.pop('BITCOIN_CORE', None)
    return subprocess.run(
        [sys.executable, '-I', LINT, '--root', str(root), *args],
        env=env,
        capture_output=True,
        text=True,
        check=False,
    )


def lean_model(root, name, scope, files, link=False):
    mdir = root / 'lean' / name
    ldir = mdir / 'lean'
    ldir.mkdir(parents=True)
    for rel, text in files.items():
        p = ldir / rel
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(text)
    (mdir / 'scope').write_text(scope)
    if link:
        (mdir / 'link').mkdir()
        (mdir / 'link' / 'configs.txt').write_text('s link match\n')
    return mdir


def proved_errors(root, name):
    return spec_lint.analyze_proved_scope(str(root), f'lean/{name}')


def kinds(errs):
    return sorted((e['symbol'], e['kind']) for e in errs)


class ProvedScopeTest(unittest.TestCase):
    def test_def_with_theorem_passes(self):
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            lean_model(root, 'm', 'proved pow.cpp GetNextWorkRequired\n', {
                'Pow.lean': (
                    'namespace Pow\n'
                    'def getNextWorkRequired (n : Nat) : Nat := n\n'
                    'theorem getNextWorkRequired_id (n : Nat) : getNextWorkRequired n = n := rfl\n'
                    'end Pow\n'
                ),
            })
            self.assertEqual(proved_errors(root, 'm'), [])

    def test_missing_definition(self):
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            lean_model(root, 'm', 'proved pow.cpp GetNextWorkRequired\n', {
                'Pow.lean': 'def other (n : Nat) : Nat := n\ntheorem other_id (n : Nat) : other n = n := rfl\n',
            })
            errs = proved_errors(root, 'm')
            self.assertEqual(kinds(errs), [('GetNextWorkRequired', 'no_def')])
            self.assertEqual(errs[0]['file'], os.path.join('lean', 'm', 'scope'))
            self.assertEqual(errs[0]['line'], 1)
            self.assertEqual(errs[0]['cpp_file'], 'pow.cpp')

    def test_definition_without_theorem(self):
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            lean_model(root, 'm', 'proved pow.cpp GetNextWorkRequired\n', {
                'Pow.lean': 'namespace Pow\ndef getNextWorkRequired (n : Nat) : Nat := n\nend Pow\n',
            })
            errs = proved_errors(root, 'm')
            self.assertEqual(kinds(errs), [('GetNextWorkRequired', 'no_theorem')])
            self.assertEqual(errs[0]['defs'], ['Pow.getNextWorkRequired'])

    def test_theorem_in_proof_body_counts(self):
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            lean_model(root, 'm', 'proved a.cpp Helper\n', {
                'A.lean': (
                    'def helper (n : Nat) : Nat := n\n'
                    'def top (n : Nat) : Nat := helper n\n'
                    'theorem top_id (n : Nat) : top n = n := by simp [top, helper]\n'
                ),
            })
            self.assertEqual(proved_errors(root, 'm'), [])

    def test_cost_theorems_do_not_count(self):
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            lean_model(root, 'm', 'proved pow.cpp GetNextWorkRequired\n', {
                'Pow.lean': 'def getNextWorkRequired (n : Nat) : Nat := n\n',
                'CostBounds.lean': 'theorem getNextWorkRequired_cost (n : Nat) : getNextWorkRequired n = n := rfl\n',
            })
            self.assertEqual(kinds(proved_errors(root, 'm')), [('GetNextWorkRequired', 'no_theorem')])

    def test_theorem_after_let_binding(self):
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            lean_model(root, 'm', 'proved c.cpp Cipher::DecryptLength\n', {
                'C.lean': (
                    'structure St where\n'
                    '  k : Nat\n'
                    'def St.decryptLength (s : St) : Nat := s.k\n'
                    'theorem roundtrip (s : St) :\n'
                    '    let n := s.k\n'
                    '    s.decryptLength = n := rfl\n'
                ),
            })
            self.assertEqual(proved_errors(root, 'm'), [])

    def test_class_method_and_related_class(self):
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            lean_model(root, 'm', 'proved util/feefrac.h FeeFrac::IsEmpty FeeFrac::EvaluateFeeUp\n', {
                'F.lean': (
                    'structure FeeFracC where\n'
                    '  fee : Int\n'
                    '  size : Int\n'
                    'namespace FeeFracC\n'
                    'def isEmpty (a : FeeFracC) : Bool := a.size == 0\n'
                    'def evaluateFeeUp (a : FeeFracC) : Int := a.fee\n'
                    'theorem t (a : FeeFracC) : isEmpty a = (a.size == 0) ∧ evaluateFeeUp a = a.fee := ⟨rfl, rfl⟩\n'
                    'end FeeFracC\n'
                ),
            })
            self.assertEqual(proved_errors(root, 'm'), [])

    def test_operator_words(self):
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            lean_model(root, 'm', 'proved util/feefrac.h FeeFrac::operator+= FeeFrac::operator== ByRatio::operator<=> FeeFrac::operator*\n', {
                'F.lean': (
                    'structure FeeFrac where\n'
                    '  fee : Int\n'
                    'def FeeFrac.addAssign (a b : FeeFrac) : FeeFrac := ⟨a.fee + b.fee⟩\n'
                    'def FeeFrac.beq (a b : FeeFrac) : Bool := a.fee == b.fee\n'
                    'def FeeFrac.byRatioCmp (a b : FeeFrac) : Ordering := compare a.fee b.fee\n'
                    'theorem t (a b : FeeFrac) : (a.addAssign b).fee = a.fee + b.fee ∧ a.beq b = (a.fee == b.fee)\n'
                    '    ∧ FeeFrac.byRatioCmp a b = compare a.fee b.fee := ⟨rfl, rfl, rfl⟩\n'
                ),
            })
            self.assertEqual(kinds(proved_errors(root, 'm')), [('FeeFrac::operator*', 'no_def')])

    def test_constructor_forms(self):
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            lean_model(root, 'm', (
                'proved crypto/siphash.h SipHashState::SipHashState\n'
                'proved blockencodings.cpp CBlockHeaderAndShortTxIDs::CBlockHeaderAndShortTxIDs CBlockHeaderAndShortTxIDs::GetShortID\n'
                'proved util/feefrac.h FeeFrac::FeeFrac\n'
            ), {
                'S.lean': (
                    'structure SipHashState where\n'
                    '  v : Nat\n'
                    'def SipHashState.new (k : Nat) : SipHashState := ⟨k⟩\n'
                    'structure FeeFrac where\n'
                    '  fee : Nat\n'
                    'namespace CmpctBlock\n'
                    'def getShortID (k : Nat) : Nat := k\n'
                    'def makeCmpctBlock (k : Nat) : Nat := getShortID k\n'
                    'end CmpctBlock\n'
                    'theorem t (k : Nat) : (SipHashState.new k).v = k ∧ CmpctBlock.makeCmpctBlock k = CmpctBlock.getShortID k\n'
                    '    ∧ (FeeFrac.mk k).fee = k := ⟨rfl, rfl, rfl⟩\n'
                ),
            })
            self.assertEqual(kinds(proved_errors(root, 'm')), [('FeeFrac::FeeFrac', 'no_def')])

    def test_c_prefix_and_impl(self):
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            lean_model(root, 'm', (
                'proved secp256k1/src/field_impl.h secp256k1_fe_impl_normalize_weak secp256k1_scalar_check_overflow '
                'secp256k1_gej_add_ge secp256k1_ecdsa_recoverable_signature_load\n'
            ), {
                'F.lean': (
                    'namespace Field\n'
                    'def fe_normalize_weak (n : Nat) : Nat := n\n'
                    'def gej_add_ge_impl (n : Nat) : Nat := n\n'
                    'def signature_load (n : Nat) : Nat := n\n'
                    'end Field\n'
                    'namespace Scalar\n'
                    'def check_overflow (n : Nat) : Bool := n > 0\n'
                    'end Scalar\n'
                    'theorem t (n : Nat) : Field.fe_normalize_weak n = n ∧ Field.gej_add_ge_impl n = n\n'
                    '    ∧ Scalar.check_overflow n = (n > 0) ∧ Field.signature_load n = n := ⟨rfl, rfl, rfl, rfl⟩\n'
                ),
            })
            self.assertEqual(kinds(proved_errors(root, 'm')), [('secp256k1_ecdsa_recoverable_signature_load', 'no_def')])

    def test_other_scope_class_is_not_borrowed(self):
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            lean_model(root, 'm', 'proved key.h KeyPair::IsValid\nlinked key.h CKey::IsValid\n', {
                'K.lean': (
                    'structure CKey where\n'
                    '  k : Nat\n'
                    'def CKey.isValid (c : CKey) : Bool := c.k > 0\n'
                    'theorem t (c : CKey) : c.isValid = (c.k > 0) := rfl\n'
                ),
            })
            self.assertEqual(kinds(proved_errors(root, 'm')), [('KeyPair::IsValid', 'no_def')])

    def test_generic_name_needs_matching_class(self):
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            lean_model(root, 'm', 'proved script/interpreter.cpp ConditionStack::empty\n', {
                'V.lean': (
                    'structure FeeFrac where\n'
                    '  fee : Nat\n'
                    'def FeeFrac.empty : FeeFrac := ⟨0⟩\n'
                    'structure ConditionStack where\n'
                    '  n : Nat\n'
                    'def ConditionStack.allTrue (c : ConditionStack) : Bool := c.n == 0\n'
                    'theorem t : FeeFrac.empty.fee = 0 := rfl\n'
                ),
            })
            self.assertEqual(kinds(proved_errors(root, 'm')), [('ConditionStack::empty', 'no_def')])

    def test_required_package_definitions_count(self):
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            common = root / 'lean' / 'common'
            (common / 'Common').mkdir(parents=True)
            (common / 'lakefile.toml').write_text('name = "common"\n')
            (common / 'Common' / 'Bytes.lean').write_text(
                'def castToBool (b : List Nat) : Bool := b.any (· != 0)\n'
                'theorem castToBool_nil : castToBool [] = false := rfl\n'
            )
            lean_model(root, 'm', 'proved script/interpreter.cpp CastToBool\n', {
                'lakefile.toml': 'name = "m"\n\n[[require]]\nname = "common"\npath = "../../common"\n',
                'V.lean': 'def other : Nat := 0\n',
            })
            self.assertEqual(proved_errors(root, 'm'), [])

    def test_flat_lean_package(self):
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            mdir = root / 'lean' / 'flat'
            mdir.mkdir(parents=True)
            (mdir / 'A.lean').write_text('def interpret (n : Nat) : Nat := n\n')
            (mdir / 'scope').write_text('proved util/asmap.cpp Interpret\n')
            self.assertEqual(kinds(spec_lint.analyze_proved_scope(str(root), 'lean/flat')), [('Interpret', 'no_theorem')])

    def test_tla_theorem_reference(self):
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            mdir = root / 'models' / 'tm'
            (mdir / 'specs').mkdir(parents=True)
            (mdir / 'specs' / 'Tm.tla').write_text(
                '---- MODULE Tm ----\n'
                'EXTENDS Naturals\n'
                'AddPeer(p) == p + 1\n'
                'RemovePeer(p) == p - 1\n'
                'THEOREM AddPeerMono ==\n'
                '    \\A p \\in Nat : AddPeer(p) > p\n'
                '====\n'
            )
            (mdir / 'scope').write_text('proved net.cpp CConnman::AddPeer CConnman::RemovePeer CConnman::Missing\n')
            errs = spec_lint.analyze_proved_scope(str(root), 'models/tm')
            self.assertEqual(kinds(errs), [('CConnman::Missing', 'no_def'), ('CConnman::RemovePeer', 'no_theorem')])

    def test_non_proved_entries_ignored(self):
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            lean_model(root, 'm', 'linked a.cpp Nothing\n', {
                'A.lean': 'def x : Nat := 0\n',
            })
            self.assertEqual(proved_errors(root, 'm'), [])

    def test_cli_reports_and_strict_fails(self):
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            lean_model(root, 'm', 'proved pow.cpp GetNextWorkRequired CheckProofOfWork\n', {
                'Pow.lean': 'def getNextWorkRequired (n : Nat) : Nat := n\n',
            }, link=True)
            p = run_spec_lint(root, '--strict', 'm')
            self.assertEqual(p.returncode, 1, p.stdout + p.stderr)
            self.assertIn('Proved Errs', p.stdout)
            self.assertIn('[proved-no-theorem]', p.stdout)
            self.assertIn('[proved-no-def]', p.stdout)
            self.assertIn('`CheckProofOfWork` names no model definition', p.stdout)
            pj = run_spec_lint(root, '--json', 'm')
            rows = json.loads(pj.stdout)
            self.assertEqual(kinds(rows[0]['proved_errors']), [('CheckProofOfWork', 'no_def'), ('GetNextWorkRequired', 'no_theorem')])


if __name__ == '__main__':
    unittest.main()

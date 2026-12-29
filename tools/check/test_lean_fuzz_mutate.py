import ast
import io
import json
import os
import re
import sys
import tempfile
import threading
import tokenize
import unittest
from unittest import mock
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
TOOLS_DIR = ROOT / 'tools'
if str(TOOLS_DIR) not in sys.path:
    sys.path.insert(0, str(TOOLS_DIR))

import mutate

EXPECTED_LEAN = (
    'args',
    'asmap',
    'bech32',
    'bip352',
    'blockcheck',
    'clusterlinearize',
    'cmpctblock',
    'coinselection',
    'consensus_ser',
    'crypto_prim',
    'eviction',
    'filters',
    'http_parse',
    'merkleblock',
    'miniscript',
    'minisketch',
    'muhash',
    'net_ser',
    'pow_arith',
    'psbt',
    'rbf_diagram',
    'script',
    'secp256k1',
    'strencodings',
    'txcheck',
    'txgraph_core',
    'utxo_ser',
    'v2crypto',
    'versionbits',
)


class LeanFuzzMutateTest(unittest.TestCase):
    def test_all_packages_discovered_from_fuzz_build(self):
        discovered = {name: (kind, rel) for name, kind, rel in mutate.discover_models(str(ROOT))}
        found = tuple(sorted(p.name for p in (ROOT / 'lean').iterdir() if mutate.lean_fuzz_info(str(ROOT), p.name)))
        self.assertEqual(found, EXPECTED_LEAN)
        for pkg in EXPECTED_LEAN:
            info = mutate.lean_fuzz_info(str(ROOT), pkg)
            self.assertTrue(info['prefix'], pkg)
            self.assertTrue(info['core_srcs'], pkg)
            self.assertTrue((ROOT / 'lean' / pkg / 'scope').is_file(), f'missing scope for {pkg}')
            self.assertIn(pkg, discovered, f'{pkg} missing from discover_models()')
            self.assertEqual(discovered[pkg][1], f'lean/{pkg}')
        self.assertEqual(mutate.lean_fuzz_info(str(ROOT), 'pow_arith')['modes'][:2], ['compact', 'next_work'])
        secp = mutate.lean_fuzz_info(str(ROOT), 'secp256k1')
        self.assertEqual((secp['replay'], secp['vendor_dirs']), ('env', ['secp256k1']))
        self.assertIn('ecdh', secp['areas'])
        self.assertIn('der', secp['modes'])
        self.assertEqual(secp['rows']['ecdh'], 'ecdh')
        self.assertEqual(mutate.lean_fuzz_info(str(ROOT), 'muhash')['replay'], 'env')
        self.assertEqual(mutate.lean_fuzz_info(str(ROOT), 'script')['replay'], 'env')
        self.assertEqual(mutate.lean_fuzz_info(str(ROOT), 'eviction')['replay'], 'prefix')

    def test_select_mutation_backend_resolution(self):
        for pkg in (
            'args', 'asmap', 'bech32', 'bip352', 'crypto_prim', 'filters', 'http_parse', 'minisketch', 'muhash',
            'pow_arith', 'psbt', 'rbf_diagram', 'script', 'strencodings', 'txcheck', 'txgraph_core', 'v2crypto',
        ):
            b, tgt, mdir = mutate.select_mutation_backend(str(ROOT), pkg, False)
            self.assertEqual((b, tgt, Path(mdir)), ('lean_fuzz', pkg, ROOT / 'lean' / pkg))
            b_p, tgt_p, mdir_p = mutate.select_mutation_backend(str(ROOT), f'lean/{pkg}', False)
            self.assertEqual((b_p, tgt_p, Path(mdir_p)), ('lean_fuzz', pkg, ROOT / 'lean' / pkg))

        for pkg in ('clusterlinearize', 'cmpctblock', 'coinselection', 'eviction', 'miniscript'):
            b_auto, _, _ = mutate.select_mutation_backend(str(ROOT), pkg, False)
            self.assertEqual(b_auto, 'fuzz_tlac')
            b_pref, tgt_p, mdir_p = mutate.select_mutation_backend(str(ROOT), f'lean/{pkg}', False)
            self.assertEqual((b_pref, tgt_p, Path(mdir_p)), ('lean_fuzz', pkg, ROOT / 'lean' / pkg))

        b_pow, tgt_pt, mdir_pt = mutate.select_mutation_backend(str(ROOT), 'pow', False)
        self.assertEqual((b_pow, tgt_pt, Path(mdir_pt)), ('fuzz_tlac', 'pow', ROOT / 'models' / 'pow'))
        b_pow_a, tgt_pa, mdir_pa = mutate.select_mutation_backend(str(ROOT), 'lean/pow_arith', False)
        self.assertEqual((b_pow_a, tgt_pa, Path(mdir_pa)), ('lean_fuzz', 'pow_arith', ROOT / 'lean' / 'pow_arith'))

        for spec in ('secp256k1', 'lean/secp256k1'):
            b_s, tgt_s, mdir_s = mutate.select_mutation_backend(str(ROOT), spec, False)
            self.assertEqual((b_s, tgt_s, Path(mdir_s)), ('lean_fuzz', 'secp256k1', ROOT / 'lean' / 'secp256k1'))

        with self.assertRaises(ValueError):
            mutate.select_mutation_backend(str(ROOT), 'pow_tla', False)

    def test_legacy_lean_backends_removed(self):
        for attr in (
            'prepare_script_reference',
            'run_script_mutant',
            'prepare_filters_reference',
            'run_filters_mutant',
            'LEAN_MODELS',
            'prepare_lean_model_reference',
            'run_lean_model_mutant',
            'TLA_MODELS',
            'TLA_MODEL_ALIASES',
            'tla_model_dir_name',
            'default_tla_configs',
            'MODULE_ORDER',
            'CONFIG_ORDER',
            'create_cxx_wrapper',
        ):
            self.assertFalse(hasattr(mutate, attr), f'legacy attribute still present: {attr}')

    def test_lean_fuzz_build_passes_tree_and_flags(self):
        info = {'pkg_dir': '/p', 'build_sh': '/p/link/fuzz_build.sh', 'prefix': 'DEMO', 'core_srcs': ['a.cpp']}
        res = mock.Mock(returncode=0, stdout='built\n/out/demo_fuzz_lean\n', stderr='')
        with mock.patch.object(mutate, 'run_killpg', return_value=res) as run:
            self.assertEqual(mutate.lean_fuzz_build(info, '/o', tree_dir='/t', san_flags='-fsanitize=fuzzer', skip_lean=True), '/out/demo_fuzz_lean')
        env = run.call_args.kwargs['env']
        self.assertEqual((env['DEMO_FUZZ_OUT'], env['DEMO_TREE'], env['DEMO_SAN_FLAGS'], env['DEMO_SKIP_LEAN']), ('/o', '/t', '-fsanitize=fuzzer', '1'))
        self.assertTrue(mutate.lean_fuzz_affected(info, 'a.cpp'))
        self.assertFalse(mutate.lean_fuzz_affected(info, 'b.cpp'))
        self.assertTrue(mutate.lean_fuzz_affected(info, 'a.h'))
        info['vendor_dirs'] = ['vend']
        self.assertTrue(mutate.lean_fuzz_affected(info, 'vend/src/x.c'))
        self.assertFalse(mutate.lean_fuzz_affected(info, 'other/x.c'))
        with mock.patch.object(mutate, 'run_killpg', return_value=res) as run:
            mutate.lean_fuzz_build(info, '/o', areas=['R1', 'R2'])
        self.assertEqual(run.call_args.kwargs['env']['DEMO_AREAS'], 'R1,R2')

    def test_vendor_tree_and_per_mode_replay(self):
        with tempfile.TemporaryDirectory() as td:
            core = Path(td) / 'src'
            for rel in ('vend/src/a.h', 'vend/src/b.c', 'vend/include/v.h', 'pubkey.cpp'):
                (core / rel).parent.mkdir(parents=True, exist_ok=True)
                (core / rel).write_text('int x;\nint y;\n', encoding='utf-8')
            info = {'vendor_dirs': ['vend'], 'core_srcs': ['pubkey.cpp']}
            mut = {'file': 'vend/src/a.h', 'line': 2, 'new_line': 'int z;'}
            tree = Path(td) / 'tree'
            mutate.write_lean_fuzz_tree(info, str(core), str(tree), mut)
            self.assertEqual((tree / 'vend/src/a.h').read_text(encoding='utf-8'), 'int x;\nint z;\n')
            self.assertTrue((tree / 'vend/src/b.c').is_file())
            self.assertTrue((tree / 'vend/include/v.h').is_file())
            tree2 = Path(td) / 'tree2'
            mutate.write_lean_fuzz_tree(info, str(core), str(tree2), dict(mut, file='pubkey.cpp'))
            self.assertEqual(sorted(p.name for p in tree2.iterdir()), ['pubkey.cpp'])
        ok = mock.Mock(returncode=0, stdout='', stderr='')
        bad = mock.Mock(returncode=1, stdout='', stderr='MISMATCH x\n')
        ref = {'corpus_dir': '/c', 'mode_corpora': [('A', '/c/A'), ('B', '/c/B')]}
        with mock.patch.object(mutate, 'run_killpg', side_effect=[ok, bad]) as run:
            rc, _, err, tag = mutate.lean_fuzz_replay(ref, '/bin/f', '/w', 60)
        self.assertEqual((rc, err, tag), (1, 'MISMATCH x\n', ' on mode B'))
        self.assertEqual([c.kwargs['env']['FUZZ_MODE'] for c in run.call_args_list], ['A', 'B'])
        self.assertEqual([c.args[0][-1] for c in run.call_args_list], ['/c/A', '/c/B'])
        with mock.patch.object(mutate, 'run_killpg', return_value=ok) as run:
            self.assertEqual(mutate.lean_fuzz_replay({'corpus_dir': '/c'}, '/bin/f', '/w', 60)[0], 0)
        self.assertEqual(run.call_args.args[0][-1], '/c')

    def _demo_pkg(self, td):
        link = Path(td) / 'lean' / 'demo' / 'link'
        (link / 'fuzz').mkdir(parents=True)
        (link / 'fuzz_build.sh').write_text(
            'FUZZ_ENV_PREFIX=DEMO\nFUZZ_CORE_SRCS=(a.cpp b.cpp)\nlocal src srcs=(a.cpp b.cpp)\nX=$T/vend/src/\n', encoding='utf-8',
        )
        (link / 'fuzz_lean.cpp').write_text('#include <lean/lean.h>\n#include "fuzz/areas.def"\nint main;\n', encoding='utf-8')
        (link / 'fuzz' / 'areas.def').write_text('AREA(R_c, cx)\nAREA(R_p, px)\nAREA(R_q, qx)\n', encoding='utf-8')
        (link / 'fuzz' / 'cx.c').write_text('#include "area.h"\nint c;\n', encoding='utf-8')
        (link / 'fuzz' / 'px.cpp').write_text(
            '#include "cpp_area.h"\n#include <crypto/h.cpp>\n  #  include "util/u.cc"\n#include <vector>\n', encoding='utf-8',
        )
        (link / 'fuzz' / 'qx.cpp').write_text('#include "cpp_area.h"\n', encoding='utf-8')
        (link / 'fuzz' / 'qx.srcs').write_text('a.cpp\nq.cpp\n\n', encoding='utf-8')
        (link / 'configs.txt').write_text(
            'R_c link match FUZZ_MODE=R_c\nR_p link match FUZZ_MODE=R_p FUZZ_LINK_SECS=25\nR_q link match FUZZ_MODE=R_q\n', encoding='utf-8',
        )
        return mutate.lean_fuzz_info(td, 'demo')

    def test_included_cpp_sources_and_rows(self):
        with tempfile.TemporaryDirectory() as td:
            info = self._demo_pkg(td)
        self.assertEqual(info['core_srcs'], ['a.cpp', 'b.cpp', 'q.cpp', 'crypto/h.cpp', 'util/u.cc'])
        self.assertEqual(info['row_srcs'], {
            'R_c': [],
            'R_p': ['a.cpp', 'b.cpp', 'crypto/h.cpp', 'util/u.cc'],
            'R_q': ['a.cpp', 'q.cpp'],
        })
        self.assertEqual((info['cpp_rows'], info['row_secs'], info['replay']), (['R_p', 'R_q'], {'R_p': 25}, 'env'))
        rows = lambda f: mutate.lean_fuzz_rows(info, f)
        self.assertEqual(rows('crypto/h.cpp'), ['R_p'])
        self.assertEqual(rows('util/u.cc'), ['R_p'])
        self.assertEqual(rows('a.cpp'), ['R_p', 'R_q'])
        self.assertEqual(rows('q.cpp'), ['R_q'])
        self.assertEqual(rows('other.cpp'), [])
        self.assertEqual(rows('vend/src/x.h'), ['R_c', 'R_p', 'R_q'])
        self.assertEqual(rows('core.h'), ['R_p', 'R_q'])
        self.assertTrue(mutate.lean_fuzz_affected(info, 'crypto/h.cpp'))
        self.assertFalse(mutate.lean_fuzz_affected(info, 'other.cpp'))
        self.assertEqual(mutate.lean_fuzz_rows({'core_srcs': ['a.cpp']}, 'a.cpp'), ['*'])
        self.assertEqual(mutate.lean_fuzz_rows({'core_srcs': ['a.cpp']}, 'z.cpp'), [])

    def test_secp_included_sources_and_other_packages_unchanged(self):
        secp = mutate.lean_fuzz_info(str(ROOT), 'secp256k1')
        for f in ('crypto/sha256.cpp', 'script/interpreter.cpp', 'pubkey.cpp', 'key.cpp'):
            self.assertIn(f, secp['core_srcs'])
        self.assertEqual(sorted(mutate.lean_fuzz_rows(secp, 'crypto/sha256.cpp')), ['sha256_core', 'sha256d64'])
        self.assertEqual(mutate.lean_fuzz_rows(secp, 'script/interpreter.cpp'), ['der'])
        self.assertEqual(mutate.lean_fuzz_rows(secp, 'hash.cpp'), [])
        self.assertIn('coresign', mutate.lean_fuzz_rows(secp, 'key.cpp'))
        self.assertNotIn('field', mutate.lean_fuzz_rows(secp, 'pubkey.h'))
        self.assertEqual(mutate.lean_fuzz_rows(secp, 'secp256k1/src/group_impl.h'), secp['areas'])
        for pkg in EXPECTED_LEAN:
            if pkg == 'secp256k1':
                continue
            info = mutate.lean_fuzz_info(str(ROOT), pkg)
            text = (ROOT / 'lean' / pkg / 'link' / 'fuzz_build.sh').read_text(encoding='utf-8')
            base = re.search(r'^FUZZ_CORE_SRCS=\(?([^)\n]*)\)?$', text, re.M).group(1).split()
            self.assertEqual(info['core_srcs'][:len(base)], base, pkg)
            self.assertEqual((info['row_srcs'], info['replay'] == 'env'), ({}, bool(info['modes']) and info['replay'] != 'filter'), pkg)
            for f in info['core_srcs'] + ['zz_unlinked.cpp', 'some.h']:
                self.assertEqual(mutate.lean_fuzz_rows(info, f), ['*'] if mutate.lean_fuzz_affected(info, f) else [], (pkg, f))

    def test_not_linked_mutant_skips_build(self):
        ref = {'info': {'core_srcs': ['a.cpp']}, 'rows': {'b.cpp': []}, 'affected': {'b.cpp': False}}
        with mock.patch.object(mutate, 'lean_fuzz_build') as build:
            res = mutate.run_lean_fuzz_mutant('demo', 3, {'file': 'b.cpp'}, '/r', '/c', '/b', '/w', ref)
        self.assertEqual(res[2:], ('NOT_LINKED', ''))
        build.assert_not_called()

    def test_not_linked_excluded_from_score_and_reported(self):
        muts = [{'file': f, 'line': 1, 'fn': 'f', 'cat': 'rel', 'orig': 'a', 'mut': 'b'} for f in ('x.cpp', 'y.cpp', 'z.cpp')]
        results = [(0, muts[0], 'KILLED', 'replay:MISMATCH'), (1, muts[1], 'SURVIVED', ''), (2, muts[2], 'NOT_LINKED', '')]
        rec, *_ = mutate._summarize_model_results('m', 'lean_fuzz', 'fast', '', '/', muts, muts, {}, results, 1.0, 1.0)
        self.assertEqual((rec['killed'], rec['survived'], rec['not_linked'], rec['valid'], rec['mutation_score']), (1, 1, 1, 2, 50.0))
        self.assertEqual(rec['by_file']['z.cpp'], {'KILLED': 0, 'SURVIVED': 0, 'BUILD_ERR': 0, 'NOT_LINKED': 1})
        self.assertEqual([s['file'] for s in rec['survivors']], ['y.cpp'])
        with tempfile.TemporaryDirectory() as td:
            path = str(Path(td) / 'm.json')
            mutate._write_json_output(path, rec, merge=True)
            merged = mutate._merge_mutate_json(path, dict(rec, model='n', model_dir='n'))
        self.assertEqual((merged['totals']['not_linked'], merged['totals']['by_operator']['rel']['not_linked']), (2, 2))

    def _env_ref(self, td):
        corpora = []
        for row in ('R_c', 'R_p', 'R_q'):
            d = Path(td) / 'corpus' / row
            d.mkdir(parents=True)
            (d / 'x').write_bytes(b'1')
            corpora.append((row, str(d)))
        (Path(td) / 'core').mkdir()
        (Path(td) / 'core' / 'a.cpp').write_text('int a;\n', encoding='utf-8')
        return {
            'info': {'core_srcs': ['a.cpp'], 'vendor_dirs': []}, 'corpus_dir': str(Path(td) / 'corpus'),
            'mode_corpora': corpora, 'build_areas': ['R_c', 'R_p', 'R_q'], 'rows': {'a.cpp': ['R_p', 'R_q']},
            'affected': {'a.cpp': True}, 'fuzz_secs': {'R_c': 2, 'R_p': 5, 'R_q': 10}, 'row_replay_secs': {'R_q': 1.5},
            'ref_bin': '/ref/bin',
        }

    def test_env_mutant_builds_affected_rows_and_fuzzes_after_replay(self):
        mut = {'file': 'a.cpp', 'line': 1, 'new_line': 'int b;'}
        ok = mock.Mock(returncode=0, stdout='', stderr='')
        with tempfile.TemporaryDirectory() as td:
            ref = self._env_ref(td)
            calls = []

            def fake(cmd, env=None, text=False, timeout=None, check=False):
                calls.append((cmd, env.get('FUZZ_MODE'), timeout))
                if '-runs=0' in cmd or cmd[0] == '/ref/bin':
                    return ok
                if env.get('FUZZ_MODE') == 'R_q':
                    art = next(a for a in cmd if a.startswith('-artifact_prefix=')).split('=', 1)[1]
                    Path(art, 'crash-1').write_bytes(b'z')
                    return mock.Mock(returncode=1, stdout='', stderr='SECP256K1 DIFF MISMATCH area=R_q\n')
                return ok

            with mock.patch.object(mutate, 'lean_fuzz_build', return_value='/m/bin') as build, \
                    mock.patch.object(mutate, 'run_killpg', side_effect=fake):
                res = mutate.run_lean_fuzz_mutant('demo', 0, mut, td, str(Path(td) / 'core'), '', td, ref)
            self.assertEqual(res[2:], ('KILLED', 'fuzz:R_q:SECP256K1 DIFF MISMATCH area=R_q'))
            self.assertEqual(build.call_args.kwargs['areas'], ['R_p', 'R_q'])
            self.assertEqual(build.call_args.kwargs['build_jobs'], mutate.LEAN_MUT_BUILD_JOBS)
            replays = [(c[1], c[0][-1]) for c in calls if '-runs=0' in c[0]]
            self.assertEqual([r for r, _ in replays], ['R_p', 'R_q'])
            fuzz = [c for c in calls if c[0][0] == '/m/bin' and '-runs=0' not in c[0]]
            self.assertEqual([c[1] for c in fuzz], ['R_p', 'R_q'])
            q = fuzz[1][0]
            self.assertEqual(q[2], ref['mode_corpora'][2][1])
            self.assertTrue(q[1].endswith('fz_R_q'))
            for flag in ('-seed=7', '-len_control=0', '-max_total_time=14'):
                self.assertIn(flag, q)
            self.assertIn('-max_total_time=6', fuzz[0][0])
            self.assertEqual(calls[-1][0][0], '/ref/bin')

            calls.clear()
            bad = mock.Mock(returncode=1, stdout='', stderr='')
            with mock.patch.object(mutate, 'lean_fuzz_build', return_value='/m/bin'), \
                    mock.patch.object(mutate, 'run_killpg', side_effect=lambda cmd, **kw: bad if cmd[0] == '/ref/bin' else fake(cmd, **kw)):
                res = mutate.run_lean_fuzz_mutant('demo', 1, mut, td, str(Path(td) / 'core'), '', td, ref)
            self.assertEqual(res[2:], ('SURVIVED', 'ref_fails:R_q'))

            fail = mock.Mock(returncode=1, stdout='', stderr='MISMATCH r\n')
            with mock.patch.object(mutate, 'lean_fuzz_build', return_value='/m/bin'), \
                    mock.patch.object(mutate, 'run_killpg', return_value=fail) as run:
                res = mutate.run_lean_fuzz_mutant('demo', 2, mut, td, str(Path(td) / 'core'), '', td, ref)
            self.assertEqual(res[2:], ('KILLED', 'replay:MISMATCH r'))
            self.assertEqual(run.call_count, 1)

    def test_staged_build_and_spare_slots(self):
        rows = [f'R{i}' for i in range(9)]
        times = {r: 9 - i for i, r in enumerate(rows)}
        ref = {'row_replay_secs': times}
        self.assertEqual(mutate.lean_fuzz_row_stages(ref, rows), [['R8', 'R7', 'R6'], ['R5', 'R4', 'R3', 'R2', 'R1', 'R0']])
        self.assertEqual(mutate.lean_fuzz_row_stages(ref, rows[:4]), [['R3', 'R2', 'R1', 'R0']])
        slot_ref = {}
        go = mutate.lean_fuzz_slot_runner(lambda i, m: (i, m), slot_ref, 2)
        self.assertEqual(go(0, 'a'), (0, 'a'))
        self.assertFalse(slot_ref['spare'].acquire(blocking=False))
        go(1, 'b')
        self.assertTrue(slot_ref['spare'].acquire(blocking=False))
        mut = {'file': 'a.cpp', 'line': 1, 'new_line': 'int b;'}
        with tempfile.TemporaryDirectory() as td:
            (Path(td) / 'core').mkdir()
            (Path(td) / 'core' / 'a.cpp').write_text('int a;\n', encoding='utf-8')
            corpora = [(r, str(Path(td) / r)) for r in rows]
            ref = {
                'info': {'core_srcs': ['a.cpp'], 'vendor_dirs': []}, 'corpus_dir': td, 'mode_corpora': corpora,
                'build_areas': rows, 'rows': {'a.cpp': rows}, 'affected': {'a.cpp': True}, 'row_replay_secs': times,
                'fuzz_secs': {r: 2 for r in rows}, 'ref_bin': '/ref/bin', 'spare': threading.Semaphore(3),
            }
            seen = []

            def fake(cmd, env=None, text=False, timeout=None, check=False):
                if cmd[0] == '/ref/bin':
                    return mock.Mock(returncode=0, stdout='', stderr='')
                seen.append((cmd[0], env.get('FUZZ_MODE'), '-runs=0' in cmd))
                if not seen[-1][2] and env.get('FUZZ_MODE') in ('R1', 'R4'):
                    art = next(a for a in cmd if a.startswith('-artifact_prefix=')).split('=', 1)[1]
                    Path(art, 'crash-1').write_bytes(b'z')
                    return mock.Mock(returncode=1, stdout='', stderr=f'MISMATCH {env["FUZZ_MODE"]}\n')
                return mock.Mock(returncode=0, stdout='', stderr='')

            bins = iter(['/m/b0', '/m/b1'])
            with mock.patch.object(mutate, 'lean_fuzz_build', side_effect=lambda *a, **k: next(bins)) as build, \
                    mock.patch.object(mutate, 'run_killpg', side_effect=fake):
                res = mutate.run_lean_fuzz_mutant('demo', 0, mut, td, str(Path(td) / 'core'), '', td, ref)
            self.assertEqual([c.kwargs['areas'] for c in build.call_args_list], [['R8', 'R7', 'R6'], ['R5', 'R4', 'R3', 'R2', 'R1', 'R0']])
            self.assertEqual([(b, r) for b, r, rp in seen if rp], [('/m/b0', 'R8'), ('/m/b0', 'R7'), ('/m/b0', 'R6')] + [('/m/b1', r) for r in ('R5', 'R4', 'R3', 'R2', 'R1', 'R0')])
            self.assertEqual(res[2:], ('KILLED', 'fuzz:R4:MISMATCH R4'))
            self.assertTrue(all(b == '/m/b0' for b, r, rp in seen if not rp and r in ('R8', 'R7', 'R6')))
            self.assertEqual(sum(ref['spare'].acquire(blocking=False) for _ in range(4)), 3)

            fail = iter([mock.Mock(returncode=1, stdout='', stderr='MISMATCH x\n')])
            with mock.patch.object(mutate, 'lean_fuzz_build', return_value='/m/b') as build, \
                    mock.patch.object(mutate, 'run_killpg', side_effect=lambda *a, **k: next(fail)):
                res = mutate.run_lean_fuzz_mutant('demo', 1, mut, td, str(Path(td) / 'core'), '', td, ref)
            self.assertEqual((res[2], build.call_count), ('KILLED', 1))

    def test_fuzz_kill_cancels_queued_rows(self):
        with tempfile.TemporaryDirectory() as td:
            rows = ['A', 'B', 'C']
            ref = {'mode_corpora': [(r, td) for r in rows], 'fuzz_secs': {}, 'ref_bin': '/ref/bin'}
            calls = []

            def fake(cmd, env=None, text=False, timeout=None, check=False):
                if cmd[0] == '/ref/bin':
                    return mock.Mock(returncode=0, stdout='', stderr='')
                calls.append(env['FUZZ_MODE'])
                art = next(a for a in cmd if a.startswith('-artifact_prefix=')).split('=', 1)[1]
                Path(art, 'crash-1').write_bytes(b'z')
                return mock.Mock(returncode=1, stdout='', stderr='MISMATCH\n')

            with mock.patch.object(mutate, 'run_killpg', side_effect=fake):
                res = mutate.lean_fuzz_mutant_fuzz(ref, td, [(r, '/m/b') for r in rows])
        self.assertEqual(res, ('KILLED', 'fuzz:A:MISMATCH'))
        self.assertEqual(calls[0], 'A')

    def test_prefix_mutant_has_no_fuzz_phase(self):
        ok = mock.Mock(returncode=0, stdout='', stderr='')
        with tempfile.TemporaryDirectory() as td:
            (Path(td) / 'a.cpp').write_text('int a;\n', encoding='utf-8')
            ref = {'info': {'core_srcs': ['a.cpp']}, 'corpus_dir': td, 'rows': {'a.cpp': ['*']}, 'affected': {'a.cpp': True}}
            with mock.patch.object(mutate, 'lean_fuzz_build', return_value='/m/bin') as build, \
                    mock.patch.object(mutate, 'run_killpg', return_value=ok) as run:
                res = mutate.run_lean_fuzz_mutant('demo', 0, {'file': 'a.cpp', 'line': 1, 'new_line': 'int b;'}, td, td, '', td, ref)
        self.assertEqual(res[2:], ('SURVIVED', ''))
        self.assertIsNone(build.call_args.kwargs['areas'])
        self.assertEqual(run.call_count, 1)

    def _fake_warm(self, calls):
        def fake(cmd, env=None, text=False, timeout=None, check=False):
            mode = env.get('FUZZ_MODE')
            calls.append((mode, cmd))
            if '-runs=0' in cmd:
                return mock.Mock(returncode=0, stdout='', stderr='')
            Path(cmd[1], f'n{len(calls)}').write_bytes(b'x')
            n = 100000 if mode == 'R_c' else 300
            return mock.Mock(returncode=0, stdout='', stderr=f'Done {n} runs in 10 second(s)\n')
        return fake

    def test_warmup_extends_slow_env_rows(self):
        self.assertEqual(mutate.lean_fuzz_done_runs('#1 INITED\nDone 331 runs in 10 second(s)\n'), (331, 10))
        self.assertEqual(mutate.lean_fuzz_done_runs(''), (0, 0))
        self.assertEqual(mutate.lean_fuzz_warm_plan({'replay': 'env', 'row_secs': {'R_p': 25}}, 'R_p', 10), (25, mutate.LEAN_WARM_MIN_RUNS, mutate.LEAN_WARM_MAX_SECS))
        self.assertEqual(mutate.lean_fuzz_warm_plan({'replay': 'prefix'}, 'm', 3), (3, 0, 0))
        self.assertEqual(mutate.lean_fuzz_fuzz_secs(33.0), mutate.LEAN_MUT_FUZZ_MAX_SECS)
        self.assertEqual(mutate.lean_fuzz_fuzz_secs(5000.0), mutate.LEAN_MUT_FUZZ_MIN_SECS)
        self.assertEqual(mutate.lean_fuzz_fuzz_secs(400.0), 5)
        self.assertEqual(mutate.lean_fuzz_fuzz_secs(0.0), mutate.LEAN_MUT_FUZZ_MAX_SECS)
        with tempfile.TemporaryDirectory() as td:
            info = self._demo_pkg(td)
            calls = []
            muts = [{'file': 'crypto/h.cpp'}, {'file': 'zz.cpp'}, {'file': 'vend/src/v.h'}]
            with mock.patch.object(mutate, 'lean_fuzz_info', return_value=info), \
                    mock.patch.object(mutate, 'lean_fuzz_build', return_value='/bin/f'), \
                    mock.patch.object(mutate, 'run_killpg', side_effect=self._fake_warm(calls)), \
                    mock.patch('builtins.print'):
                ref = mutate.prepare_lean_fuzz_reference('demo', td, td, td, str(Path(td) / 'w'), None, 4, muts)
        warm = {}
        for mode, cmd in calls:
            if '-runs=0' not in cmd:
                warm.setdefault(mode, []).append([a for a in cmd if a.startswith(('-seed=', '-max_total_time=', '-runs='))])
        self.assertEqual(warm['R_c'], [['-seed=1', '-max_total_time=10']])
        self.assertEqual(warm['R_p'], [['-seed=1', '-max_total_time=25'], ['-seed=2', f'-runs={2 + mutate.LEAN_WARM_MIN_RUNS - 300}', f'-max_total_time={mutate.LEAN_WARM_MAX_SECS - 10}']])
        self.assertEqual(warm['R_q'][1][0], '-seed=2')
        self.assertEqual(ref['rows'], {'crypto/h.cpp': ['R_p'], 'vend/src/v.h': ['R_c', 'R_p', 'R_q'], 'zz.cpp': []})
        self.assertEqual(ref['affected'], {'crypto/h.cpp': True, 'vend/src/v.h': True, 'zz.cpp': False})
        self.assertEqual(ref['fuzz_secs'], {'R_c': mutate.LEAN_MUT_FUZZ_MIN_SECS, 'R_p': mutate.LEAN_MUT_FUZZ_MAX_SECS, 'R_q': mutate.LEAN_MUT_FUZZ_MAX_SECS})
        self.assertEqual(sorted(ref['row_replay_secs']), ['R_c', 'R_p', 'R_q'])

    def test_configs_select_rows_and_reject_unknown(self):
        with tempfile.TemporaryDirectory() as td:
            info = self._demo_pkg(td)
            calls = []
            with mock.patch.object(mutate, 'lean_fuzz_info', return_value=info), \
                    mock.patch.object(mutate, 'lean_fuzz_build', return_value='/bin/f') as build, \
                    mock.patch.object(mutate, 'run_killpg', side_effect=self._fake_warm(calls)), \
                    mock.patch('builtins.print'):
                ref = mutate.prepare_lean_fuzz_reference('demo', td, td, td, str(Path(td) / 'w'), 1, 4, [{'file': 'a.cpp'}], modes=['R_q'])
                self.assertEqual((ref['build_areas'], ref['rows']), (['R_q'], {'a.cpp': ['R_q']}))
                self.assertEqual(build.call_args_list[0].kwargs['areas'], ['R_q'])
                build.reset_mock()
                with self.assertRaisesRegex(ValueError, 'unknown --configs row for demo: R_typo'):
                    mutate.prepare_lean_fuzz_reference('demo', td, td, td, str(Path(td) / 'w2'), 1, 4, [], modes=['R_q', 'R_typo'])
                build.assert_not_called()

    def test_summarize_fuzz_kill(self):
        self.assertEqual(
            mutate.summarize_fuzz_kill('o2', -6, '', 'MISMATCH in compact: core_len=4 lean_len=4\n'),
            'o2:MISMATCH in compact: core_len=4 lean_len=4',
        )
        self.assertEqual(
            mutate.summarize_fuzz_kill('o2', -6, '', 'Assertion `x > 0` failed.\n'),
            'o2:Assertion `x > 0` failed.',
        )
        self.assertEqual(mutate.summarize_fuzz_kill('o2', -6, '', ''), 'o2:rc(-6)')

    def test_zero_comments_and_zero_docstrings_in_new_files(self):
        for path in (TOOLS_DIR / 'mutate.py', Path(__file__).resolve()):
            src = path.read_text(encoding='utf-8')
            for tok in tokenize.generate_tokens(io.StringIO(src).readline):
                if tok.type == tokenize.COMMENT:
                    is_shebang = tok.start == (1, 0) and tok.string == '#!/usr/bin/env python3'
                    self.assertTrue(is_shebang, f'comment in {path}:{tok.start[0]}: {tok.string}')
            tree = ast.parse(src, filename=str(path))
            for node in ast.walk(tree):
                if isinstance(node, (ast.Module, ast.ClassDef, ast.FunctionDef, ast.AsyncFunctionDef)):
                    self.assertIsNone(ast.get_docstring(node, clean=False), f'docstring in {path}')



class LeanFuzzMutantFuzzCancelTest(unittest.TestCase):
    def test_kill_cancels_pending_rows_without_error(self):
        gate = threading.Event()

        def fake(ref, row, bin_path, cdir, job_dir):
            if row == 'A':
                return 'KILLED', 'fuzz:A'
            gate.wait(5)
            return 'SURVIVED', ''

        rows = [chr(ord('A') + i) for i in range(6)]
        ref = {'mode_corpora': [(r, '/c') for r in rows], 'spare': threading.Semaphore(1)}
        with mock.patch.object(mutate, 'lean_fuzz_fuzz_row', side_effect=fake):
            t = threading.Timer(0.5, gate.set)
            t.start()
            status, why = mutate.lean_fuzz_mutant_fuzz(ref, '/tmp', [(r, 'bin') for r in rows])
            t.cancel()
        self.assertEqual((status, why), ('KILLED', 'fuzz:A'))

class LeanFuzzCorpusCacheTest(unittest.TestCase):
    def _make_env_pkg(self, td):
        link = Path(td) / 'lean' / 'demo' / 'link'
        lean_dir = Path(td) / 'lean' / 'demo' / 'lean'
        common_dir = Path(td) / 'lean' / 'common' / 'Common'
        core = Path(td) / 'core'
        (link / 'fuzz').mkdir(parents=True)
        lean_dir.mkdir(parents=True)
        common_dir.mkdir(parents=True)
        core.mkdir(parents=True)
        (core / 'a.cpp').write_text('int a() { return 1; }\n', encoding='utf-8')
        (core / 'b.cpp').write_text('int b() { return 2; }\n', encoding='utf-8')
        (link / 'fuzz_build.sh').write_text(
            'FUZZ_ENV_PREFIX=DEMO\nFUZZ_COMMON_OBJS=(Common/Wire)\nFUZZ_CORE_SRCS=(a.cpp b.cpp)\nlocal src srcs=(a.cpp b.cpp)\n',
            encoding='utf-8',
        )
        (link / 'fuzz_lean.cpp').write_text('#include <lean/lean.h>\n#include "fuzz/areas.def"\nint main;\n', encoding='utf-8')
        (link / 'fuzz' / 'areas.def').write_text('AREA(R_c, cx)\nAREA(R_p, px)\nAREA(R_q, qx)\n', encoding='utf-8')
        (link / 'fuzz' / 'cx.c').write_text('#include "area.h"\nint c;\n', encoding='utf-8')
        (link / 'fuzz' / 'px.cpp').write_text('#include "cpp_area.h"\n', encoding='utf-8')
        (link / 'fuzz' / 'qx.cpp').write_text('#include "cpp_area.h"\n', encoding='utf-8')
        (link / 'configs.txt').write_text(
            'R_c link match FUZZ_MODE=R_c\nR_p link match FUZZ_MODE=R_p\nR_q link match FUZZ_MODE=R_q\n',
            encoding='utf-8',
        )
        (lean_dir / 'lakefile.toml').write_text('name = "demo"\n[[require]]\nname = "common"\npath = "../../common"\n', encoding='utf-8')
        (lean_dir / 'Demo.lean').write_text('def x := 1\n', encoding='utf-8')
        (common_dir / 'Wire.lean').write_text('def w := 1\n', encoding='utf-8')
        return str(core)

    def _make_forced_mode_pkg(self, td):
        link = Path(td) / 'lean' / 'pref' / 'link'
        lean_dir = Path(td) / 'lean' / 'pref' / 'lean'
        core = Path(td) / 'core'
        link.mkdir(parents=True)
        lean_dir.mkdir(parents=True)
        core.mkdir(parents=True)
        (core / 'p.cpp').write_text('int p() { return 1; }\n', encoding='utf-8')
        (link / 'fuzz_build.sh').write_text('FUZZ_ENV_PREFIX=PREF\nFUZZ_CORE_SRCS=(p.cpp)\n', encoding='utf-8')
        (link / 'fuzz_lean.cpp').write_text('int forced_mode() { return 0; }\n', encoding='utf-8')
        (link / 'configs.txt').write_text('m0 link match FUZZ_MODE=m0\nm1 link match FUZZ_MODE=m1\n', encoding='utf-8')
        (lean_dir / 'Pref.lean').write_text('def p := 1\n', encoding='utf-8')
        return str(core)

    def _make_default_pkg(self, td):
        link = Path(td) / 'lean' / 'solo' / 'link'
        core = Path(td) / 'core'
        link.mkdir(parents=True)
        core.mkdir(parents=True)
        (core / 's.cpp').write_text('int s() { return 1; }\n', encoding='utf-8')
        (link / 'fuzz_build.sh').write_text('FUZZ_ENV_PREFIX=SOLO\nFUZZ_CORE_SRCS=(s.cpp)\n', encoding='utf-8')
        (link / 'fuzz_lean.cpp').write_text('int solo() { return -1; }\n', encoding='utf-8')
        return str(core)

    def _fake_run(self, calls, rates=None, unavailable=()):
        rates = rates or {}

        def fake(cmd, env=None, text=False, timeout=None, check=False):
            mode = env.get('FUZZ_MODE') if env else None
            calls.append((mode, list(cmd)))
            if '-runs=0' in cmd:
                return mock.Mock(returncode=0, stdout='', stderr='')
            if mode in unavailable:
                return mock.Mock(returncode=1, stdout='', stderr=f'{mode} {mutate.LEAN_FUZZ_UNAVAILABLE}\n')
            Path(cmd[1], f'in_{mode or "def"}').write_bytes(f'payload_{mode or "def"}'.encode('utf-8'))
            n = rates.get(mode, 50000)
            return mock.Mock(returncode=0, stdout='', stderr=f'Done {n} runs in 10 second(s)\n')

        return fake

    def test_cold_miss_populates_cache_and_warm_hit_skips_warmup_env_and_forced_mode(self):
        with tempfile.TemporaryDirectory() as td:
            core = self._make_env_pkg(td)
            calls = []
            rates = {'R_c': 50000, 'R_p': 4000, 'R_q': 300}
            with mock.patch.object(mutate, 'lean_fuzz_build', return_value='/bin/f') as build, \
                    mock.patch.object(mutate, 'run_killpg', side_effect=self._fake_run(calls, rates=rates)), \
                    mock.patch('builtins.print') as pr:
                ref1 = mutate.prepare_lean_fuzz_reference(
                    'demo', td, core, td, str(Path(td) / 'w1'), 5, 4, [{'file': 'a.cpp'}],
                )
            self.assertEqual((ref1['corpus_cache_hits'], ref1['corpus_cache_total']), (0, 3))
            self.assertEqual(build.call_count, 2)
            self.assertTrue(build.call_args_list[1].kwargs['skip_lean'])
            for idx, m in enumerate(('R_c', 'R_p', 'R_q')):
                mdir = Path(td) / 'out' / 'mutate_corpus' / 'demo' / m
                meta = json.loads((mdir / 'meta.json').read_text(encoding='utf-8'))
                self.assertEqual(meta['schema'], mutate.LEAN_CORPUS_CACHE_SCHEMA)
                self.assertEqual((meta['pkg'], meta['mode'], meta['replay'], meta['m_idx']), ('demo', m, 'env', idx))
                self.assertEqual(len(meta['fingerprint']), 64)
                self.assertFalse(meta['skipped'])
                self.assertGreaterEqual(meta['corpus_files'], 1)
                self.assertGreater(meta['corpus_bytes'], 0)
                self.assertTrue((mdir / 'files' / f'in_{m}').is_file())
            self.assertIn('cached=0/3', pr.call_args[0][0])

            calls.clear()
            with mock.patch.object(mutate, 'lean_fuzz_build', return_value='/bin/ref') as build, \
                    mock.patch.object(mutate, 'run_killpg', side_effect=self._fake_run(calls, rates=rates)), \
                    mock.patch('builtins.print') as pr:
                ref2 = mutate.prepare_lean_fuzz_reference(
                    'demo', td, core, td, str(Path(td) / 'w2'), 5, 4, [{'file': 'a.cpp'}],
                )
            self.assertEqual((ref2['corpus_cache_hits'], ref2['corpus_cache_total']), (3, 3))
            self.assertEqual((ref2['build_secs'], ref2['warmup_secs']), (0.0, 0.0))
            self.assertEqual(build.call_count, 1)
            self.assertFalse(build.call_args.kwargs['skip_lean'])
            self.assertEqual(build.call_args.kwargs['san_flags'], mutate.LEAN_REPLAY_SAN)
            self.assertTrue(all('-runs=0' in cmd for _, cmd in calls))
            self.assertEqual(ref2['fuzz_secs'], ref1['fuzz_secs'])
            self.assertEqual(ref2['fuzz_secs']['R_c'], mutate.LEAN_MUT_FUZZ_MIN_SECS)
            self.assertEqual(ref2['fuzz_secs']['R_p'], 5)
            self.assertEqual(ref2['fuzz_secs']['R_q'], mutate.LEAN_MUT_FUZZ_MAX_SECS)
            self.assertEqual([m for m, _ in ref2['mode_corpora']], ['R_c', 'R_p', 'R_q'])
            self.assertIn('cached=3/3', pr.call_args[0][0])

        with tempfile.TemporaryDirectory() as td:
            core = self._make_forced_mode_pkg(td)
            calls = []
            with mock.patch.object(mutate, 'lean_fuzz_build', return_value='/bin/p') as build, \
                    mock.patch.object(mutate, 'run_killpg', side_effect=self._fake_run(calls)), \
                    mock.patch('builtins.print'):
                ref1 = mutate.prepare_lean_fuzz_reference(
                    'pref', td, core, td, str(Path(td) / 'w1'), 3, 2, [{'file': 'p.cpp'}],
                )
            calls.clear()
            with mock.patch.object(mutate, 'lean_fuzz_build', return_value='/bin/p') as build, \
                    mock.patch.object(mutate, 'run_killpg', side_effect=self._fake_run(calls)), \
                    mock.patch('builtins.print'):
                ref2 = mutate.prepare_lean_fuzz_reference(
                    'pref', td, core, td, str(Path(td) / 'w2'), 2, 2, [{'file': 'p.cpp'}],
                )
            self.assertEqual((ref2['corpus_cache_hits'], ref2['corpus_cache_total']), (2, 2))
            self.assertEqual(build.call_count, 1)
            self.assertTrue(all('-runs=0' in cmd for _, cmd in calls))
            cdir = Path(ref2['corpus_dir'])
            self.assertEqual((cdir / 'm0' / 'm00_in_m0').read_bytes(), b'payload_m0')
            self.assertEqual((cdir / 'm1' / 'm01_in_m1').read_bytes(), b'payload_m1')
            self.assertEqual(ref2['corpus_files'], ref1['corpus_files'])

        with tempfile.TemporaryDirectory() as td:
            core = self._make_default_pkg(td)
            calls = []
            with mock.patch.object(mutate, 'lean_fuzz_build', return_value='/bin/s'), \
                    mock.patch.object(mutate, 'run_killpg', side_effect=self._fake_run(calls)), \
                    mock.patch('builtins.print'):
                mutate.prepare_lean_fuzz_reference('solo', td, core, td, str(Path(td) / 'w1'), 2, 1, [{'file': 's.cpp'}])
            self.assertTrue((Path(td) / 'out' / 'mutate_corpus' / 'solo' / '_default' / 'meta.json').is_file())
            calls.clear()
            with mock.patch.object(mutate, 'lean_fuzz_build', return_value='/bin/s') as build, \
                    mock.patch.object(mutate, 'run_killpg', side_effect=self._fake_run(calls)), \
                    mock.patch('builtins.print'):
                ref2 = mutate.prepare_lean_fuzz_reference('solo', td, core, td, str(Path(td) / 'w2'), 2, 1, [{'file': 's.cpp'}])
            self.assertEqual((ref2['corpus_cache_hits'], ref2['corpus_cache_total'], build.call_count), (1, 1, 1))

    def test_partial_hit_and_skipped_mode_cached(self):
        with tempfile.TemporaryDirectory() as td:
            core = self._make_env_pkg(td)
            calls = []
            with mock.patch.object(mutate, 'lean_fuzz_build', return_value='/bin/f'), \
                    mock.patch.object(mutate, 'run_killpg', side_effect=self._fake_run(calls, unavailable=('R_q',))), \
                    mock.patch('builtins.print'):
                ref_sub = mutate.prepare_lean_fuzz_reference(
                    'demo', td, core, td, str(Path(td) / 'w1'), 5, 4, [{'file': 'a.cpp'}], modes=['R_c', 'R_q'],
                )
            self.assertEqual(ref_sub['skipped_modes'], ['R_q'])
            q_meta = json.loads((Path(td) / 'out' / 'mutate_corpus' / 'demo' / 'R_q' / 'meta.json').read_text(encoding='utf-8'))
            self.assertTrue(q_meta['skipped'])

            calls.clear()
            with mock.patch.object(mutate, 'lean_fuzz_build', return_value='/bin/f') as build, \
                    mock.patch.object(mutate, 'run_killpg', side_effect=self._fake_run(calls, unavailable=('R_q',))), \
                    mock.patch('builtins.print') as pr:
                ref_full = mutate.prepare_lean_fuzz_reference(
                    'demo', td, core, td, str(Path(td) / 'w2'), 5, 4, [{'file': 'a.cpp'}],
                )
            self.assertEqual((ref_full['corpus_cache_hits'], ref_full['corpus_cache_total']), (2, 3))
            self.assertEqual(ref_full['skipped_modes'], ['R_q'])
            self.assertEqual(build.call_args_list[0].kwargs['areas'], ['R_p'])
            self.assertEqual(build.call_args_list[1].kwargs['areas'], ['R_c', 'R_p'])
            warmed_modes = [m for m, cmd in calls if '-runs=0' not in cmd]
            self.assertEqual(warmed_modes, ['R_p'])
            self.assertIn('cached=2/3', pr.call_args[0][0])

    def test_invalidation_on_source_edit_and_larger_warmup(self):
        with tempfile.TemporaryDirectory() as td:
            core = self._make_env_pkg(td)
            calls = []
            with mock.patch.object(mutate, 'lean_fuzz_build', return_value='/bin/f'), \
                    mock.patch.object(mutate, 'run_killpg', side_effect=self._fake_run(calls)), \
                    mock.patch('builtins.print'):
                mutate.prepare_lean_fuzz_reference('demo', td, core, td, str(Path(td) / 'w0'), 5, 4, [{'file': 'a.cpp'}])

            calls.clear()
            with mock.patch.object(mutate, 'lean_fuzz_build', return_value='/bin/f') as build, \
                    mock.patch.object(mutate, 'run_killpg', side_effect=self._fake_run(calls)), \
                    mock.patch('builtins.print'):
                ref_small = mutate.prepare_lean_fuzz_reference('demo', td, core, td, str(Path(td) / 'w1'), 3, 4, [{'file': 'a.cpp'}])
            self.assertEqual((ref_small['corpus_cache_hits'], build.call_count), (3, 1))

            calls.clear()
            with mock.patch.object(mutate, 'lean_fuzz_build', return_value='/bin/f') as build, \
                    mock.patch.object(mutate, 'run_killpg', side_effect=self._fake_run(calls)), \
                    mock.patch('builtins.print'):
                ref_big = mutate.prepare_lean_fuzz_reference('demo', td, core, td, str(Path(td) / 'w2'), 12, 4, [{'file': 'a.cpp'}])
            self.assertEqual((ref_big['corpus_cache_hits'], build.call_count), (0, 2))

            (Path(td) / 'lean' / 'demo' / 'link' / 'fuzz_lean.cpp').write_text(
                '#include <lean/lean.h>\n#include "fuzz/areas.def"\nint main2;\n', encoding='utf-8',
            )
            calls.clear()
            with mock.patch.object(mutate, 'lean_fuzz_build', return_value='/bin/f') as build, \
                    mock.patch.object(mutate, 'run_killpg', side_effect=self._fake_run(calls)), \
                    mock.patch('builtins.print'):
                ref_harness = mutate.prepare_lean_fuzz_reference('demo', td, core, td, str(Path(td) / 'w3'), 5, 4, [{'file': 'a.cpp'}])
            self.assertEqual((ref_harness['corpus_cache_hits'], build.call_count), (0, 2))

            (Path(core) / 'a.cpp').write_text('int a() { return 42; }\n', encoding='utf-8')
            calls.clear()
            with mock.patch.object(mutate, 'lean_fuzz_build', return_value='/bin/f') as build, \
                    mock.patch.object(mutate, 'run_killpg', side_effect=self._fake_run(calls)), \
                    mock.patch('builtins.print'):
                ref_core = mutate.prepare_lean_fuzz_reference('demo', td, core, td, str(Path(td) / 'w4'), 5, 4, [{'file': 'a.cpp'}])
            self.assertEqual((ref_core['corpus_cache_hits'], build.call_count), (0, 2))

            (Path(td) / 'lean' / 'common' / 'Common' / 'Wire.lean').write_text('def w := 2\n', encoding='utf-8')
            calls.clear()
            with mock.patch.object(mutate, 'lean_fuzz_build', return_value='/bin/f') as build, \
                    mock.patch.object(mutate, 'run_killpg', side_effect=self._fake_run(calls)), \
                    mock.patch('builtins.print'):
                ref_common = mutate.prepare_lean_fuzz_reference('demo', td, core, td, str(Path(td) / 'w5'), 5, 4, [{'file': 'a.cpp'}])
            self.assertEqual((ref_common['corpus_cache_hits'], build.call_count), (0, 2))

    def test_refresh_and_no_corpus_cache_flags_and_env(self):
        ap = mutate.build_arg_parser()
        ns = ap.parse_args(['asmap', '--refresh-corpus', '--no-corpus-cache'])
        self.assertTrue(ns.refresh_corpus)
        self.assertTrue(ns.no_corpus_cache)
        ns_def = ap.parse_args(['asmap'])
        self.assertFalse(ns_def.refresh_corpus)
        self.assertFalse(ns_def.no_corpus_cache)

        with tempfile.TemporaryDirectory() as td:
            core = self._make_forced_mode_pkg(td)
            calls = []
            with mock.patch.object(mutate, 'lean_fuzz_build', return_value='/bin/p') as build, \
                    mock.patch.object(mutate, 'run_killpg', side_effect=self._fake_run(calls)), \
                    mock.patch('builtins.print') as pr:
                ref_off = mutate.prepare_lean_fuzz_reference(
                    'pref', td, core, td, str(Path(td) / 'w0'), 3, 2, [{'file': 'p.cpp'}], use_corpus_cache=False,
                )
            self.assertEqual((ref_off['corpus_cache_hits'], build.call_count), (0, 2))
            self.assertFalse((Path(td) / 'out' / 'mutate_corpus').exists())
            self.assertIn('cached=off', pr.call_args[0][0])

            with mock.patch.object(mutate, 'lean_fuzz_build', return_value='/bin/p'), \
                    mock.patch.object(mutate, 'run_killpg', side_effect=self._fake_run(calls)), \
                    mock.patch('builtins.print'):
                mutate.prepare_lean_fuzz_reference('pref', td, core, td, str(Path(td) / 'w1'), 3, 2, [{'file': 'p.cpp'}])
            self.assertTrue((Path(td) / 'out' / 'mutate_corpus' / 'pref' / 'm0' / 'meta.json').is_file())

            calls.clear()
            with mock.patch.object(mutate, 'lean_fuzz_build', return_value='/bin/p') as build, \
                    mock.patch.object(mutate, 'run_killpg', side_effect=self._fake_run(calls)), \
                    mock.patch('builtins.print'):
                ref_rf = mutate.prepare_lean_fuzz_reference(
                    'pref', td, core, td, str(Path(td) / 'w2'), 3, 2, [{'file': 'p.cpp'}], refresh_corpus=True,
                )
            self.assertEqual((ref_rf['corpus_cache_hits'], build.call_count), (0, 2))

            calls.clear()
            with mock.patch.dict(os.environ, {'MUTATE_REFRESH_CORPUS': '1'}), \
                    mock.patch.object(mutate, 'lean_fuzz_build', return_value='/bin/p') as build, \
                    mock.patch.object(mutate, 'run_killpg', side_effect=self._fake_run(calls)), \
                    mock.patch('builtins.print'):
                ref_env = mutate.prepare_lean_fuzz_reference(
                    'pref', td, core, td, str(Path(td) / 'w3'), 3, 2, [{'file': 'p.cpp'}],
                )
            self.assertEqual((ref_env['corpus_cache_hits'], build.call_count), (0, 2))

            calls.clear()
            with mock.patch.object(mutate, 'lean_fuzz_build', return_value='/bin/p') as build, \
                    mock.patch.object(mutate, 'run_killpg', side_effect=self._fake_run(calls)), \
                    mock.patch('builtins.print'):
                ref_off2 = mutate.prepare_lean_fuzz_reference(
                    'pref', td, core, td, str(Path(td) / 'w4'), 3, 2, [{'file': 'p.cpp'}], use_corpus_cache=False,
                )
            self.assertEqual((ref_off2['corpus_cache_hits'], build.call_count), (0, 2))

    def test_safety_fallback_rewarms_on_cached_replay_failure(self):
        with tempfile.TemporaryDirectory() as td:
            core = self._make_forced_mode_pkg(td)
            calls = []
            with mock.patch.object(mutate, 'lean_fuzz_build', return_value='/bin/p'), \
                    mock.patch.object(mutate, 'run_killpg', side_effect=self._fake_run(calls)), \
                    mock.patch('builtins.print'):
                mutate.prepare_lean_fuzz_reference('pref', td, core, td, str(Path(td) / 'w1'), 3, 2, [{'file': 'p.cpp'}])

            (Path(td) / 'out' / 'mutate_corpus' / 'pref' / 'm0' / 'files' / 'in_m0').write_bytes(b'BAD_CACHED')

            replay_attempts = [0]

            def flaky_replay(cmd, env=None, text=False, timeout=None, check=False):
                mode = env.get('FUZZ_MODE') if env else None
                if '-runs=0' in cmd:
                    replay_attempts[0] += 1
                    cdir = Path(cmd[-1])
                    if any(b'BAD_CACHED' in p.read_bytes() for p in cdir.rglob('*') if p.is_file()):
                        return mock.Mock(returncode=1, stdout='', stderr='MISMATCH stale cached input\n')
                    return mock.Mock(returncode=0, stdout='', stderr='')
                Path(cmd[1], f'fresh_{mode}').write_bytes(f'GOOD_{mode}'.encode('utf-8'))
                return mock.Mock(returncode=0, stdout='', stderr='Done 5000 runs in 2 second(s)\n')

            with mock.patch.object(mutate, 'lean_fuzz_build', return_value='/bin/p') as build, \
                    mock.patch.object(mutate, 'run_killpg', side_effect=flaky_replay), \
                    mock.patch('builtins.print') as pr:
                ref = mutate.prepare_lean_fuzz_reference('pref', td, core, td, str(Path(td) / 'w2'), 3, 2, [{'file': 'p.cpp'}])
            self.assertEqual(replay_attempts[0], 3)
            self.assertEqual(ref['corpus_cache_hits'], 0)
            self.assertEqual(build.call_count, 2)
            self.assertTrue(build.call_args_list[1].kwargs['skip_lean'])
            printed = '\n'.join(c.args[0] for c in pr.call_args_list)
            self.assertIn('invalidating cache and re-warming', printed)
            self.assertTrue((Path(td) / 'out' / 'mutate_corpus' / 'pref' / 'm0' / 'files' / 'fresh_m0').is_file())
            self.assertFalse((Path(td) / 'out' / 'mutate_corpus' / 'pref' / 'm0' / 'files' / 'in_m0').exists())

            always_bad = mock.Mock(returncode=1, stdout='', stderr='MISMATCH persistent\n')
            with mock.patch.object(mutate, 'lean_fuzz_build', return_value='/bin/p'), \
                    mock.patch.object(mutate, 'run_killpg', side_effect=lambda cmd, **kw: always_bad if '-runs=0' in cmd else flaky_replay(cmd, **kw)), \
                    mock.patch('builtins.print'):
                with self.assertRaisesRegex(RuntimeError, 'clean pref replay failed'):
                    mutate.prepare_lean_fuzz_reference('pref', td, core, td, str(Path(td) / 'w3'), 3, 2, [{'file': 'p.cpp'}])


if __name__ == '__main__':
    unittest.main()

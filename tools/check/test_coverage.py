import ast
import io
import json
import os
import shutil
import stat
import subprocess
import sys
import tempfile
import tokenize
import unittest
from contextlib import redirect_stdout
from pathlib import Path
from unittest import mock

ROOT = Path(__file__).resolve().parents[2]
TOOLS_DIR = ROOT / 'tools'
if str(TOOLS_DIR) not in sys.path:
    sys.path.insert(0, str(TOOLS_DIR))

import coverage
import mutate


class CoverageUnitTest(unittest.TestCase):
    def test_parse_scope_file_linked_and_proved(self):
        with tempfile.TemporaryDirectory() as td:
            sp = os.path.join(td, 'scope')
            with open(sp, 'w', encoding='utf-8') as f:
                f.write(
                    'proved foo.cpp Foo::ProvedFn\n'
                    'linked foo.cpp Foo::Bar Foo::Baz\n'
                    'linked bar.h\n'
                    'checked extra.cpp Extra::Fn\n'
                )
            scoped = coverage.parse_scope_file(sp)
            self.assertEqual(scoped, {'foo.cpp': {'Foo::ProvedFn', 'Foo::Bar', 'Foo::Baz'}, 'bar.h': None})

    def test_parse_configs_txt_filters_and_env(self):
        with tempfile.TemporaryDirectory() as td:
            ldir = os.path.join(td, 'link')
            os.makedirs(ldir)
            with open(os.path.join(ldir, 'configs.txt'), 'w', encoding='utf-8') as f:
                f.write(
                    'K_line link match\n'
                    'K_adv1 link match TLAC_BFS_MAX_STATES=20000 EXTRA=1\n'
                    'K_cal_bad cal mismatch\n'
                    'TL_lean link match\n'
                    'K_line link match\n'
                )
            rows = coverage.parse_configs_txt(td, include_cal=False)
            self.assertEqual(
                rows,
                [
                    ('K_line', {}),
                    ('K_adv1', {'TLAC_BFS_MAX_STATES': '20000', 'EXTRA': '1'}),
                    ('TL_lean', {}),
                ],
            )

    def test_discover_and_select_fuzz_lean_backend(self):
        self.assertIn('fuzz_lean', coverage.BACKENDS)
        self.assertIs(coverage.BACKENDS['fuzz_lean'], coverage.measure_fuzz_lean_model)

        expected_all_lean = {
            'args': 'args',
            'asmap': 'asmap',
            'bech32': 'bech32',
            'bip352': 'bip352',
            'lean/blockcheck': 'blockcheck',
            'consensus_ser': 'consensus_ser',
            'crypto_prim': 'crypto_prim',
            'lean/eviction': 'eviction',
            'filters': 'filters',
            'http_parse': 'http_parse',
            'lean/clusterlinearize': 'clusterlinearize',
            'lean/cmpctblock': 'cmpctblock',
            'lean/coinselection': 'coinselection',
            'merkleblock': 'merkleblock',
            'lean/miniscript': 'miniscript',
            'minisketch': 'minisketch',
            'muhash': 'muhash',
            'net_ser': 'net_ser',
            'pow_arith': 'pow_arith',
            'psbt': 'psbt',
            'rbf_diagram': 'rbf_diagram',
            'script': 'script',
            'secp256k1': 'secp256k1',
            'strencodings': 'strencodings',
            'txcheck': 'txcheck',
            'txgraph_core': 'txgraph_core',
            'utxo_ser': 'utxo_ser',
            'v2crypto': 'v2crypto',
            'lean/versionbits': 'versionbits',
        }

        discovered_all = {name: (kind, rel) for name, kind, rel in coverage.discover_cov_models(str(ROOT), backend='all')}
        for label, pkg in expected_all_lean.items():
            self.assertIn(label, discovered_all)
            self.assertEqual(discovered_all[label], ('fuzz_lean', f'lean/{pkg}'))
            b, tgt, mdir = coverage.select_cov_backend(str(ROOT), label, 'auto')
            self.assertEqual((b, tgt, Path(mdir)), ('fuzz_lean', pkg, ROOT / 'lean' / pkg))

        discovered_lean = coverage.discover_cov_models(str(ROOT), backend='fuzz_lean')
        self.assertEqual(len(discovered_lean), 29)
        self.assertEqual({n for n, _, _ in discovered_lean}, set(expected_all_lean.values()))
        self.assertTrue(all(k == 'fuzz_lean' for _, k, _ in discovered_lean))

        for dual in ('blockcheck', 'clusterlinearize', 'cmpctblock', 'coinselection', 'eviction', 'miniscript', 'versionbits'):
            b_auto, _, _ = coverage.select_cov_backend(str(ROOT), dual, 'auto')
            self.assertEqual(b_auto, 'fuzz_tlac')
            b_lean, tgt_lean, mdir_lean = coverage.select_cov_backend(str(ROOT), dual, 'fuzz_lean')
            self.assertEqual((b_lean, tgt_lean, Path(mdir_lean)), ('fuzz_lean', dual, ROOT / 'lean' / dual))

        self.assertEqual(
            coverage.select_cov_backend(str(ROOT), 'pow', 'fuzz_lean'),
            ('fuzz_lean', 'pow_arith', str(ROOT / 'lean' / 'pow_arith')),
        )
        self.assertEqual(
            coverage.select_cov_backend(str(ROOT), 'eviction', 'fuzz_tlac'),
            ('fuzz_tlac', 'eviction', str(ROOT / 'components' / 'eviction')),
        )
        self.assertEqual(
            coverage.select_cov_backend(str(ROOT), 'components/eviction', 'auto'),
            ('fuzz_tlac', 'eviction', str(ROOT / 'components' / 'eviction')),
        )
        self.assertEqual(
            coverage.select_cov_backend(str(ROOT), 'models/coinselection', 'auto'),
            ('fuzz_tlac', 'coinselection', str(ROOT / 'models' / 'coinselection')),
        )
        self.assertEqual(
            coverage.select_cov_backend(str(ROOT), 'lean/pow_arith', 'auto'),
            ('fuzz_lean', 'pow_arith', str(ROOT / 'lean' / 'pow_arith')),
        )
        self.assertEqual(
            coverage.select_cov_backend(str(ROOT), 'lean/secp256k1', 'auto'),
            ('fuzz_lean', 'secp256k1', str(ROOT / 'lean' / 'secp256k1')),
        )
        self.assertEqual(
            coverage.select_cov_backend(str(ROOT), 'secp256k1', 'auto'),
            ('fuzz_lean', 'secp256k1', str(ROOT / 'lean' / 'secp256k1')),
        )

        with self.assertRaises(ValueError):
            coverage.select_cov_backend(str(ROOT), 'txrelay', 'fuzz_lean')

        buf = io.StringIO()
        with redirect_stdout(buf):
            rc = coverage.main(['--list', '--backend', 'fuzz_lean'])
        self.assertEqual(rc, 0)
        listed = [ln for ln in buf.getvalue().splitlines() if ln.strip()]
        self.assertEqual(len(listed), 29)
        self.assertTrue(any(ln == 'pow_arith\tfuzz_lean\tlean/pow_arith' for ln in listed))
        self.assertTrue(any(ln == 'secp256k1\tfuzz_lean\tlean/secp256k1' for ln in listed))

    def test_resolve_lean_fuzz_runs(self):
        pow_dir = str(ROOT / 'lean' / 'pow_arith')
        pow_runs = coverage.resolve_lean_fuzz_runs(pow_dir)
        self.assertEqual(
            [(c, e.get('FUZZ_MODE')) for c, e, _ in pow_runs],
            [
                ('compact', 'compact'),
                ('next_work', 'next_work'),
                ('verify_pow', 'check_pow'),
                ('permitted_diff', 'permitted_diff'),
                ('block_proof', 'block_proof'),
            ],
        )
        pow_filtered = coverage.resolve_lean_fuzz_runs(
            pow_dir, cfg_list=['compact', 'check_pow']
        )
        self.assertEqual([c for c, _, _ in pow_filtered], ['compact', 'verify_pow'])

        script_dir = str(ROOT / 'lean' / 'script')
        script_filtered = coverage.resolve_lean_fuzz_runs(
            script_dir, cfg_list=['verify', 'descriptor']
        )
        self.assertEqual(
            script_filtered,
            [
                ('verify', {'FUZZ_MODE': 'verify'}, 3),
                ('descriptor', {'FUZZ_MODE': 'descriptor'}, 9),
            ],
        )

        rbf_dir = str(ROOT / 'lean' / 'rbf_diagram')
        self.assertEqual(
            coverage.resolve_lean_fuzz_runs(rbf_dir, cfg_list=['pays']),
            [('pays', {'FUZZ_MODE': 'pays'}, 2)],
        )
        secp_dir = str(ROOT / 'lean' / 'secp256k1')
        secp_runs = coverage.resolve_lean_fuzz_runs(secp_dir)
        self.assertIn(('ecdh', {'FUZZ_MODE': 'ecdh'}), [(c, e) for c, e, _ in secp_runs])
        self.assertIn('der', [c for c, _, _ in secp_runs])
        self.assertEqual(coverage.resolve_lean_fuzz_runs(secp_dir, cfg_list=['ecdh'])[0][:2], ('ecdh', {'FUZZ_MODE': 'ecdh'}))
        with tempfile.TemporaryDirectory() as td:
            self.assertEqual(coverage.resolve_lean_fuzz_runs(td), [('all', {}, None)])

    def test_measure_fuzz_lean_model_plumbing(self):
        with tempfile.TemporaryDirectory() as td:
            fake_root = os.path.join(td, 'repo')
            fake_src = os.path.join(td, 'core', 'src')
            fake_build = os.path.join(td, 'core', 'build')
            work_dir = os.path.join(td, 'work')
            pkg_dir = os.path.join(fake_root, 'lean', 'demo_lean')
            os.makedirs(os.path.join(pkg_dir, 'link'))
            os.makedirs(os.path.join(pkg_dir, 'lean'))
            os.makedirs(fake_src)
            os.makedirs(fake_build)
            os.makedirs(work_dir)

            cpp_path = os.path.join(fake_src, 'demo.cpp')
            with open(cpp_path, 'w', encoding='utf-8') as f:
                f.write(
                    'int demo_fn(int x) {\n'
                    '    if (x > 0) {\n'
                    '        return 1;\n'
                    '    }\n'
                    '    return 0;\n'
                    '}\n'
                )
            with open(os.path.join(pkg_dir, 'scope'), 'w', encoding='utf-8') as f:
                f.write('proved demo.cpp demo_fn\n')
            with open(os.path.join(pkg_dir, 'link', 'fuzz_lean.cpp'), 'w', encoding='utf-8') as f:
                f.write('extern "C" int LLVMFuzzerTestOneInput(const unsigned char*, unsigned long) { return 0; }\n')
            with open(os.path.join(pkg_dir, 'link', 'configs.txt'), 'w', encoding='utf-8') as f:
                f.write(
                    'DL_m0 link match FUZZ_MODE=mode0\n'
                    'DL_m1 link match FUZZ_MODE=mode1\n'
                    'DL_m2 link match FUZZ_MODE=mode2\n'
                )

            with open(os.path.join(pkg_dir, 'link', 'fuzz_build.sh'), 'w', encoding='utf-8') as f:
                f.write('FUZZ_ENV_PREFIX=DEMO\nFUZZ_CORE_SRCS=(demo.cpp)\n')
            fake_bin = os.path.join(work_dir, 'demo_cov_fuzz')
            fuzz_calls = []
            builds = []

            def fake_build(info, out_dir, tree_dir=None, san_flags=None, skip_lean=False, timeout=None, areas=None):
                builds.append(san_flags)
                return fake_bin

            def fake_run_killpg(cmd, env=None, text=False, timeout=None, check=False):
                fuzz_calls.append((list(cmd), dict(env or {})))
                if (env or {}).get('FUZZ_MODE') == 'mode2':
                    return subprocess.CompletedProcess(cmd, 1, '', f'area mode2 {mutate.LEAN_FUZZ_UNAVAILABLE}\n')
                prof_tpl = (env or {}).get('LLVM_PROFILE_FILE', '')
                prof_out = prof_tpl.replace('%p', '100').replace('%m', '1')
                os.makedirs(os.path.dirname(prof_out), exist_ok=True)
                with open(prof_out, 'wb') as pf:
                    pf.write(b'profraw')
                return subprocess.CompletedProcess(cmd, 0, '', '')

            fake_cov_export = {
                'data': [
                    {
                        'files': [
                            {
                                'filename': cpp_path,
                                'branches': [[2, 9, 2, 14, 3, 2, 0, 0, 4]],
                                'segments': [
                                    [1, 20, 5, True, True, False],
                                    [2, 9, 5, True, True, False],
                                    [3, 9, 3, True, True, False],
                                    [5, 5, 2, True, True, False],
                                    [6, 2, 0, False, False, False],
                                ],
                            }
                        ],
                        'functions': [
                            {
                                'name': '_Z7demo_fni',
                                'filenames': [cpp_path],
                                'regions': [[1, 20, 6, 2, 5, 0, 0, 0]],
                            }
                        ],
                    }
                ]
            }

            with (
                mock.patch.object(mutate, 'lean_fuzz_build', side_effect=fake_build),
                mock.patch.object(mutate, 'run_killpg', side_effect=fake_run_killpg),
                mock.patch.object(coverage, 'merge_and_export_llvm_cov', return_value=fake_cov_export) as mock_merge,
            ):
                res = coverage.measure_fuzz_lean_model(
                    'lean/demo_lean',
                    fake_root,
                    fake_src,
                    fake_build,
                    work_dir,
                    cfg_list=None,
                    jobs=2,
                    timeout=60,
                    llvm_profdata='/fake/llvm-profdata',
                    llvm_cov='/fake/llvm-cov',
                    lean_secs=3,
                )

            self.assertEqual(len(builds), 1)
            for fl in ('-fprofile-instr-generate', '-fcoverage-mapping', '-fsanitize=fuzzer'):
                self.assertIn(fl, builds[0])

            self.assertEqual(len(fuzz_calls), 3)
            seen_modes = {env['FUZZ_MODE'] for _, env in fuzz_calls}
            self.assertEqual(seen_modes, {'mode0', 'mode1', 'mode2'})
            for cmd, env in fuzz_calls:
                self.assertIn('-seed=1', cmd)
                self.assertIn('-len_control=0', cmd)
                self.assertIn('-reduce_inputs=0', cmd)
                self.assertIn('-rss_limit_mb=0', cmd)
                self.assertIn('-max_total_time=3', cmd)
                self.assertTrue(env['LLVM_PROFILE_FILE'].endswith('prof-%p-%m.profraw'))

            mock_merge.assert_called_once()
            merge_args = mock_merge.call_args[0]
            self.assertEqual(len(merge_args[0]), 1)
            self.assertEqual(len(merge_args[1]), 2)

            self.assertEqual(res['model'], 'demo_lean')
            self.assertEqual(res['backend'], 'fuzz_lean')
            self.assertEqual(res['model_dir'], 'lean/demo_lean')
            self.assertEqual(res['configs'], ['DL_m0', 'DL_m1'])
            self.assertEqual(res['skipped_configs'], ['DL_m2'])
            self.assertEqual(res['extra_srcs'], ['demo.cpp'])
            self.assertEqual(res['branches_total'], 2)
            self.assertEqual(res['branches_covered'], 2)
            self.assertEqual(res['branch_pct'], 100.0)
            self.assertEqual(res['uncovered_branches'], [])

    def test_discover_and_select_backend(self):
        discovered = {name: (kind, rel) for name, kind, rel in coverage.discover_cov_models(str(ROOT))}
        for m in ('handshake', 'txrelay', 'serve', 'addrman', 'banman'):
            self.assertIn(m, discovered)
            self.assertEqual(discovered[m][0], 'fuzz_tlac')

        b, tgt, mdir = coverage.select_cov_backend(str(ROOT), 'txrelay', 'auto')
        self.assertEqual((b, tgt, Path(mdir)), ('fuzz_tlac', 'txrelay', ROOT / 'models' / 'txrelay'))
        self.assertEqual(
            coverage.select_cov_backend(str(ROOT), 'pow', 'auto'),
            ('fuzz_tlac', 'pow', str(ROOT / 'models' / 'pow')),
        )
        self.assertEqual(
            coverage.select_cov_backend(str(ROOT), 'models/pow', 'auto'),
            ('fuzz_tlac', 'pow', str(ROOT / 'models' / 'pow')),
        )
        self.assertFalse(hasattr(coverage, 'detect_build_script_env_vars'))

        with self.assertRaises(ValueError):
            coverage.select_cov_backend(str(ROOT), 'nonexistent_model_xyz', 'auto')
        with self.assertRaises(ValueError):
            coverage.select_cov_backend(str(ROOT), 'txrelay', 'bogus_backend')

    def test_analyze_llvm_cov_export_filtering_and_sides(self):
        with tempfile.TemporaryDirectory() as td:
            src_path = os.path.join(td, 'sample.cpp')
            with open(src_path, 'w', encoding='utf-8') as f:
                f.write(
                    'int alpha(int a, int b) {\n'
                    '    if (a > 0 && b > 0) {\n'
                    '        return 1;\n'
                    '    }\n'
                    '    if (a < 0) {\n'
                    '        return -1;\n'
                    '    }\n'
                    '    return 0;\n'
                    '}\n'
                    'int beta(int z) {\n'
                    '    if (z == 42) {\n'
                    '        return 1;\n'
                    '    }\n'
                    '    return 0;\n'
                    '}\n'
                    'int out_of_scope(int q) {\n'
                    '    if (q != 0) {\n'
                    '        return q;\n'
                    '    }\n'
                    '    return 0;\n'
                    '}\n'
                )

            cov_data = {
                'data': [
                    {
                        'files': [
                            {
                                'filename': src_path,
                                'branches': [
                                    [2, 9, 2, 14, 1, 0, 0, 0, 4],
                                    [2, 9, 2, 14, 0, 2, 0, 0, 4],
                                    [2, 18, 2, 23, 3, 0, 0, 0, 4],
                                    [5, 9, 5, 14, 0, 4, 0, 0, 4],
                                    [5, 9, 5, 14, 0, 5, 1, 0, 4],
                                    [11, 9, 11, 16, 0, 0, 0, 0, 4],
                                    [17, 9, 17, 15, 0, 0, 0, 0, 4],
                                ],
                                'segments': [
                                    [1, 25, 3, True, True, False],
                                    [2, 9, 3, True, True, False],
                                    [3, 9, 3, True, True, False],
                                    [5, 5, 2, True, True, False],
                                    [5, 16, 0, True, True, False],
                                    [6, 9, 0, True, True, False],
                                    [7, 6, 2, True, False, True],
                                    [8, 5, 2, True, True, False],
                                    [9, 2, 0, False, False, False],
                                    [10, 17, 0, True, True, False],
                                    [11, 9, 0, True, True, False],
                                    [14, 5, 0, True, True, False],
                                    [15, 2, 0, False, False, False],
                                    [16, 25, 0, True, True, False],
                                    [21, 2, 0, False, False, False],
                                ],
                            }
                        ],
                        'functions': [
                            {
                                'name': '_Z5alphaii',
                                'filenames': [src_path],
                                'regions': [
                                    [1, 25, 9, 2, 3, 0, 0, 0],
                                    [3, 9, 4, 6, 3, 0, 0, 0],
                                    [6, 9, 7, 6, 0, 0, 0, 0],
                                    [6, 1, 6, 2, 0, 0, 0, 3],
                                ],
                            },
                            {
                                'name': '_Z4betai',
                                'filenames': [src_path],
                                'regions': [
                                    [10, 17, 15, 2, 0, 0, 0, 0],
                                    [12, 9, 13, 6, 0, 0, 0, 0],
                                ],
                            },
                            {
                                'name': '_Z12out_of_scopei',
                                'filenames': [src_path],
                                'regions': [
                                    [16, 25, 21, 2, 0, 0, 0, 0],
                                ],
                            },
                        ],
                    }
                ]
            }

            scope_files = {'sample.cpp': {'alpha', 'beta', 'missing_fn'}}
            res = coverage.analyze_llvm_cov_export(cov_data, scope_files, td)

            self.assertEqual(res['branches_total'], 8)
            self.assertEqual(res['branches_covered'], 4)
            self.assertEqual(res['branch_pct'], 50.0)
            self.assertEqual(res['regions_total'], 5)
            self.assertEqual(res['regions_covered'], 2)
            self.assertEqual(res['lines_total'], 15)
            self.assertEqual(res['lines_covered'], 7)

            by_fn = {fn['fn']: fn for fn in res['functions']}
            self.assertEqual(set(by_fn.keys()), {'alpha', 'beta', 'missing_fn'})
            self.assertEqual((by_fn['alpha']['branches_covered'], by_fn['alpha']['branches_total']), (4, 6))
            self.assertEqual((by_fn['beta']['branches_covered'], by_fn['beta']['branches_total']), (0, 2))
            self.assertEqual(by_fn['beta']['branch_pct'], 0.0)
            self.assertEqual((by_fn['missing_fn']['branches_covered'], by_fn['missing_fn']['branches_total']), (0, 0))

            self.assertEqual(
                res['uncovered_branches'],
                [
                    {
                        'file': 'sample.cpp',
                        'fn': 'alpha',
                        'line': 2,
                        'col': 18,
                        'side': 'false',
                        'code': 'b > 0',
                    },
                    {
                        'file': 'sample.cpp',
                        'fn': 'alpha',
                        'line': 5,
                        'col': 9,
                        'side': 'true',
                        'code': 'a < 0',
                    },
                    {
                        'file': 'sample.cpp',
                        'fn': 'beta',
                        'line': 11,
                        'col': 9,
                        'side': 'both',
                        'code': 'z == 42',
                    },
                ],
            )

    def test_whole_file_scope_and_multiline_branch(self):
        with tempfile.TemporaryDirectory() as td:
            src_path = os.path.join(td, 'ml.cpp')
            with open(src_path, 'w', encoding='utf-8') as f:
                f.write(
                    'bool check_ml(int a, int b) {\n'
                    '    if (a > 0 &&\n'
                    '        b > 0) {\n'
                    '        return true;\n'
                    '    }\n'
                    '    return false;\n'
                    '}\n'
                )
            cov_data = {
                'data': [
                    {
                        'files': [
                            {
                                'filename': src_path,
                                'branches': [
                                    [2, 9, 3, 14, 1, 0, 0, 0, 4],
                                ],
                                'segments': [
                                    [1, 29, 1, True, True, False],
                                    [7, 2, 0, False, False, False],
                                ],
                            }
                        ],
                        'functions': [],
                    }
                ]
            }
            res = coverage.analyze_llvm_cov_export(cov_data, {'ml.cpp': None}, td)
            self.assertEqual(res['branches_total'], 2)
            self.assertEqual(res['branches_covered'], 1)
            self.assertEqual(res['branch_pct'], 50.0)
            self.assertEqual(res['functions'][0]['fn'], '*')
            self.assertEqual(res['uncovered_branches'][0]['code'], 'if (a > 0 &&')
            self.assertEqual(res['uncovered_branches'][0]['side'], 'false')

    def test_cli_list_and_deterministic_summary(self):
        buf = io.StringIO()
        with redirect_stdout(buf):
            rc = coverage.main(['--list'])
        self.assertEqual(rc, 0)
        lines = [ln for ln in buf.getvalue().splitlines() if ln.strip()]
        self.assertGreater(len(lines), 10)
        self.assertTrue(any(ln.startswith('handshake\tfuzz_tlac\t') for ln in lines))

        ap = coverage.build_arg_parser()
        ns = ap.parse_args(['handshake', 'serve', '--jobs', '4', '--lean-secs', '7', '--backend', 'fuzz_lean', '--json', 'out.json'])
        self.assertEqual(ns.models, ['handshake', 'serve'])
        self.assertEqual(ns.jobs, 4)
        self.assertEqual(ns.lean_secs, 7)
        self.assertEqual(ns.backend, 'fuzz_lean')
        self.assertEqual(ns.json_out, 'out.json')

        m1 = {
            'model': 'm1',
            'backend': 'fuzz_tlac',
            'branches_total': 10,
            'branches_covered': 6,
            'branch_pct': 60.0,
            'regions_total': 8,
            'regions_covered': 4,
            'region_pct': 50.0,
            'lines_total': 20,
            'lines_covered': 15,
            'line_pct': 75.0,
            'elapsed_secs': 1.2,
            'functions': [
                {
                    'file': 'a.cpp',
                    'fn': 'f1',
                    'start_line': 1,
                    'end_line': 10,
                    'branches_total': 10,
                    'branches_covered': 6,
                    'branch_pct': 60.0,
                    'regions_total': 8,
                    'regions_covered': 4,
                    'lines_total': 20,
                    'lines_covered': 15,
                }
            ],
            'uncovered_branches': [
                {'file': 'a.cpp', 'fn': 'f1', 'line': 4, 'col': 9, 'side': 'false', 'code': 'x > 0'}
            ],
        }
        rep_a = coverage.summarize_models([m1])
        rep_b = coverage.summarize_models([m1])
        self.assertEqual(json.dumps(rep_a, sort_keys=True), json.dumps(rep_b, sort_keys=True))
        self.assertEqual(rep_a['totals']['branch_pct'], 60.0)
        txt = coverage.format_human_report(rep_a, show_uncovered=5)
        self.assertIn('m1', txt)
        self.assertIn('6/10 ( 60.0%)', txt)
        self.assertIn('a.cpp:4:9 [false] (f1) x > 0', txt)

    def test_integration_real_clang_llvm_cov_branches(self):
        cxx = os.environ.get('CXX') or shutil.which('clang++')
        llvm_profdata = shutil.which('llvm-profdata')
        llvm_cov = shutil.which('llvm-cov')
        if not cxx or not llvm_profdata or not llvm_cov:
            self.skipTest('clang++, llvm-profdata, or llvm-cov not available')

        with tempfile.TemporaryDirectory() as td:
            src_cpp = os.path.join(td, 'target.cpp')
            with open(src_cpp, 'w', encoding='utf-8') as f:
                f.write(
                    'int eval_scoped(int x, int y) {\n'
                    '    if (x > 0) {\n'
                    '        if (y > 0) {\n'
                    '            return 1;\n'
                    '        }\n'
                    '        return 2;\n'
                    '    }\n'
                    '    if (x < -10) {\n'
                    '        return -1;\n'
                    '    }\n'
                    '    return 0;\n'
                    '}\n'
                    'int never_called(int k) {\n'
                    '    if (k == 7) {\n'
                    '        return 7;\n'
                    '    }\n'
                    '    return 0;\n'
                    '}\n'
                    'int ignored_fn(int m) {\n'
                    '    if (m == 1) {\n'
                    '        return 1;\n'
                    '    }\n'
                    '    return 0;\n'
                    '}\n'
                    'int main() {\n'
                    '    int r = eval_scoped(5, 3) + eval_scoped(-1, 0);\n'
                    '    return r == 1 ? 0 : 1;\n'
                    '}\n'
                )

            bin_path = os.path.join(td, 'target_bin')
            compile_cmd = [
                cxx,
                '-std=c++20',
                '-O2',
                '-g',
                '-fprofile-instr-generate',
                '-fcoverage-mapping',
                src_cpp,
                '-o',
                bin_path,
            ]
            cr = subprocess.run(compile_cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
            self.assertEqual(cr.returncode, 0, cr.stderr)

            prof_dir = os.path.join(td, 'prof')
            os.makedirs(prof_dir)
            run_env = os.environ.copy()
            run_env['LLVM_PROFILE_FILE'] = os.path.join(prof_dir, 'prof-%p-%m.profraw')
            rr = subprocess.run([bin_path], env=run_env, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
            self.assertEqual(rr.returncode, 0, rr.stderr)

            profraws = [os.path.join(prof_dir, fn) for fn in sorted(os.listdir(prof_dir)) if fn.endswith('.profraw')]
            self.assertTrue(profraws)

            profdata_path = os.path.join(td, 'merged.profdata')
            cov_data = coverage.merge_and_export_llvm_cov(
                [bin_path],
                profraws,
                [src_cpp],
                profdata_path,
                llvm_profdata=llvm_profdata,
                llvm_cov=llvm_cov,
            )

            scope_files = {'target.cpp': {'eval_scoped', 'never_called'}}
            res = coverage.analyze_llvm_cov_export(cov_data, scope_files, td)

            self.assertEqual(res['branches_total'], 8)
            self.assertEqual(res['branches_covered'], 4)
            self.assertEqual(res['branch_pct'], 50.0)
            self.assertGreater(res['regions_total'], 0)
            self.assertGreater(res['lines_total'], 0)

            by_fn = {fn['fn']: fn for fn in res['functions']}
            self.assertEqual(set(by_fn.keys()), {'eval_scoped', 'never_called'})
            self.assertEqual((by_fn['eval_scoped']['branches_covered'], by_fn['eval_scoped']['branches_total']), (4, 6))
            self.assertEqual((by_fn['never_called']['branches_covered'], by_fn['never_called']['branches_total']), (0, 2))

            self.assertEqual(
                res['uncovered_branches'],
                [
                    {
                        'file': 'target.cpp',
                        'fn': 'eval_scoped',
                        'line': 3,
                        'col': 13,
                        'side': 'false',
                        'code': 'y > 0',
                    },
                    {
                        'file': 'target.cpp',
                        'fn': 'eval_scoped',
                        'line': 8,
                        'col': 9,
                        'side': 'true',
                        'code': 'x < -10',
                    },
                    {
                        'file': 'target.cpp',
                        'fn': 'never_called',
                        'line': 14,
                        'col': 9,
                        'side': 'both',
                        'code': 'k == 7',
                    },
                ],
            )

    def test_resolve_extra_srcs_header_companions_and_static_lib_gating(self):
        with tempfile.TemporaryDirectory() as td:
            td_path = Path(td)
            core_src = td_path / 'core_src'
            (core_src / 'util').mkdir(parents=True)
            (core_src / 'wallet').mkdir(parents=True)
            (core_src / 'scheduler.h').write_text('struct CScheduler {};\n', encoding='utf-8')
            (core_src / 'scheduler.cpp').write_text('#include <scheduler.h>\n', encoding='utf-8')
            (core_src / 'validationinterface.cpp').write_text('#include <util/task_runner.h>\n', encoding='utf-8')
            (core_src / 'util' / 'task_runner.h').write_text('struct TaskRunner {};\n', encoding='utf-8')
            (core_src / 'net.h').write_text('struct CConnman {};\n', encoding='utf-8')
            (core_src / 'net.cpp').write_text('#include <net.h>\n#include <scheduler.h>\n#include <util/task_runner.h>\n', encoding='utf-8')
            (core_src / 'txmempool.h').write_text('struct CTxMemPool {};\n', encoding='utf-8')
            (core_src / 'txmempool.cpp').write_text('#include <txmempool.h>\n', encoding='utf-8')
            (core_src / 'wallet' / 'wallet.cpp').write_text('#include <txmempool.h>\n', encoding='utf-8')
            (core_src / 'cluster_linearize.h').write_text('struct DepGraph {};\n', encoding='utf-8')
            (core_src / 'txgraph.cpp').write_text('#include <cluster_linearize.h>\n', encoding='utf-8')

            sched_dir = td_path / 'models' / 'scheduler'
            (sched_dir / 'link').mkdir(parents=True)
            (sched_dir / 'link' / 'scratch_helper.cpp').write_text('#include <net.h>\n', encoding='utf-8')
            (sched_dir / 'link' / 'fuzz_tlac_build.sh').write_text(
                '#!/usr/bin/env bash\n"$B/lib/libbitcoin_node.a" "$B/lib/libbitcoin_util.a"\n',
                encoding='utf-8',
            )
            self.assertEqual(
                coverage.resolve_extra_srcs(
                    {'scheduler.cpp': None, 'scheduler.h': None},
                    str(core_src),
                    str(sched_dir),
                    hdr_deps={'scheduler.h': ['scheduler.cpp', 'validationinterface.cpp']},
                ),
                ['scheduler.cpp'],
            )

            vi_dir = td_path / 'components' / 'validationinterface'
            (vi_dir / 'link').mkdir(parents=True)
            (vi_dir / 'link' / 'scratch_helper.cpp').write_text('#include <net.h>\n', encoding='utf-8')
            (vi_dir / 'link' / 'fuzz_tlac_build.sh').write_text(
                '#!/usr/bin/env bash\n"$B/lib/libbitcoin_node.a" "$B/lib/libbitcoin_util.a"\n',
                encoding='utf-8',
            )
            self.assertEqual(
                coverage.resolve_extra_srcs(
                    {'validationinterface.cpp': None, 'util/task_runner.h': None},
                    str(core_src),
                    str(vi_dir),
                ),
                ['validationinterface.cpp'],
            )

            lc_dir = td_path / 'models' / 'lockcontention'
            (lc_dir / 'link').mkdir(parents=True)
            (lc_dir / 'scope').write_text(
                'linked net.h CConnman::ForEachNode\n'
                'linked txmempool.h CTxMemPool::size\n'
                'linked wallet/wallet.cpp CWallet::Fn\n',
                encoding='utf-8',
            )
            (lc_dir / 'link' / 'fuzz_tlac_build.sh').write_text(
                '#!/usr/bin/env bash\n"$B/lib/libbitcoin_node.a" "$B/lib/libbitcoin_util.a"\n',
                encoding='utf-8',
            )
            self.assertEqual(
                coverage.resolve_extra_srcs(
                    {'net.h': None, 'txmempool.h': None, 'wallet/wallet.cpp': None},
                    str(core_src),
                    str(lc_dir),
                ),
                ['net.cpp', 'txmempool.cpp'],
            )

            cl_dir = td_path / 'components' / 'clusterlinearize'
            (cl_dir / 'link').mkdir(parents=True)
            (cl_dir / 'link' / 'fuzz_tlac_build.sh').write_text(
                '#!/usr/bin/env bash\n"$B/lib/libbitcoin_util.a" "$B/lib/libbitcoin_crypto.a"\n',
                encoding='utf-8',
            )
            self.assertEqual(
                coverage.resolve_extra_srcs(
                    {'cluster_linearize.h': None},
                    str(core_src),
                    str(cl_dir),
                    hdr_deps={'cluster_linearize.h': ['txgraph.cpp']},
                ),
                [],
            )

    def test_detect_linked_static_libs_helpers_and_parity(self):
        expected_base = {
            'libbitcoin_node.a',
            'libbitcoin_common.a',
            'libbitcoin_consensus.a',
            'libminisketch.a',
            'libleveldb.a',
            'libcrc32c.a',
            'libbitcoin_util.a',
            'libbitcoin_crypto.a',
            'libbitcoin_clientversion.a',
            'libsecp256k1.a',
            'libunivalue.a',
        }
        expected_node = expected_base | {'libtest_util.a'}
        expected_wallet = expected_node | {'libbitcoin_wallet.a'}

        with tempfile.TemporaryDirectory() as td:
            td_path = Path(td)
            p_node = td_path / 'node.sh'
            p_node.write_text('#!/usr/bin/env bash\ntlac_use_node_libs\n', encoding='utf-8')
            self.assertEqual(coverage.detect_linked_static_libs(str(p_node)), expected_node)

            p_notest = td_path / 'notest.sh'
            p_notest.write_text('#!/usr/bin/env bash\ntlac_use_node_libs --no-test-util\n', encoding='utf-8')
            self.assertEqual(coverage.detect_linked_static_libs(str(p_notest)), expected_base)

            p_wallet = td_path / 'wallet.sh'
            p_wallet.write_text(
                '#!/usr/bin/env bash\ntlac_ensure_wallet_lib\ntlac_use_node_libs "$WALLET_LIB"\n',
                encoding='utf-8',
            )
            self.assertEqual(coverage.detect_linked_static_libs(str(p_wallet)), expected_wallet)

            p_extra = td_path / 'extra.sh'
            p_extra.write_text(
                '#!/usr/bin/env bash\ntlac_use_node_libs --no-test-util lib/libbitcoin_zmq.a\n',
                encoding='utf-8',
            )
            self.assertEqual(coverage.detect_linked_static_libs(str(p_extra)), expected_base | {'libbitcoin_zmq.a'})

            p_commented = td_path / 'commented.sh'
            p_commented.write_text(
                '#!/usr/bin/env bash\n# tlac_use_node_libs\n# tlac_ensure_wallet_lib\n',
                encoding='utf-8',
            )
            self.assertEqual(coverage.detect_linked_static_libs(str(p_commented)), set())

            core_src = td_path / 'core_src'
            (core_src / 'wallet').mkdir(parents=True)
            (core_src / 'net.cpp').write_text('int net_fn() { return 0; }\n', encoding='utf-8')
            (core_src / 'wallet' / 'wallet.cpp').write_text('int w_fn() { return 0; }\n', encoding='utf-8')
            self.assertEqual(
                coverage.resolve_extra_srcs(
                    {'net.cpp': None, 'wallet/wallet.cpp': None},
                    str(core_src),
                    None,
                    build_sh=str(p_node),
                ),
                ['net.cpp'],
            )
            self.assertEqual(
                coverage.resolve_extra_srcs(
                    {'net.cpp': None, 'wallet/wallet.cpp': None},
                    str(core_src),
                    None,
                    build_sh=str(p_wallet),
                ),
                ['net.cpp', 'wallet/wallet.cpp'],
            )

        for rel in (
            'components/addrman/link/fuzz_tlac_build.sh',
            'components/eviction/link/fuzz_tlac_build.sh',
            'components/headerssync/link/fuzz_tlac_build.sh',
            'models/rpcmempool/link/fuzz_tlac_build.sh',
        ):
            self.assertEqual(coverage.detect_linked_static_libs(str(ROOT / rel)), expected_node)

        for rel in (
            'components/coinscache/link/fuzz_tlac_build.sh',
            'models/scheduler/link/fuzz_tlac_build.sh',
            'models/v2transport/link/fuzz_tlac_build.sh',
        ):
            self.assertEqual(coverage.detect_linked_static_libs(str(ROOT / rel)), expected_base)

        for rel in (
            'components/walletreorg/link/fuzz_tlac_build.sh',
            'models/walletchain/link/fuzz_tlac_build.sh',
            'models/feebump/link/fuzz_tlac_build.sh',
        ):
            self.assertEqual(coverage.detect_linked_static_libs(str(ROOT / rel)), expected_wallet)

        self.assertEqual(
            coverage.detect_linked_static_libs(str(ROOT / 'components/clusterlinearize/link/fuzz_tlac_build.sh')),
            {'libbitcoin_util.a', 'libbitcoin_crypto.a'},
        )

    def test_create_cxx_wrapper_caches_core_objs_and_forwards_link(self):
        with tempfile.TemporaryDirectory() as td:
            td_path = Path(td)
            log_file = td_path / 'calls.jsonl'
            fake_cxx = td_path / 'fake_cxx'
            fake_cxx.write_text(
                '#!/usr/bin/env python3\n'
                'import json, os, sys\n'
                f'log_p = {str(log_file)!r}\n'
                'args = sys.argv[1:]\n'
                'with open(log_p, "a", encoding="utf-8") as lf:\n'
                '    lf.write(json.dumps({"args": args, "nohash": os.environ.get("CCACHE_NOHASHDIR", "")}) + "\\n")\n'
                'if "-o" in args:\n'
                '    out_p = args[args.index("-o") + 1]\n'
                '    os.makedirs(os.path.dirname(os.path.realpath(out_p)), exist_ok=True)\n'
                '    with open(out_p, "wb") as of:\n'
                '        of.write(b"OBJ")\n'
                'raise SystemExit(0)\n',
                encoding='utf-8',
            )
            os.chmod(fake_cxx, os.stat(fake_cxx).st_mode | stat.S_IXUSR)

            core_src = td_path / 'core_src'
            core_src.mkdir()
            src_cpp = core_src / 'foo.cpp'
            src_cpp.write_text('int foo() { return 1; }\n', encoding='utf-8')
            harness_cpp = td_path / 'harness.cpp'
            harness_cpp.write_text('int main() { return 0; }\n', encoding='utf-8')

            with mock.patch.dict(os.environ, {'NO_CCACHE': '1'}):
                cache_dir = td_path / 'obj_cache'
                wrap_cached = coverage.create_cxx_wrapper(
                    str(td_path / 'w_cov'),
                    str(fake_cxx),
                    core_src=str(core_src),
                    obj_cache_dir=str(cache_dir),
                    filter_work_dir=str(td_path / 'work'),
                )
                out_c1 = td_path / 'c1.o'
                out_c2 = td_path / 'c2.o'
                out_h = td_path / 'h.o'
                subprocess.run([wrap_cached, '-c', str(src_cpp), '-o', str(out_c1)], check=True)
                subprocess.run([wrap_cached, '-c', str(src_cpp), '-o', str(out_c2)], check=True)
                subprocess.run([wrap_cached, '-c', str(harness_cpp), '-o', str(out_h)], check=True)
                subprocess.run([wrap_cached, '-v'], check=True)
                subprocess.run([wrap_cached, str(out_c1), str(out_h), '-o', str(td_path / 'bin1')], check=True)
                self.assertEqual(out_c2.read_bytes(), b'OBJ')
                calls = [json.loads(ln) for ln in log_file.read_text(encoding='utf-8').splitlines()]
                self.assertEqual(len(calls), 4)
                self.assertEqual(calls[0]['nohash'], '1')
                self.assertEqual(calls[1]['nohash'], '1')
                self.assertEqual(calls[2]['args'], ['-v'])
                self.assertEqual(calls[3]['args'], [str(out_c1), str(out_h), '-o', str(td_path / 'bin1')])

    def test_create_cxx_wrapper_invalidates_on_header_change(self):
        with tempfile.TemporaryDirectory() as td:
            td_path = Path(td)
            core_src = td_path / 'core_git'
            core_src.mkdir()
            hdr = core_src / 'val.h'
            cpp = core_src / 'val.cpp'
            hdr.write_text('inline int get_val() { return 11; }\n', encoding='utf-8')
            cpp.write_text('#include "val.h"\nint call_val() { return get_val(); }\n', encoding='utf-8')
            subprocess.run(['git', '-C', str(core_src), 'init', '-q'], check=True)
            subprocess.run(['git', '-C', str(core_src), 'config', 'user.email', 't@t.invalid'], check=True)
            subprocess.run(['git', '-C', str(core_src), 'config', 'user.name', 't'], check=True)
            subprocess.run(['git', '-C', str(core_src), 'add', 'val.h', 'val.cpp'], check=True)
            subprocess.run(['git', '-C', str(core_src), 'commit', '-q', '-m', 'init'], check=True)

            log_file = td_path / 'git_calls.jsonl'
            fake_cxx = td_path / 'fake_cxx'
            fake_cxx.write_text(
                '#!/usr/bin/env python3\n'
                'import json, os, sys\n'
                f'log_p = {str(log_file)!r}\n'
                'args = sys.argv[1:]\n'
                'with open(log_p, "a", encoding="utf-8") as lf:\n'
                '    lf.write(json.dumps(args) + "\\n")\n'
                'if "-o" in args:\n'
                '    out_p = args[args.index("-o") + 1]\n'
                '    os.makedirs(os.path.dirname(os.path.realpath(out_p)), exist_ok=True)\n'
                '    with open(out_p, "wb") as of:\n'
                '        of.write(b"OBJ")\n'
                'raise SystemExit(0)\n',
                encoding='utf-8',
            )
            os.chmod(fake_cxx, os.stat(fake_cxx).st_mode | stat.S_IXUSR)

            cache_dir = td_path / 'obj_cache_git'
            with mock.patch.dict(os.environ, {'NO_CCACHE': '1'}):
                w1 = coverage.create_cxx_wrapper(
                    str(td_path / 'w1'),
                    str(fake_cxx),
                    core_src=str(core_src),
                    obj_cache_dir=str(cache_dir),
                )
                subprocess.run([w1, '-c', str(cpp), '-o', str(td_path / 'g1.o')], check=True)
                subprocess.run([w1, '-c', str(cpp), '-o', str(td_path / 'g2.o')], check=True)
                self.assertEqual(len(log_file.read_text(encoding='utf-8').splitlines()), 1)

                hdr.write_text('inline int get_val() { return 22; }\n', encoding='utf-8')
                w2 = coverage.create_cxx_wrapper(
                    str(td_path / 'w2'),
                    str(fake_cxx),
                    core_src=str(core_src),
                    obj_cache_dir=str(cache_dir),
                )
                subprocess.run([w2, '-c', str(cpp), '-o', str(td_path / 'g3.o')], check=True)
                self.assertEqual(len(log_file.read_text(encoding='utf-8').splitlines()), 2)

        real_cxx = os.environ.get('CXX') or shutil.which('clang++')
        if not real_cxx:
            return
        with tempfile.TemporaryDirectory() as td:
            td_path = Path(td)
            core_src = td_path / 'core_plain'
            core_src.mkdir()
            hdr = core_src / 'hdr.h'
            cpp = core_src / 'unit.cpp'
            main_cpp = td_path / 'main.cpp'
            hdr.write_text('inline int hdr_val() { return 7; }\n', encoding='utf-8')
            cpp.write_text('#include "hdr.h"\nint unit_val() { return hdr_val(); }\n', encoding='utf-8')
            main_cpp.write_text('int unit_val();\nint main() { return unit_val(); }\n', encoding='utf-8')

            log_file = td_path / 'real_calls.jsonl'
            shim_cxx = td_path / 'shim_cxx'
            shim_cxx.write_text(
                '#!/usr/bin/env python3\n'
                'import json, subprocess, sys\n'
                f'log_p = {str(log_file)!r}\n'
                f'real_c = {real_cxx!r}\n'
                'with open(log_p, "a", encoding="utf-8") as lf:\n'
                '    lf.write(json.dumps(sys.argv[1:]) + "\\n")\n'
                'raise SystemExit(subprocess.run([real_c] + sys.argv[1:]).returncode)\n',
                encoding='utf-8',
            )
            os.chmod(shim_cxx, os.stat(shim_cxx).st_mode | stat.S_IXUSR)

            cache_dir = td_path / 'obj_cache_real'
            with mock.patch.dict(os.environ, {'NO_CCACHE': '1'}):
                wrap = coverage.create_cxx_wrapper(
                    str(td_path / 'wr'),
                    str(shim_cxx),
                    core_src=str(core_src),
                    obj_cache_dir=str(cache_dir),
                )
                o1 = td_path / 'u1.o'
                o2 = td_path / 'u2.o'
                o3 = td_path / 'u3.o'
                subprocess.run([wrap, '-std=c++20', f'-I{core_src}', '-c', str(cpp), '-o', str(o1)], check=True)
                subprocess.run([wrap, '-std=c++20', f'-I{core_src}', '-c', str(cpp), '-o', str(o2)], check=True)
                self.assertEqual(len(log_file.read_text(encoding='utf-8').splitlines()), 1)

                b1 = td_path / 'b1'
                subprocess.run([real_cxx, '-std=c++20', str(main_cpp), str(o2), '-o', str(b1)], check=True)
                self.assertEqual(subprocess.run([str(b1)]).returncode, 7)

                hdr.write_text('inline int hdr_val() { return 19; }\n', encoding='utf-8')
                st_h = os.stat(hdr)
                os.utime(hdr, ns=(st_h.st_atime_ns, st_h.st_mtime_ns + 2_000_000_000))
                subprocess.run([wrap, '-std=c++20', f'-I{core_src}', '-c', str(cpp), '-o', str(o3)], check=True)
                self.assertEqual(len(log_file.read_text(encoding='utf-8').splitlines()), 2)

                b2 = td_path / 'b2'
                subprocess.run([real_cxx, '-std=c++20', str(main_cpp), str(o3), '-o', str(b2)], check=True)
                self.assertEqual(subprocess.run([str(b2)]).returncode, 19)

    def test_merge_coverage_report_preserves_other_models(self):
        with tempfile.TemporaryDirectory() as td:
            out_path = os.path.join(td, 'coverage.json')
            m_a = {
                'model': 'addrman',
                'model_dir': 'components/addrman',
                'backend': 'fuzz_tlac',
                'branches_total': 10,
                'branches_covered': 8,
                'branch_pct': 80.0,
                'regions_total': 10,
                'regions_covered': 8,
                'lines_total': 10,
                'lines_covered': 8,
                'functions': [],
                'uncovered_branches': [],
            }
            m_b = dict(m_a, model='banman', model_dir='components/banman', branches_covered=9, branch_pct=90.0)
            m_a2 = dict(m_a, branches_covered=10, branch_pct=100.0)
            with open(out_path, 'w', encoding='utf-8') as f:
                json.dump(coverage.summarize_models([m_a, m_b]), f)
            merged = coverage.merge_coverage_report(out_path, coverage.summarize_models([m_a2]))
            self.assertEqual([m['model'] for m in merged['models']], ['addrman', 'banman'])
            self.assertEqual(merged['models'][0]['branches_covered'], 10)
            self.assertEqual(merged['models'][1]['branches_covered'], 9)
            self.assertEqual(merged['totals']['models'], 2)
            self.assertEqual(merged['totals']['branches_covered'], 19)

    def test_zero_comments_and_zero_docstrings(self):
        for path in (TOOLS_DIR / 'coverage.py', Path(__file__).resolve()):
            src = path.read_text(encoding='utf-8')
            for tok in tokenize.generate_tokens(io.StringIO(src).readline):
                if tok.type == tokenize.COMMENT:
                    is_shebang = tok.start == (1, 0) and tok.string == '#!/usr/bin/env python3'
                    self.assertTrue(is_shebang, f'comment in {path}:{tok.start[0]}: {tok.string}')
            tree = ast.parse(src, filename=str(path))
            for node in ast.walk(tree):
                if isinstance(node, (ast.Module, ast.ClassDef, ast.FunctionDef, ast.AsyncFunctionDef)):
                    self.assertIsNone(ast.get_docstring(node, clean=False), f'docstring in {path}')


if __name__ == '__main__':
    unittest.main()

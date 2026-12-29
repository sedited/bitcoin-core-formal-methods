import ast
import io
import json
import os
from pathlib import Path
import stat
import subprocess
import sys
import tempfile
import tokenize
import unittest
from unittest import mock

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
TOOLS_DIR = ROOT / 'tools'

if str(TOOLS_DIR) not in sys.path:
    sys.path.insert(0, str(TOOLS_DIR))

import dep_graph
import mutate
import repo
import spec_lint


def write_text(path, content):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(content, encoding='utf-8')


def run_dep_graph(root, *args, env=None):
    return subprocess.run(
        [sys.executable, '-I', str(TOOLS_DIR / 'dep_graph.py'), '--root', str(root), *args],
        capture_output=True,
        text=True,
        env=env,
        check=False,
    )


def run_spec_lint(root, *args):
    env = dict(os.environ)
    env.pop('BITCOIN_SRC', None)
    return subprocess.run(
        [sys.executable, '-I', str(TOOLS_DIR / 'spec_lint.py'), '--root', str(root), *args],
        capture_output=True,
        text=True,
        env=env,
        check=False,
    )


class AuditToolsH6DepGraphTest(unittest.TestCase):
    def test_h6_banman_discourage_includes_models_addrmanconn(self):
        p_txt = run_dep_graph(ROOT, '--affected', 'banman.cpp:BanMan::Discourage')
        self.assertEqual(p_txt.returncode, 0, p_txt.stderr)
        self.assertIn('components/banman', p_txt.stdout)
        self.assertIn('models/addrmanconn', p_txt.stdout)

        p_json = run_dep_graph(ROOT, '--format', 'json', '--affected', 'banman.cpp:BanMan::Discourage')
        self.assertEqual(p_json.returncode, 0, p_json.stderr)
        data = json.loads(p_json.stdout)
        self.assertIn('components/banman', data['direct'])
        self.assertIn('models/addrmanconn', data['affected'])

    def test_h6_lib_tla_indexing_synthetic_and_live(self):
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            write_text(
                root / 'lib' / 'SharedLib.tla',
                '---- MODULE SharedLib ----\n'
                'EXTENDS Naturals\n'
                'Helper(x) == x + 1\n'
                '====\n',
            )
            write_text(
                root / 'lib' / 'DerivedLib.tla',
                '---- MODULE DerivedLib ----\n'
                'EXTENDS SharedLib\n'
                'Helper2(x) == Helper(x) + 1\n'
                '====\n',
            )
            write_text(root / 'components' / 'compA' / 'scope', 'linked a.cpp A::Run\n')
            write_text(
                root / 'components' / 'compA' / 'specs' / 'CompA_If.tla',
                '---- MODULE CompA_If ----\n'
                'EXTENDS SharedLib\n'
                '====\n',
            )
            write_text(root / 'models' / 'modB' / 'scope', 'linked b.cpp B::Run\n')
            write_text(
                root / 'models' / 'modB' / 'specs' / 'ModB.tla',
                '---- MODULE ModB ----\n'
                'D == INSTANCE DerivedLib\n'
                '====\n',
            )
            write_text(root / 'models' / 'modC' / 'scope', 'linked c.cpp C::Run\n')
            write_text(
                root / 'models' / 'modC' / 'specs' / 'ModC.tla',
                '---- MODULE ModC ----\n'
                'A == INSTANCE CompA_If\n'
                '====\n',
            )

            graph = dep_graph.build_graph(root)
            self.assertIn('lib/SharedLib', graph['targets'])
            self.assertIn('lib/DerivedLib', graph['targets'])
            res = dep_graph.query_affected(graph, ['lib/SharedLib.tla'])
            self.assertEqual(res['direct'], ['lib/SharedLib'])
            self.assertEqual(
                res['transitive'],
                ['components/compA', 'lib/DerivedLib', 'models/modB', 'models/modC'],
            )
            self.assertIn('models/modB', res['affected'])
            self.assertIn('models/modC', res['affected'])

        live_graph = dep_graph.build_graph(ROOT)
        live_res = dep_graph.query_affected(live_graph, ['lib/Util.tla'])
        self.assertEqual(live_res['direct'], ['lib/Util'])
        self.assertIn('models/crosslayer', live_res['affected'])
        self.assertIn('components/mempool', live_res['affected'])

    def test_h6_multi_function_diff_hunk_detection(self):
        multi_top = (
            'diff --git a/src/sample.cpp b/src/sample.cpp\n'
            '@@ -10,6 +10,6 @@ void Alpha::First()\n'
            '-    x = 1;\n'
            '-}\n'
            '-void Alpha::Second() {\n'
            '-    y = 2;\n'
            '+    x = 10;\n'
            '+}\n'
            '+void Alpha::Second() {\n'
            '+    y = 20;\n'
        )
        self.assertEqual(
            dep_graph.parse_core_diff(multi_top, ['src/sample.cpp']),
            ['sample.cpp'],
        )

        multi_class_hdr = (
            'diff --git a/src/sample.h b/src/sample.h\n'
            '@@ -20,6 +20,6 @@ int Box::First()\n'
            '     return a;\n'
            '   }\n'
            '   int Second() {\n'
            '-    return b;\n'
            '+    return b + 1;\n'
            '   }\n'
        )
        self.assertEqual(
            dep_graph.parse_core_diff(multi_class_hdr, ['src/sample.h']),
            ['sample.h'],
        )

        single_if_else = (
            'diff --git a/src/single.cpp b/src/single.cpp\n'
            '@@ -15,5 +15,7 @@ void Alpha::OnlyOne()\n'
            '+    if (ok) {\n'
            '+        step();\n'
            '+    } else {\n'
            '+        fallback();\n'
            '+    }\n'
        )
        self.assertEqual(
            dep_graph.parse_core_diff(single_if_else, ['src/single.cpp']),
            ['single.cpp:Alpha::OnlyOne'],
        )

    def test_h6_cpp_include_traversal(self):
        with tempfile.TemporaryDirectory() as td:
            root = Path(td) / 'repo'
            core_src = Path(td) / 'core' / 'src'
            write_text(core_src / 'util' / 'base.h', 'inline int BaseFn() { return 1; }\n')
            write_text(core_src / 'util' / 'mid.h', '#include "base.h"\n')
            write_text(core_src / 'worker.cpp', '#include <util/mid.h>\nint Run() { return BaseFn(); }\n')
            write_text(core_src / 'unused.h', 'inline int Unused() { return 0; }\n')

            write_text(root / 'components' / 'worker' / 'scope', 'linked worker.cpp Run\n')
            write_text(
                root / 'components' / 'worker' / 'specs' / 'Worker_If.tla',
                '---- MODULE Worker_If ----\nEXTENDS Naturals\n====\n',
            )
            write_text(root / 'models' / 'top' / 'scope', 'linked top.cpp TopRun\n')
            write_text(
                root / 'models' / 'top' / 'specs' / 'Top.tla',
                '---- MODULE Top ----\nW == INSTANCE Worker_If\n====\n',
            )

            graph = dep_graph.build_graph(root)
            res = dep_graph.query_affected(graph, ['util/base.h'], core_src=str(core_src))
            self.assertIn('components/worker', res['affected'])
            self.assertIn('models/top', res['affected'])

            res_unused = dep_graph.query_affected(graph, ['unused.h'], core_src=str(core_src))
            self.assertEqual(res_unused['affected'], [])

            env = dict(os.environ)
            env['BITCOIN_SRC'] = str(core_src)
            p = run_dep_graph(root, '--format', 'json', '--affected', 'src/util/base.h', env=env)
            self.assertEqual(p.returncode, 0, p.stderr)
            cli_data = json.loads(p.stdout)
            self.assertIn('components/worker', cli_data['affected'])
            self.assertIn('models/top', cli_data['affected'])

    def test_embedded_dependency_include_roots(self):
        with tempfile.TemporaryDirectory() as td:
            root = Path(td) / 'repo'
            core_src = Path(td) / 'core' / 'src'
            write_text(core_src / 'hash.h', 'inline int CoreHash() { return 1; }\n')
            write_text(core_src / 'leveldb' / 'include' / 'leveldb' / 'db.h', 'struct DB {};\n')
            write_text(core_src / 'leveldb' / 'db' / 'dbformat.h', '#include "leveldb/db.h"\n')
            write_text(core_src / 'leveldb' / 'db' / 'db_impl.cc', '#include "db/dbformat.h"\nint Open() { return 0; }\n')
            write_text(core_src / 'univalue' / 'include' / 'univalue.h', 'struct UniValue {};\n')
            write_text(core_src / 'rpc.cpp', '#include <univalue.h>\n#include <hash.h>\nint Rpc() { return CoreHash(); }\n')
            write_text(core_src / 'secp256k1' / 'include' / 'secp256k1.h', 'int secp_api();\n')
            write_text(core_src / 'secp256k1' / 'src' / 'hash.h', 'int secp_hash();\n')
            write_text(core_src / 'secp256k1' / 'src' / 'scalar.h', '#include "hash.h"\n')
            write_text(core_src / 'secp256k1' / 'src' / 'modules' / 'mod' / 'impl.h', '#include <scalar.h>\n#include <secp256k1.h>\n')
            write_text(core_src / 'secp256k1' / 'src' / 'secp256k1.c', '#include "modules/mod/impl.h"\nint secp_api() { return 0; }\n')
            write_text(core_src / 'minisketch' / 'include' / 'minisketch.h', 'int sketch_api();\n')
            write_text(core_src / 'node' / 'minisketchwrapper.cpp', '#include <minisketch.h>\nint Wrap() { return sketch_api(); }\n')

            write_text(root / 'models' / 'ldb' / 'scope', 'linked leveldb/db/db_impl.cc Open\n')
            write_text(root / 'models' / 'rpc' / 'scope', 'linked rpc.cpp Rpc\n')
            write_text(root / 'lean' / 'secp' / 'scope', 'proved secp256k1/src/secp256k1.c secp_api\n')
            write_text(root / 'components' / 'sketch' / 'scope', 'linked node/minisketchwrapper.cpp Wrap\n')

            graph = dep_graph.build_graph(root)
            self.assertEqual(
                dep_graph.query_affected(graph, ['src/leveldb/db/dbformat.h'], core_src=str(core_src))['affected'],
                ['models/ldb'],
            )
            self.assertEqual(
                dep_graph.query_affected(graph, ['src/leveldb/include/leveldb/db.h'], core_src=str(core_src))['affected'],
                ['models/ldb'],
            )
            self.assertEqual(
                dep_graph.query_affected(graph, ['src/univalue/include/univalue.h'], core_src=str(core_src))['affected'],
                ['models/rpc'],
            )
            self.assertEqual(
                dep_graph.query_affected(graph, ['src/secp256k1/include/secp256k1.h'], core_src=str(core_src))['affected'],
                ['lean/secp'],
            )
            self.assertEqual(
                dep_graph.query_affected(graph, ['src/secp256k1/src/scalar.h'], core_src=str(core_src))['affected'],
                ['lean/secp'],
            )
            self.assertEqual(
                dep_graph.query_affected(graph, ['src/secp256k1/src/hash.h'], core_src=str(core_src))['affected'],
                ['lean/secp'],
            )
            self.assertEqual(
                dep_graph.query_affected(graph, ['src/hash.h'], core_src=str(core_src))['affected'],
                ['models/rpc'],
            )
            self.assertEqual(
                dep_graph.query_affected(graph, ['src/minisketch/include/minisketch.h'], core_src=str(core_src))['affected'],
                ['components/sketch'],
            )


class AuditToolsH7SpecLintLeanSoundnessTest(unittest.TestCase):
    def test_h7_lean_soundness_catches_all_escapes(self):
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            ldir = root / 'lean' / 'unsound' / 'lean'
            write_text(
                ldir / 'Bad.lean',
                'axiom fakeAxiom : False\n'
                'theorem t1 : True := by sorry\n'
                'theorem t2 : True := by admit\n'
                'theorem t3 : 1 + 1 = 2 := by native_decide\n'
                'unsafe def badUnsafe (x : Nat) : Nat := x\n'
                '@[extern "c_bad"] def badExtern (x : Nat) : Nat := x\n'
                '@[implemented_by badUnsafe] def badImpl (x : Nat) : Nat := x\n'
                'partial def badPartial (n : Nat) : Nat := badPartial n\n'
                '@[export lean_entry]\n'
                'def entry (n : Nat) : Nat := badExtern (badImpl (badPartial n))\n',
            )

            p_json = run_spec_lint(root, '--strict', '--json', 'unsound')
            self.assertEqual(p_json.returncode, 1, p_json.stdout + p_json.stderr)
            row = json.loads(p_json.stdout)[0]
            kinds = {item['kind'] for item in row['lean_soundness']}
            self.assertEqual(
                kinds,
                {'axiom', 'sorry', 'admit', 'native_decide', 'unsafe', 'extern', 'implemented_by', 'partial_def'},
            )

            p_md = run_spec_lint(root, '--strict', 'unsound')
            self.assertEqual(p_md.returncode, 1, p_md.stdout + p_md.stderr)
            self.assertIn('Lean Soundness', p_md.stdout)
            self.assertIn('[lean-soundness]', p_md.stdout)

    def test_h7_lean_soundness_clean_code_comments_strings_and_main_partial_pass(self):
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            ldir = root / 'lean' / 'cleanpkg' / 'lean'
            write_text(
                ldir / 'Spec.lean',
                '-- sorry admit axiom native_decide unsafe @[extern "x"] @[implemented_by y] partial def f\n'
                '/- nested /- sorry axiom native_decide unsafe -/ @[extern "z"] partial def g -/\n'
                '@[export lean_msg]\n'
                'def msg : String := "sorry admit axiom native_decide unsafe @[extern] @[implemented_by] partial def"\n'
                'theorem ok : 1 + 1 = 2 := rfl\n',
            )
            write_text(
                ldir / 'Main.lean',
                'partial def loop (n : Nat) : Nat := if n == 0 then 0 else loop (n - 1)\n'
                'def main : IO Unit := do\n'
                '  let _ := loop 1\n'
                '  pure ()\n',
            )
            write_text(
                ldir / 'ExtraMain.lean',
                'partial def driver (n : Nat) : Nat := if n == 0 then 0 else driver (n - 1)\n'
                'def main : IO Unit := do\n'
                '  let _ := driver 1\n'
                '  pure ()\n',
            )

            p_json = run_spec_lint(root, '--strict', '--json', 'cleanpkg')
            self.assertEqual(p_json.returncode, 0, p_json.stdout + p_json.stderr)
            row = json.loads(p_json.stdout)[0]
            self.assertEqual(row['lean_soundness'], [])


class AuditToolsH8MutateTest(unittest.TestCase):
    def test_h8_mutate_auto_discovers_header_cpp_dependents(self):
        with tempfile.TemporaryDirectory() as td:
            base = Path(td)
            core_src = base / 'core' / 'src'
            model_dir = base / 'repo' / 'models' / 'demo'
            write_text(core_src / 'foo.h', 'inline int FooVal() { return 1; }\n')
            write_text(core_src / 'mid.h', '#include <foo.h>\n')
            write_text(core_src / 'foo.cpp', '#include "foo.h"\nint UseFoo() { return FooVal(); }\n')
            write_text(core_src / 'consumer.cpp', '#include <mid.h>\nint UseMid() { return FooVal(); }\n')
            write_text(core_src / 'other.cpp', 'int Other() { return 2; }\n')
            write_text(core_src / 'test' / 'foo_test.cpp', '#include "foo.h"\nint T() { return FooVal(); }\n')
            write_text(core_src / 'bitcoind.cpp', '#include "foo.h"\nint main() { return 0; }\n')

            write_text(model_dir / 'scope', 'linked foo.h FooVal\nlinked consumer.cpp UseMid\n')
            write_text(model_dir / 'link' / 'fuzz_tlac.cpp', '#include <foo.h>\n')

            deps_model = mutate.discover_header_dependents('foo.h', str(core_src), model_dir=str(model_dir))
            self.assertEqual(deps_model, ['consumer.cpp', 'foo.cpp'])

            deps_global = mutate.discover_header_dependents('foo.h', str(core_src), model_dir=None)
            self.assertEqual(deps_global, ['consumer.cpp', 'foo.cpp'])
            self.assertNotIn('test/foo_test.cpp', deps_global)
            self.assertNotIn('bitcoind.cpp', deps_global)
            self.assertNotIn('other.cpp', deps_global)

            deps_merged = mutate.discover_header_dependents(
                'foo.h',
                str(core_src),
                model_dir=str(model_dir),
                hardcoded=['extra.cpp'],
            )
            self.assertEqual(deps_merged, ['consumer.cpp', 'extra.cpp', 'foo.cpp'])

    def test_h8_parse_bfs_summary_rejects_truncated_and_skipped(self):
        self.assertEqual(
            mutate.parse_bfs_summary(
                'tlac-bfs-link: states=27 edges=50 behaviours=25 skipped=0 compared=121 mismatches=0 depth=5 truncated=0 rc=0 time=0.024s\n'
            ),
            (25, 0),
        )
        self.assertIsNone(
            mutate.parse_bfs_summary(
                'tlac-bfs-link: states=27 edges=50 behaviours=25 skipped=0 compared=121 mismatches=0 depth=5 truncated=1 rc=0 time=0.024s\n'
            )
        )
        self.assertIsNone(
            mutate.parse_bfs_summary(
                'tlac-bfs-link: states=27 edges=50 behaviours=25 skipped=25 compared=0 mismatches=0 depth=5 truncated=0 rc=0 time=0.024s\n'
            )
        )
        self.assertIsNone(
            mutate.parse_bfs_summary(
                'tlac-bfs-link: states=27 edges=50 behaviours=10 skipped=10 compared=5 mismatches=0 depth=5 truncated=0 rc=0 time=0.024s\n'
            )
        )
        self.assertIsNone(
            mutate.parse_bfs_summary(
                'tlac-bfs-link: states=27 edges=50 behaviours=10 skipped=0 compared=0 mismatches=0 depth=5 truncated=0 rc=0 time=0.024s\n'
            )
        )
        self.assertIsNone(
            mutate.parse_bfs_summary(
                'tlac-bfs-link: states=27 edges=50 behaviours=0 skipped=0 compared=0 mismatches=0 depth=5 truncated=0 rc=0 time=0.024s\n'
            )
        )

    def test_h8_run_lean_fuzz_mutant_marks_nonzero_replay_killed(self):
        with tempfile.TemporaryDirectory() as td:
            base = Path(td)
            core_src = base / 'core' / 'src'
            work_dir = base / 'work'
            corpus_dir = base / 'corpus'
            work_dir.mkdir(parents=True)
            corpus_dir.mkdir(parents=True)
            write_text(core_src / 'node' / 'eviction.cpp', 'int f() {\n    return 1;\n}\n')
            fake_bin = base / 'fake_bin'
            write_text(fake_bin, '#!/usr/bin/env bash\necho "MISMATCH in eviction" >&2\nexit 2\n')
            fake_bin.chmod(fake_bin.stat().st_mode | stat.S_IXUSR)
            mut = {
                'file': 'node/eviction.cpp',
                'line': 2,
                'fn': 'f',
                'cat': 'ret',
                'orig': 'return 1;',
                'mut': 'return 0;',
                'new_line': '    return 0;',
            }
            ref = {'info': {'core_srcs': ['node/eviction.cpp']}, 'corpus_dir': str(corpus_dir), 'affected': {'node/eviction.cpp': True}}
            with mock.patch.object(mutate, 'lean_fuzz_build', return_value=str(fake_bin)) as build:
                idx, ret_mut, status, detail = mutate.run_lean_fuzz_mutant(
                    'eviction', 0, mut, str(base), str(core_src), str(base / 'build'), str(work_dir), ref,
                )
            self.assertEqual((idx, ret_mut, status, detail), (0, mut, 'KILLED', 'replay:MISMATCH in eviction'))
            self.assertTrue(build.call_args.kwargs['tree_dir'].endswith('tree'))
            ref['affected'] = {'node/eviction.cpp': False}
            with mock.patch.object(mutate, 'lean_fuzz_build') as build:
                self.assertEqual(
                    mutate.run_lean_fuzz_mutant('eviction', 1, mut, str(base), str(core_src), '', str(work_dir), ref)[2],
                    'NOT_LINKED',
                )
            build.assert_not_called()


class RepoCommonParsersTest(unittest.TestCase):
    def test_scope_and_configs_and_comment_strippers(self):
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            scope = root / 'scope'
            write_text(
                scope,
                '# comment line\n'
                'proved src/a.cpp A::One A::Two\n'
                'linked ./a.cpp A::Three\n'
                'linked b.h\n'
                'linked b.h IgnoredAfterWholeFile\n'
                'bad_kind c.cpp Foo\n',
            )
            rows = list(repo.iter_scope_rows(scope, skip_comments=True))
            self.assertEqual(
                [(ln, k, f, syms) for ln, k, f, syms, _ in rows],
                [
                    (2, 'proved', 'src/a.cpp', ['A::One', 'A::Two']),
                    (3, 'linked', './a.cpp', ['A::Three']),
                    (4, 'linked', 'b.h', []),
                    (5, 'linked', 'b.h', ['IgnoredAfterWholeFile']),
                    (6, None, '', []),
                ],
            )
            self.assertEqual(
                repo.parse_scope_map(scope, normalize=True),
                {'a.cpp': {'A::One', 'A::Two', 'A::Three'}, 'b.h': None},
            )
            mdir = root / 'models' / 'demo'
            write_text(
                mdir / 'link' / 'configs.txt',
                'a_ok link match FOO=1 BAR=baz\n'
                'a_ok link match FOO=2\n'
                'a_cal cal mismatch CAL_MUT=1\n'
                'short_row link\n',
            )
            self.assertEqual(repo.parse_link_configs(str(mdir)), [('a_ok', {'FOO': '1', 'BAR': 'baz'})])
            raw_rows = list(repo.iter_configs_txt(str(mdir)))
            self.assertEqual(len(raw_rows), 4)
            self.assertIsNone(raw_rows[3][1])

            tla = 'pre\n---- MODULE M ----\nX == "(* keep *)" (* outer (* inner *) *) \\* eol\n====\npost\n'
            clean_lint = repo.strip_tla_comments(tla)
            self.assertIn('"(* keep *)"', clean_lint)
            self.assertNotIn('inner', clean_lint)
            self.assertNotIn('eol', clean_lint)
            clean_dep = repo.strip_tla_comments(tla, module_only=True, blank_strings=True)
            self.assertNotIn('pre', clean_dep)
            self.assertNotIn('post', clean_dep)
            self.assertNotIn('keep', clean_dep)

            lean = 'def x := s!"hi {foo}" -- cmt\n/- outer /- inner -/ -/\ndef y := "sorry"\n'
            self.assertIn('"sorry"', repo.strip_lean_comments(lean, blank_strings=False))
            clean_lean = repo.strip_lean_comments(lean, blank_strings=True)
            self.assertIn('{foo}', clean_lean)
            self.assertNotIn('sorry', clean_lean)
            self.assertNotIn('inner', clean_lean)

            (root / 'components' / 'alpha' / 'specs').mkdir(parents=True)
            extra = root / 'extra_lib'
            extra.mkdir()
            self.assertEqual(
                repo.library_dirs(root, extra=f'{extra}:{root / "missing"}', existing_only=True),
                [str(root / 'components' / 'alpha' / 'specs'), str(extra)],
            )


class AuditToolsStyleTest(unittest.TestCase):
    def test_zero_comments_and_zero_docstrings_in_owned_files(self):
        owned = (
            TOOLS_DIR / 'repo.py',
            TOOLS_DIR / 'coverage.py',
            TOOLS_DIR / 'dep_graph.py',
            TOOLS_DIR / 'spec_lint.py',
            TOOLS_DIR / 'mutate.py',
            TOOLS_DIR / 'tlcmod.py',
            TOOLS_DIR / 'check' / 'cfgmeta.py',
            Path(__file__).resolve(),
        )
        for path in owned:
            src = path.read_text(encoding='utf-8')
            for tok in tokenize.generate_tokens(io.StringIO(src).readline):
                if tok.type == tokenize.COMMENT:
                    is_shebang = tok.start == (1, 0) and tok.string == '#!/usr/bin/env python3'
                    self.assertTrue(
                        is_shebang,
                        f'comment found in {path}:{tok.start[0]}: {tok.string}',
                    )
            tree = ast.parse(src, filename=str(path))
            for node in ast.walk(tree):
                if isinstance(node, (ast.Module, ast.ClassDef, ast.FunctionDef, ast.AsyncFunctionDef)):
                    self.assertIsNone(
                        ast.get_docstring(node, clean=False),
                        f'docstring found in {path} on {type(node).__name__}',
                    )


if __name__ == '__main__':
    unittest.main()

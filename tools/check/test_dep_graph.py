import ast
import io
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import tokenize
import unittest

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
TOOLS_DIR = ROOT / 'tools'
DEP_GRAPH = TOOLS_DIR / 'dep_graph.py'

if str(TOOLS_DIR) not in sys.path:
    sys.path.insert(0, str(TOOLS_DIR))

import dep_graph


def run_cli(root, *args):
    return subprocess.run(
        [sys.executable, '-I', str(DEP_GRAPH), '--root', str(root), *args],
        capture_output=True,
        text=True,
        check=False,
    )


def write_text(path, content):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(content, encoding='utf-8')


class DepGraphSyntheticTest(unittest.TestCase):
    def test_tla_instance_multihop_and_comment_stripping(self):
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            write_text(root / 'components' / 'compA' / 'scope', 'linked alpha.cpp Alpha::Step\n')
            write_text(
                root / 'components' / 'compA' / 'specs' / 'CompA_If.tla',
                '---- MODULE CompA_If ----\n'
                'EXTENDS Naturals\n'
                '====\n',
            )
            write_text(
                root / 'components' / 'compA' / 'specs' / 'CompARef.tla',
                '---- MODULE CompARef ----\n'
                'If == INSTANCE CompA_If WITH x <- x\n'
                '====\n',
            )

            write_text(root / 'components' / 'compB' / 'scope', 'linked beta.cpp Beta::Run\n')
            write_text(
                root / 'components' / 'compB' / 'specs' / 'CompB_If.tla',
                '---- MODULE CompB_If ----\n'
                'EXTENDS Naturals\n'
                '====\n',
            )
            write_text(
                root / 'components' / 'compB' / 'specs' / 'CompB.tla',
                '---- MODULE CompB ----\n'
                'EXTENDS Naturals\n'
                '\\* LOCAL INSTANCE Ghost_If\n'
                '(* nested (* comment *) INSTANCE Ghost_If *)\n'
                'Str == "INSTANCE Ghost_If"\n'
                'A == INSTANCE CompA_If WITH x <- x\n'
                '====\n'
                'INSTANCE Ghost_If\n',
            )
            write_text(
                root / 'components' / 'compB' / 'specs' / '.lake' / 'Ignored.tla',
                '---- MODULE Ignored ----\n'
                'LOCAL INSTANCE Ghost_If\n'
                '====\n',
            )
            write_text(
                root / 'components' / 'compB' / 'specs' / 'out' / 'IgnoredOut.tla',
                '---- MODULE IgnoredOut ----\n'
                'LOCAL INSTANCE Ghost_If\n'
                '====\n',
            )

            write_text(root / 'components' / 'ghost' / 'scope', 'linked ghost.cpp Ghost::Noop\n')
            write_text(
                root / 'components' / 'ghost' / 'specs' / 'Ghost_If.tla',
                '---- MODULE Ghost_If ----\n'
                'EXTENDS Naturals\n'
                '====\n',
            )

            write_text(root / 'models' / 'seamC' / 'scope', 'linked seam.cpp Seam::Glue\n')
            write_text(
                root / 'models' / 'seamC' / 'specs' / 'SeamC.tla',
                '---- MODULE SeamC ----\n'
                'LOCAL INSTANCE CompB_If\n'
                '====\n',
            )

            write_text(root / 'models' / 'extD' / 'scope', 'linked extd.cpp ExtD::Fn\n')
            write_text(
                root / 'models' / 'extD' / 'specs' / 'ExtD.tla',
                '---- MODULE ExtD ----\n'
                'EXTENDS Naturals, CompB_If\n'
                '====\n',
            )

            (root / 'models' / 'empty_untracked').mkdir(parents=True)

            graph = dep_graph.build_graph(root)
            self.assertNotIn('models/empty_untracked', graph['targets'])
            self.assertEqual(
                graph['interfaces'],
                {
                    'CompA_If': 'components/compA',
                    'CompB_If': 'components/compB',
                    'Ghost_If': 'components/ghost',
                },
            )
            edge_pairs = {(e['from'], e['to'], e['kind']) for e in graph['tla_edges']}
            self.assertEqual(
                edge_pairs,
                {
                    ('components/compA', 'components/compB', 'INSTANCE'),
                    ('components/compB', 'models/seamC', 'INSTANCE'),
                    ('components/compB', 'models/extD', 'EXTENDS'),
                },
            )

            res = dep_graph.query_affected(graph, ['alpha.cpp'])
            self.assertEqual(res['direct'], ['components/compA'])
            self.assertEqual(
                res['transitive'],
                ['components/compB', 'models/extD', 'models/seamC'],
            )
            self.assertEqual(
                res['affected'],
                ['components/compA', 'components/compB', 'models/extD', 'models/seamC'],
            )

            res_ghost = dep_graph.query_affected(graph, ['ghost.cpp'])
            self.assertEqual(res_ghost['direct'], ['components/ghost'])
            self.assertEqual(res_ghost['transitive'], [])

    def test_lakefile_toml_and_lean_transitivity(self):
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            write_text(
                root / 'lean' / 'common' / 'scope',
                'proved util/common.cpp Common::Hash\n',
            )
            write_text(
                root / 'lean' / 'common' / 'lakefile.toml',
                'name = "common"\n',
            )

            write_text(
                root / 'lean' / 'foo' / 'scope',
                'proved util/foo.cpp Foo::Eval\n',
            )
            write_text(
                root / 'lean' / 'foo' / 'lakefile.toml',
                'name = "foo"\n'
                '[[require]]\n'
                'name = "common"\n'
                'path = "../common"\n'
                '[[require]]\n'
                'name = "mathlib"\n'
                'git = "https://example.invalid/mathlib"\n',
            )

            write_text(
                root / 'lean' / 'bar' / 'scope',
                'proved util/bar.cpp Bar::Check\n',
            )
            write_text(
                root / 'lean' / 'bar' / 'lakefile.toml',
                'name = "bar"\n'
                '[[require]]\n'
                'name = "foo"\n'
                'path = "../foo"\n',
            )

            write_text(
                root / 'lean' / 'baz' / 'scope',
                'proved util/baz.cpp Baz::Check\n',
            )
            write_text(
                root / 'lean' / 'baz' / 'lakefile.lean',
                '-- require ghost from "../ghost"\n'
                '/- require /- nested -/ ghost from "../ghost" -/\n'
                'require mathlib from git "https://example.invalid/mathlib"\n'
                'require bar from "../bar"\n',
            )

            graph = dep_graph.build_graph(root)
            lake_pairs = {(e['from'], e['to'], e['require']) for e in graph['lake_edges']}
            self.assertEqual(
                lake_pairs,
                {
                    ('lean/common', 'lean/foo', 'common'),
                    ('lean/foo', 'lean/bar', 'foo'),
                    ('lean/bar', 'lean/baz', 'bar'),
                },
            )

            res = dep_graph.query_affected(graph, ['src/util/common.cpp'])
            self.assertEqual(res['direct'], ['lean/common'])
            self.assertEqual(res['transitive'], ['lean/bar', 'lean/baz', 'lean/foo'])

    def test_three_layer_combined_lake_and_tla_transitivity(self):
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            write_text(
                root / 'lean' / 'feefrac' / 'scope',
                'proved util/feefrac.h FeeFrac::operator<\n',
            )
            write_text(
                root / 'lean' / 'feefrac' / 'lakefile.toml',
                'name = "feefrac"\n',
            )

            write_text(
                root / 'components' / 'txgraph' / 'scope',
                'linked txgraph.cpp TxGraphImpl::AddTransaction\n',
            )
            write_text(
                root / 'components' / 'txgraph' / 'lean' / 'lakefile.toml',
                'name = "txgraph"\n'
                '[[require]]\n'
                'name = "feefrac"\n'
                'path = "../../../lean/feefrac"\n',
            )
            write_text(
                root / 'components' / 'txgraph' / 'specs' / 'TxGraph_If.tla',
                '---- MODULE TxGraph_If ----\n'
                'EXTENDS Naturals\n'
                '====\n',
            )

            write_text(
                root / 'components' / 'mempool' / 'scope',
                'linked txmempool.cpp CTxMemPool::addNewTransaction\n',
            )
            write_text(
                root / 'components' / 'mempool' / 'specs' / 'Mempool_If.tla',
                '---- MODULE Mempool_If ----\n'
                'EXTENDS Naturals\n'
                '====\n',
            )
            write_text(
                root / 'components' / 'mempool' / 'specs' / 'ClusterMempool.tla',
                '---- MODULE ClusterMempool ----\n'
                'TG == INSTANCE TxGraph_If\n'
                '====\n',
            )

            write_text(
                root / 'models' / 'pkgrelay' / 'scope',
                'linked policy/packages.cpp CheckPackage\n',
            )
            write_text(
                root / 'models' / 'pkgrelay' / 'specs' / 'PkgRelay.tla',
                '---- MODULE PkgRelay ----\n'
                'MP == INSTANCE Mempool_If\n'
                '====\n',
            )

            p = run_cli(root, '--format', 'json', 'util/feefrac.h')
            self.assertEqual(p.returncode, 0, p.stderr)
            res = json.loads(p.stdout)
            self.assertEqual(res['direct'], ['lean/feefrac'])
            self.assertEqual(
                res['transitive'],
                ['components/mempool', 'components/txgraph', 'models/pkgrelay'],
            )

    def test_symbol_vs_file_matching_and_reject_checked(self):
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            write_text(
                root / 'components' / 'owner' / 'scope',
                'linked net.cpp Peer::Send ProxyServer<Thread>::getName\n'
                'linked whole.cpp\n',
            )
            write_text(
                root / 'models' / 'dup' / 'scope',
                'linked net.cpp Peer::Send\n',
            )

            graph = dep_graph.build_graph(root)
            self.assertEqual(
                graph['owners']['net.cpp:Peer::Send'],
                ['components/owner', 'models/dup'],
            )

            r_owned = dep_graph.query_affected(graph, ['net.cpp:Peer::Send'])
            self.assertEqual(r_owned['direct'], ['components/owner', 'models/dup'])

            r_suffix = dep_graph.query_affected(graph, ['src/net.cpp:Send'])
            self.assertEqual(r_suffix['direct'], ['components/owner', 'models/dup'])

            r_tpl = dep_graph.query_affected(graph, ['net.cpp:ProxyServer::getName'])
            self.assertEqual(r_tpl['direct'], ['components/owner'])

            r_owned_file = dep_graph.query_affected(graph, ['net.cpp'])
            self.assertEqual(r_owned_file['direct'], ['components/owner', 'models/dup'])

            r_star = dep_graph.query_affected(graph, ['whole.cpp:AnyFunc'])
            self.assertEqual(r_star['direct'], ['components/owner'])

            r_target_full = dep_graph.query_affected(graph, ['components/owner'])
            self.assertEqual(r_target_full['direct'], ['components/owner'])

            r_target_bare = dep_graph.query_affected(graph, ['owner'])
            self.assertEqual(r_target_bare['direct'], ['components/owner'])

            bad_scope = root / 'models' / 'bad' / 'scope'
            write_text(bad_scope, 'checked net.cpp Peer::Send\n')
            with self.assertRaises(ValueError):
                dep_graph.parse_scope_file(bad_scope)
            with self.assertRaises(ValueError):
                dep_graph.build_graph(root)

            write_text(bad_scope, 'bound net.cpp Peer::Send\n')
            with self.assertRaises(ValueError):
                dep_graph.parse_scope_file(bad_scope)
            with self.assertRaises(ValueError):
                dep_graph.build_graph(root)

    def test_core_diff_hunk_parsing(self):
        self.assertEqual(
            dep_graph.parse_cpp_hunk_symbol(
                'bool TxDownloadManagerImpl::AlreadyHaveTx(const GenTxid& gtxid) const'
            ),
            'TxDownloadManagerImpl::AlreadyHaveTx',
        )
        self.assertEqual(
            dep_graph.parse_cpp_hunk_symbol(
                'static UniValue JSONErrorReply(UniValue objError, const JSONRPCRequest& jreq'
            ),
            'JSONErrorReply',
        )
        self.assertEqual(
            dep_graph.parse_cpp_hunk_symbol(
                'bool PriorityComputer::operator()(const Entry& a, const Entry& b) const'
            ),
            'PriorityComputer::operator()',
        )
        self.assertEqual(
            dep_graph.parse_cpp_hunk_symbol(
                'bool SelectionResult::operator<(const SelectionResult& other) const'
            ),
            'SelectionResult::operator<',
        )
        self.assertEqual(
            dep_graph.parse_cpp_hunk_symbol('TxGraphImpl::~TxGraphImpl()'),
            'TxGraphImpl::~TxGraphImpl',
        )
        self.assertEqual(
            dep_graph.parse_cpp_hunk_symbol(
                'template <typename SetType> void DepGraph<SetType>::AddTransaction(int x)'
            ),
            'DepGraph<SetType>::AddTransaction',
        )
        self.assertEqual(
            dep_graph.parse_cpp_hunk_symbol(
                '[[nodiscard]] bool (anonymous namespace)::Helper::Check(int x)'
            ),
            'Helper::Check',
        )
        self.assertIsNone(dep_graph.parse_cpp_hunk_symbol(''))
        self.assertIsNone(dep_graph.parse_cpp_hunk_symbol('public:'))
        self.assertIsNone(dep_graph.parse_cpp_hunk_symbol('void StopHTTPRPC();'))
        self.assertIsNone(dep_graph.parse_cpp_hunk_symbol('enum HTTPStatusCode : int;'))
        self.assertIsNone(dep_graph.parse_cpp_hunk_symbol('if (ready)'))
        self.assertIsNone(dep_graph.parse_cpp_hunk_symbol('#define MAX_TX(a)'))
        self.assertIsNone(dep_graph.parse_cpp_hunk_symbol('static const auto fn = make(1)'))

        sample_diff = (
            'diff --git a/doc/notes.md b/doc/notes.md\n'
            '@@ -1 +1 @@ heading\n'
            'diff --git a/src/txrequest.cpp b/src/txrequest.cpp\n'
            '@@ -100,2 +100,3 @@ void TxRequestTracker::Impl::ReceivedInv(NodeId peer)\n'
            'diff --git a/src/node/interfaces.cpp b/src/node/interfaces.cpp\n'
            '@@ -366,2 +366,4 @@ public:\n'
            'diff --git a/src/policy/rbf.h b/src/policy/rbf.h\n'
            '@@ -20 +20 @@ bool PaysForRBF();\n'
        )
        changed = [
            'doc/notes.md',
            'src/txrequest.cpp',
            'src/node/interfaces.cpp',
            'src/policy/rbf.h',
        ]
        queries = dep_graph.parse_core_diff(sample_diff, changed)
        self.assertEqual(
            queries,
            [
                'node/interfaces.cpp',
                'policy/rbf.h',
                'txrequest.cpp:TxRequestTracker::Impl::ReceivedInv',
            ],
        )

    def test_cli_core_diff_against_temp_git_repo(self):
        with tempfile.TemporaryDirectory() as td:
            root = Path(td) / 'repo'
            core = Path(td) / 'core'
            write_text(
                root / 'components' / 'alpha' / 'scope',
                'linked alpha.cpp Alpha::Foo Alpha::Bar\n',
            )
            write_text(
                root / 'components' / 'alpha' / 'specs' / 'Alpha_If.tla',
                '---- MODULE Alpha_If ----\nEXTENDS Naturals\n====\n',
            )
            write_text(
                root / 'models' / 'seam' / 'scope',
                'linked seam.cpp Seam::Main\n',
            )
            write_text(
                root / 'models' / 'seam' / 'specs' / 'Seam.tla',
                '---- MODULE Seam ----\nA == INSTANCE Alpha_If\n====\n',
            )

            core.mkdir(parents=True)
            git_env = {
                **os.environ,
                'GIT_AUTHOR_NAME': 'Test',
                'GIT_AUTHOR_EMAIL': 'test@example.com',
                'GIT_COMMITTER_NAME': 'Test',
                'GIT_COMMITTER_EMAIL': 'test@example.com',
            }
            subprocess.run(['git', '-C', str(core), 'init', '-q'], check=True, env=git_env)
            write_text(
                core / 'src' / 'alpha.cpp',
                'namespace Alpha {\n'
                'int Foo() {\n'
                '    int x = 1;\n'
                '    return x;\n'
                '}\n'
                'int Unrelated() {\n'
                '    int y = 2;\n'
                '    return y;\n'
                '}\n'
                '}\n',
            )
            subprocess.run(['git', '-C', str(core), 'add', '.'], check=True, env=git_env)
            subprocess.run(
                ['git', '-C', str(core), 'commit', '-q', '-m', 'init'],
                check=True,
                env=git_env,
            )
            write_text(
                core / 'src' / 'alpha.cpp',
                'namespace Alpha {\n'
                'int Foo() {\n'
                '    int x = 42;\n'
                '    return x;\n'
                '}\n'
                'int Unrelated() {\n'
                '    int y = 2;\n'
                '    return y;\n'
                '}\n'
                '}\n',
            )
            subprocess.run(
                ['git', '-C', str(core), 'commit', '-q', '-am', 'edit foo'],
                check=True,
                env=git_env,
            )

            p = run_cli(
                root,
                '--core',
                str(core),
                '--core-diff',
                'HEAD~1..HEAD',
                '--format',
                'json',
            )
            self.assertEqual(p.returncode, 0, p.stderr)
            data = json.loads(p.stdout)
            self.assertEqual(data['direct'], ['components/alpha'])
            self.assertEqual(data['transitive'], ['models/seam'])
            self.assertEqual(data['core_diff']['queries'], ['alpha.cpp:Alpha::Foo'])

    def test_core_diff_signature_line_and_namespace_const(self):
        with tempfile.TemporaryDirectory() as td:
            root = Path(td) / 'repo'
            core = Path(td) / 'core'
            write_text(
                root / 'models' / 'msghand' / 'scope',
                'linked net_processing.cpp PeerManagerImpl::ProcessMessage\n',
            )
            write_text(
                root / 'models' / 'netevict' / 'scope',
                'linked net_processing.cpp PeerManagerImpl::MaybeDiscourageAndDisconnect\n',
            )
            write_text(
                root / 'components' / 'tor_dos' / 'scope',
                'linked torcontrol.cpp MAX_LINE_LENGTH RECONNECT_TIMEOUT_MAX\n',
            )

            core.mkdir(parents=True)
            git_env = {
                **os.environ,
                'GIT_AUTHOR_NAME': 'Test',
                'GIT_AUTHOR_EMAIL': 'test@example.com',
                'GIT_COMMITTER_NAME': 'Test',
                'GIT_COMMITTER_EMAIL': 'test@example.com',
            }
            subprocess.run(['git', '-C', str(core), 'init', '-q'], check=True, env=git_env)
            write_text(
                core / 'src' / 'net_processing.cpp',
                'void PeerManagerImpl::ProcessMessage(int x)\n'
                '{\n'
                '    int a = x;\n'
                '}\n'
                '\n'
                'void PeerManagerImpl::MaybeDiscourageAndDisconnect(int pnode)\n'
                '{\n'
                '    int b = pnode;\n'
                '}\n',
            )
            write_text(
                core / 'src' / 'torcontrol.cpp',
                'void Helper()\n'
                '{\n'
                '    return;\n'
                '}\n'
                'constexpr int MAX_LINE_LENGTH = 100000;\n'
                'constexpr double RECONNECT_TIMEOUT_MAX{600.0};\n',
            )
            subprocess.run(['git', '-C', str(core), 'add', '.'], check=True, env=git_env)
            subprocess.run(['git', '-C', str(core), 'commit', '-q', '-m', 'init'], check=True, env=git_env)

            write_text(
                core / 'src' / 'net_processing.cpp',
                'void PeerManagerImpl::ProcessMessage(int x)\n'
                '{\n'
                '    int a = x;\n'
                '}\n'
                '\n'
                'void PeerManagerImpl::MaybeDiscourageAndDisconnect(int pnode, bool force)\n'
                '{\n'
                '    int b = pnode;\n'
                '}\n',
            )
            subprocess.run(['git', '-C', str(core), 'commit', '-q', '-am', 'edit sig'], check=True, env=git_env)

            p_sig = run_cli(
                root,
                '--core',
                str(core),
                '--core-diff',
                'HEAD~1..HEAD',
                '--format',
                'json',
            )
            self.assertEqual(p_sig.returncode, 0, p_sig.stderr)
            data_sig = json.loads(p_sig.stdout)
            self.assertEqual(
                data_sig['core_diff']['queries'],
                ['net_processing.cpp:PeerManagerImpl::MaybeDiscourageAndDisconnect'],
            )
            self.assertEqual(data_sig['direct'], ['models/netevict'])

            write_text(
                core / 'src' / 'torcontrol.cpp',
                'void Helper()\n'
                '{\n'
                '    return;\n'
                '}\n'
                'constexpr int MAX_LINE_LENGTH = 200000;\n'
                'constexpr double RECONNECT_TIMEOUT_MAX{600.0};\n',
            )
            subprocess.run(['git', '-C', str(core), 'commit', '-q', '-am', 'edit const'], check=True, env=git_env)

            p_const = run_cli(
                root,
                '--core',
                str(core),
                '--core-diff',
                'HEAD~1..HEAD',
                '--format',
                'json',
            )
            self.assertEqual(p_const.returncode, 0, p_const.stderr)
            data_const = json.loads(p_const.stdout)
            self.assertEqual(
                data_const['core_diff']['queries'],
                ['torcontrol.cpp:MAX_LINE_LENGTH'],
            )
            self.assertEqual(data_const['direct'], ['components/tor_dos'])

            diff_no_src = (
                'diff --git a/src/net_processing.cpp b/src/net_processing.cpp\n'
                '@@ -6 +6 @@ void PeerManagerImpl::ProcessMessage(int x)\n'
                '-void PeerManagerImpl::MaybeDiscourageAndDisconnect(int pnode)\n'
                '+void PeerManagerImpl::MaybeDiscourageAndDisconnect(int pnode, bool force)\n'
                'diff --git a/src/torcontrol.cpp b/src/torcontrol.cpp\n'
                '@@ -5 +5 @@ void Helper()\n'
                '-constexpr int MAX_LINE_LENGTH = 100000;\n'
                '+constexpr int MAX_LINE_LENGTH = 200000;\n'
            )
            fallback_q = dep_graph.parse_core_diff(
                diff_no_src,
                ['src/net_processing.cpp', 'src/torcontrol.cpp'],
            )
            self.assertIn('net_processing.cpp:PeerManagerImpl::MaybeDiscourageAndDisconnect', fallback_q)
            self.assertIn('torcontrol.cpp:MAX_LINE_LENGTH', fallback_q)

    def test_header_propagation_env_fallback_and_warning(self):
        with tempfile.TemporaryDirectory() as td:
            root = Path(td) / 'repo'
            core_src = Path(td) / 'core' / 'src'
            write_text(core_src / 'common.h', 'inline int CommonFn() { return 1; }\n')
            write_text(core_src / 'worker.cpp', '#include "common.h"\nint Work() { return CommonFn(); }\n')
            write_text(root / 'components' / 'worker' / 'scope', 'linked worker.cpp Work\n')
            write_text(
                root / 'components' / 'worker' / 'specs' / 'Worker_If.tla',
                '---- MODULE Worker_If ----\nEXTENDS Naturals\n====\n',
            )

            env_with_src = dict(os.environ, BITCOIN_SRC=str(core_src))
            env_with_src.pop('BITCOIN_CORE', None)
            p_src = subprocess.run(
                [sys.executable, '-I', str(DEP_GRAPH), '--root', str(root), '--format', 'json', 'common.h'],
                env=env_with_src,
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(p_src.returncode, 0, p_src.stderr)
            self.assertEqual(p_src.stderr, '')
            self.assertEqual(json.loads(p_src.stdout)['affected'], ['components/worker'])

            env_with_core = dict(os.environ, BITCOIN_CORE=str(core_src.parent))
            env_with_core.pop('BITCOIN_SRC', None)
            p_core = subprocess.run(
                [sys.executable, '-I', str(DEP_GRAPH), '--root', str(root), '--format', 'json', 'common.h'],
                env=env_with_core,
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(p_core.returncode, 0, p_core.stderr)
            self.assertEqual(p_core.stderr, '')
            self.assertEqual(json.loads(p_core.stdout)['affected'], ['components/worker'])

            env_none = dict(os.environ)
            env_none.pop('BITCOIN_SRC', None)
            env_none.pop('BITCOIN_CORE', None)
            p_warn = subprocess.run(
                [sys.executable, '-I', str(DEP_GRAPH), '--root', str(root), '--format', 'json', 'common.h'],
                env=env_none,
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(p_warn.returncode, 0, p_warn.stderr)
            self.assertIn('warning:', p_warn.stderr)
            self.assertEqual(json.loads(p_warn.stdout)['affected'], [])

    def test_index_cpp_symbols_shared_indexer(self):
        with tempfile.TemporaryDirectory() as td:
            hdr = Path(td) / 'sample.h'
            cpp = Path(td) / 'sample.cpp'
            write_text(
                hdr,
                'inline constexpr int LIMIT{10};\n'
                'class Box {\n'
                '    mutable RecursiveMutex cs ACQUIRED_AFTER(::cs_main);\n'
                'public:\n'
                '    static inline bool HasFlag(int f) { return f != 0; }\n'
                '    Mutex& GetMutex() const LOCK_RETURNED(cs);\n'
                '    Box& operator*=(int k) noexcept { return *this; }\n'
                '    SERIALIZE_METHODS(Box, obj) { READWRITE(obj.cs); }\n'
                '};\n',
            )
            write_text(
                cpp,
                '#include "sample.h"\n'
                'namespace ns {\n'
                'Box::Box() = default;\n'
                'int Run(int x) {\n'
                '    if (Box::HasFlag(x)) return x;\n'
                '    return 0;\n'
                '}\n'
                '}\n',
            )
            h_entries = dep_graph.index_cpp_symbols(hdr)
            c_entries = dep_graph.index_cpp_symbols(cpp)
            self.assertTrue(dep_graph.cpp_file_has_symbol(h_entries, 'LIMIT'))
            self.assertTrue(dep_graph.cpp_file_has_symbol(h_entries, 'Box::cs'))
            self.assertTrue(dep_graph.cpp_file_has_symbol(h_entries, 'Box::HasFlag'))
            self.assertTrue(dep_graph.cpp_file_has_symbol(h_entries, 'Box::GetMutex'))
            self.assertTrue(dep_graph.cpp_file_has_symbol(h_entries, 'Box::operator*='))
            self.assertTrue(dep_graph.cpp_file_has_symbol(h_entries, 'Box::SerializationOp'))
            self.assertTrue(dep_graph.cpp_file_has_symbol(c_entries, 'ns::Run'))
            self.assertTrue(dep_graph.cpp_file_has_symbol(c_entries, 'Box::Box'))
            self.assertFalse(dep_graph.cpp_file_has_symbol(c_entries, 'Box::HasFlag'))

    def test_cpp_unlisted_const_fallback_and_type_member_and_header_owner(self):
        with tempfile.TemporaryDirectory() as td:
            root = Path(td) / 'repo'
            core_src = Path(td) / 'core' / 'src'
            write_text(
                core_src / 'validation.cpp',
                'constexpr int64_t MAX_TIMEWARP = 600;\n'
                'static int LocalHelper() { return 1; }\n'
                'bool ContextualCheckBlockHeader() { return LocalHelper() < MAX_TIMEWARP; }\n'
                'bool ActivateBestChain() { return true; }\n',
            )
            write_text(
                core_src / 'chain.h',
                'class CDiskBlockIndex {\n'
                'public:\n'
                '    int h{0};\n'
                '    SERIALIZE_METHODS(CDiskBlockIndex, obj) { READWRITE(obj.h); }\n'
                '};\n'
                'class CBlockIndex {\n'
                'public:\n'
                '    int GetHeight() const { return 0; }\n'
                '};\n',
            )
            write_text(core_src / 'consumer.cpp', '#include <chain.h>\nint UseChain() { return 1; }\n')

            write_text(root / 'components' / 'blockcheck' / 'scope', 'linked validation.cpp ContextualCheckBlockHeader\n')
            write_text(root / 'models' / 'chainstate' / 'scope', 'linked validation.cpp ActivateBestChain\n')
            write_text(root / 'lean' / 'utxo_ser' / 'scope', 'proved chain.h CDiskBlockIndex\n')
            write_text(root / 'components' / 'headers' / 'scope', 'linked chain.h CBlockIndex\n')
            write_text(root / 'models' / 'consumer' / 'scope', 'linked consumer.cpp UseChain\n')

            graph = dep_graph.build_graph(root)
            r_const = dep_graph.query_affected(graph, ['validation.cpp:MAX_TIMEWARP'], core_src=str(core_src))
            self.assertEqual(r_const['direct'], ['components/blockcheck', 'models/chainstate'])

            r_helper = dep_graph.query_affected(graph, ['validation.cpp:LocalHelper'], core_src=str(core_src))
            self.assertEqual(r_helper['direct'], ['components/blockcheck', 'models/chainstate'])

            r_scoped = dep_graph.query_affected(graph, ['validation.cpp:ContextualCheckBlockHeader'], core_src=str(core_src))
            self.assertEqual(r_scoped['direct'], ['components/blockcheck'])

            self.assertTrue(dep_graph.symbol_matches('CDiskBlockIndex', 'CDiskBlockIndex::SerializationOp'))
            self.assertTrue(dep_graph.symbol_matches('DepGraph<SetType>', 'cluster_linearize::DepGraph<T>::AddTx'))
            self.assertFalse(dep_graph.symbol_matches('Peer::Send', 'Peer::Recv'))

            r_ser = dep_graph.query_affected(graph, ['chain.h:CDiskBlockIndex::SerializationOp'], core_src=str(core_src))
            self.assertEqual(r_ser['direct'], ['lean/utxo_ser'])
            self.assertIn('components/headers', r_ser['affected'])
            self.assertIn('models/consumer', r_ser['affected'])

    def test_single_commit_core_diff_end_commit_indexing_and_cli_validation(self):
        with tempfile.TemporaryDirectory() as td:
            root = Path(td) / 'repo'
            core = Path(td) / 'core'
            write_text(root / 'components' / 'alpha' / 'scope', 'linked alpha.cpp Alpha::Foo\n')
            write_text(root / 'components' / 'beta' / 'scope', 'linked alpha.cpp Alpha::Bar\n')

            core.mkdir(parents=True)
            git_env = {
                **os.environ,
                'GIT_AUTHOR_NAME': 'Test',
                'GIT_AUTHOR_EMAIL': 'test@example.com',
                'GIT_COMMITTER_NAME': 'Test',
                'GIT_COMMITTER_EMAIL': 'test@example.com',
            }
            subprocess.run(['git', '-C', str(core), 'init', '-q'], check=True, env=git_env)
            write_text(
                core / 'src' / 'alpha.cpp',
                'namespace Alpha {\n'
                'int Foo() {\n'
                '    return 1;\n'
                '}\n'
                'int Bar() {\n'
                '    return 2;\n'
                '}\n'
                '}\n',
            )
            write_text(core / 'src' / 'unused.cpp', 'int Unused() { return 0; }\n')
            subprocess.run(['git', '-C', str(core), 'add', '.'], check=True, env=git_env)
            subprocess.run(['git', '-C', str(core), 'commit', '-q', '-m', 'c1'], check=True, env=git_env)
            c1 = subprocess.run(['git', '-C', str(core), 'rev-parse', 'HEAD'], capture_output=True, text=True, check=True).stdout.strip()

            write_text(
                core / 'src' / 'alpha.cpp',
                'namespace Alpha {\n'
                'int Foo() {\n'
                '    return 42;\n'
                '}\n'
                'int Bar() {\n'
                '    return 2;\n'
                '}\n'
                '}\n',
            )
            subprocess.run(['git', '-C', str(core), 'commit', '-q', '-am', 'c2'], check=True, env=git_env)
            c2 = subprocess.run(['git', '-C', str(core), 'rev-parse', 'HEAD'], capture_output=True, text=True, check=True).stdout.strip()

            write_text(
                core / 'src' / 'alpha.cpp',
                'namespace Alpha {\n'
                'int Bar() {\n'
                '    int a = 1;\n'
                '    int b = 2;\n'
                '    int c = 3;\n'
                '    return a + b + c;\n'
                '}\n'
                'int Foo() {\n'
                '    return 42;\n'
                '}\n'
                '}\n',
            )
            subprocess.run(['git', '-C', str(core), 'commit', '-q', '-am', 'c3'], check=True, env=git_env)

            p_single = run_cli(root, '--core', str(core), '--core-diff', c2, '--format', 'json')
            self.assertEqual(p_single.returncode, 0, p_single.stderr)
            d_single = json.loads(p_single.stdout)
            self.assertEqual(d_single['core_diff']['queries'], ['alpha.cpp:Alpha::Foo'])
            self.assertEqual(d_single['direct'], ['components/alpha'])

            p_root_commit = run_cli(root, '--core', str(core), '--core-diff', c1, '--format', 'json')
            self.assertEqual(p_root_commit.returncode, 0, p_root_commit.stderr)

            p_bad_rev = run_cli(root, '--core', str(core), '--core-diff', 'deadbeef999999')
            self.assertEqual(p_bad_rev.returncode, 1)
            self.assertIn('invalid git commit or range', p_bad_rev.stderr)

            p_bad_file = run_cli(root, '--core', str(core), 'nosuchfile.cpp')
            self.assertEqual(p_bad_file.returncode, 1)
            self.assertIn('unknown target or file', p_bad_file.stderr)

            p_bad_sym = run_cli(root, '--core', str(core), 'alpha.cpp:NoSuchFunc')
            self.assertEqual(p_bad_sym.returncode, 1)
            self.assertIn("unknown symbol 'NoSuchFunc'", p_bad_sym.stderr)

            p_bare_sym = run_cli(root, '--core', str(core), 'Alpha::Foo')
            self.assertEqual(p_bare_sym.returncode, 1)
            self.assertIn('unknown target or file', p_bare_sym.stderr)

            p_bare_commit = run_cli(root, '--core', str(core), c2[:10])
            self.assertEqual(p_bare_commit.returncode, 1)
            self.assertIn('--core-diff', p_bare_commit.stderr)

            p_unused = run_cli(root, '--core', str(core), 'unused.cpp')
            self.assertEqual(p_unused.returncode, 0, p_unused.stderr)
            self.assertEqual(p_unused.stdout.strip(), '(none)')

    def test_leveldb_univalue_secp_includes_and_default_brace_arg(self):
        with tempfile.TemporaryDirectory() as td:
            root = Path(td) / 'repo'
            core_src = Path(td) / 'core' / 'src'
            write_text(core_src / 'leveldb' / 'include' / 'leveldb' / 'db.h', 'class DB {};\n')
            write_text(core_src / 'leveldb' / 'db' / 'dbformat.h', '#include "leveldb/db.h"\nstatic const int kNumLevels = 7;\n')
            write_text(core_src / 'leveldb' / 'db' / 'version_set.h', '#include "db/dbformat.h"\n')
            write_text(core_src / 'leveldb' / 'db' / 'version_set.cc', '#include "db/version_set.h"\nvoid LogAndApply() {}\n')
            write_text(core_src / 'univalue' / 'include' / 'univalue.h', 'class UniValue {};\n')
            write_text(core_src / 'rpc.cpp', '#include <univalue.h>\nvoid RpcFn() {}\n')
            write_text(core_src / 'secp256k1' / 'include' / 'secp256k1.h', 'typedef struct secp256k1_context_struct secp256k1_context;\n')
            write_text(core_src / 'key.cpp', '#include <secp256k1.h>\nvoid KeyFn() {}\n')

            write_text(root / 'models' / 'leveldb' / 'scope', 'linked leveldb/db/version_set.cc LogAndApply\n')
            write_text(root / 'models' / 'rpc' / 'scope', 'linked rpc.cpp RpcFn\n')
            write_text(root / 'models' / 'key' / 'scope', 'linked key.cpp KeyFn\n')

            graph = dep_graph.build_graph(root)
            for hdr in ('leveldb/db/dbformat.h', 'leveldb/db/version_set.h', 'leveldb/include/leveldb/db.h'):
                r = dep_graph.query_affected(graph, [hdr], core_src=str(core_src))
                self.assertEqual(r['affected'], ['models/leveldb'], hdr)
            self.assertEqual(
                dep_graph.query_affected(graph, ['univalue/include/univalue.h'], core_src=str(core_src))['affected'],
                ['models/rpc'],
            )
            self.assertEqual(
                dep_graph.query_affected(graph, ['secp256k1/include/secp256k1.h'], core_src=str(core_src))['affected'],
                ['models/key'],
            )

            cl = core_src / 'cluster_linearize.h'
            write_text(
                cl,
                'namespace cluster_linearize {\n'
                'void DeclWithBrace(std::vector<int> a = {}, int b = {1});\n'
                'template<typename SetType>\n'
                'std::tuple<int, bool> Linearize(\n'
                '    const int& depgraph,\n'
                '    std::span<const int> old_linearization = {},\n'
                '    bool is_topological = true) noexcept\n'
                '{\n'
                '    int x = depgraph;\n'
                '    if (x < 10) return {x, is_topological};\n'
                '    return {0, false};\n'
                '}\n'
                '}\n',
            )
            entries = dep_graph.index_cpp_symbols(cl)
            by_name = {e[2]: e for e in entries}
            self.assertIn('cluster_linearize::Linearize', by_name)
            self.assertIn('cluster_linearize::DeclWithBrace', by_name)
            self.assertNotIn('cluster_linearize::is_topological', by_name)
            sl, el, _, kind = by_name['cluster_linearize::Linearize']
            self.assertEqual(kind, 'func')
            self.assertLessEqual(sl, 4)
            self.assertEqual(el, 12)


class DepGraphLiveRepoTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.graph = dep_graph.build_graph(ROOT)

    def test_live_interfaces_and_json_schema(self):
        p = run_cli(ROOT, '--format', 'json')
        self.assertEqual(p.returncode, 0, p.stderr)
        data = json.loads(p.stdout)
        self.assertEqual(
            set(data.keys()),
            {'targets', 'interfaces', 'tla_edges', 'lake_edges', 'owners'},
        )
        comp_targets = [tid for tid, m in data['targets'].items() if m['layer'] == 'components']
        self.assertEqual(len(comp_targets), 33)
        for cid in comp_targets:
            self.assertTrue(
                data['targets'][cid]['interfaces'],
                f'{cid} exports no *_If module',
            )
        self.assertEqual(len(data['interfaces']), 35)
        self.assertGreaterEqual(len(data['tla_edges']), 45)

    def test_live_txrequest_transitive_affected(self):
        res = dep_graph.query_affected(self.graph, ['txrequest.cpp'])
        self.assertIn('components/txrequest', res['direct'])
        self.assertEqual(
            res['affected'],
            [
                'components/txrequest',
                'models/pinning',
                'models/pkgrelay',
                'models/reorgtxrelay',
                'models/txdownload',
                'models/txrelay',
            ],
        )
        res_src = dep_graph.query_affected(self.graph, ['src/txrequest.cpp'])
        self.assertEqual(res_src['affected'], res['affected'])

    def test_live_core_files_expected_targets(self):
        res_cl = dep_graph.query_affected(self.graph, ['cluster_linearize.h'])
        self.assertIn('components/clusterlinearize', res_cl['direct'])

        res_ff = dep_graph.query_affected(self.graph, ['util/feefrac.cpp'])
        self.assertIn('lean/clusterlinearize', res_ff['direct'])

        res_cs = dep_graph.query_affected(self.graph, ['wallet/coinselection.cpp'])
        self.assertTrue(
            any(t.endswith('/coinselection') for t in res_cs['direct']),
            res_cs,
        )

        res_tc = dep_graph.query_affected(self.graph, ['consensus/tx_check.cpp'])
        self.assertTrue(
            any(t.endswith('/txcheck') for t in res_tc['direct']),
            res_tc,
        )

        res_rbf = dep_graph.query_affected(self.graph, ['policy/rbf.cpp'])
        self.assertIn('components/mempool', res_rbf['direct'])
        for expected in (
            'components/mempool',
            'models/cmpctreorg',
            'models/feereorg',
            'models/miningmempool',
            'models/pkgrelay',
            'models/reorgmempool',
        ):
            self.assertIn(expected, res_rbf['affected'])

        res_tg = dep_graph.query_affected(self.graph, ['txgraph.cpp'])
        self.assertIn('components/txgraph', res_tg['direct'])
        for expected in (
            'components/mempool',
            'models/cmpctreorg',
            'models/feereorg',
            'models/miningmempool',
            'models/pkgrelay',
            'models/reorgmempool',
        ):
            self.assertIn(expected, res_tg['transitive'])

        res_sym = dep_graph.query_affected(
            self.graph,
            ['node/txdownloadman_impl.cpp:TxDownloadManagerImpl::AlreadyHaveTx'],
        )
        self.assertIn('models/txdownload', res_sym['direct'])

        res_ser = dep_graph.query_affected(
            self.graph,
            ['chain.h:CDiskBlockIndex::SerializationOp'],
        )
        self.assertIn('lean/utxo_ser', res_ser['direct'])

    def test_zero_comments_and_zero_docstrings(self):
        for path in (DEP_GRAPH, Path(__file__).resolve()):
            src = path.read_text(encoding='utf-8')
            tokens = list(tokenize.generate_tokens(io.StringIO(src).readline))
            for tok in tokens:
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

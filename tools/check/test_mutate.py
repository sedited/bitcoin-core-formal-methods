import ast
import io
import json
import os
import shutil
import subprocess
import sys
import tempfile
import time
import tokenize
import unittest
import warnings
from contextlib import redirect_stdout
from pathlib import Path
from unittest import mock

ROOT = Path(__file__).resolve().parents[2]
TOOLS_DIR = ROOT / 'tools'
if str(TOOLS_DIR) not in sys.path:
    sys.path.insert(0, str(TOOLS_DIR))

import mutate


class MutateExtractorTest(unittest.TestCase):
    def _extract_from_cpp(self, code, scoped_fns, rel_file='sample.cpp'):
        with tempfile.TemporaryDirectory() as td:
            fp = Path(td) / 'sample.cpp'
            fp.write_text(code, encoding='utf-8')
            muts = mutate.extract_mutants_for_file(rel_file, str(fp), scoped_fns)
            cov = mutate.compute_extraction_branch_coverage(rel_file, str(fp), scoped_fns, muts)
            return muts, cov

    def test_find_scoped_fn_ranges_complex_cpp(self):
        src = '\n'.join([
            'namespace outer::inner {',
            'template <typename T>',
            'class SCOPED_LOCKABLE Widget final : public Base {',
            'public:',
            '    Widget(int a, int b)',
            '        : m_a{a}',
            '        , m_b(b)',
            '        , m_c{1, 2}',
            '    {',
            '        if (m_a > 0) m_b = 1;',
            '    }',
            '    static void SetFlag(int& x) noexcept { Helper(x); }',
            '    bool Check(',
            '        int a,',
            '        int b,',
            '        int c',
            '    ) const override EXCLUSIVE_LOCKS_REQUIRED(!m_mutex)',
            '    {',
            '        if (a < b) return true;',
            '        return false;',
            '    }',
            '    ~Widget() UNLOCK_FUNCTION() {',
            '        if (m_a) Reset();',
            '    }',
            '};',
            'class Other {',
            'public:',
            '    bool Check(int a) const {',
            '        if (a == 0) return true;',
            '        return false;',
            '    }',
            '    void Caller() {',
            '        Widget w(1, 2);',
            '        if (w.Check(1, 2, 3)) { SetFlag(a); }',
            '    }',
            '};',
            '}',
            'template <typename T>',
            'auto outer::inner::Widget<T>::OutOfLine(',
            '    int x,',
            '    int y',
            ') const noexcept -> bool',
            '{',
            '    if (x == y) return true;',
            '    return false;',
            '}',
        ]) + '\n'
        scoped = {
            'outer::inner::Widget::Widget',
            'outer::inner::Widget::SetFlag',
            'outer::inner::Widget::Check',
            'outer::inner::Widget::~Widget',
            'outer::inner::Widget::OutOfLine',
        }
        ranges = mutate.find_scoped_fn_ranges(src, scoped)
        found = {fn: (s, e) for s, e, fn in ranges}
        self.assertEqual(set(found.keys()), scoped)
        self.assertEqual(found['outer::inner::Widget::Widget'], (9, 11))
        self.assertEqual(found['outer::inner::Widget::SetFlag'], (12, 12))
        self.assertEqual(found['outer::inner::Widget::Check'], (18, 21))
        self.assertEqual(found['outer::inner::Widget::~Widget'], (22, 24))
        self.assertEqual(found['outer::inner::Widget::OutOfLine'], (43, 46))
        self.assertEqual(len(ranges), 5)

    def test_find_scoped_fn_ranges_long_ctor_initializer_list(self):
        init_lines = [f'    m_{k}({k}),' for k in range(18)]
        src = '\n'.join([
            'LongCtor::LongCtor(int v) :',
            *init_lines,
            '    m_last{v}',
            '{',
            '    if (v > 0) m_0 = 1;',
            '}',
        ]) + '\n'
        ranges = mutate.find_scoped_fn_ranges(src, {'LongCtor::LongCtor'})
        self.assertEqual(ranges, [(21, 23, 'LongCtor::LongCtor')])

    def test_operators_and_syntax_validity(self):
        src = '\n'.join([
            '#include <algorithm>',
            '#include <cstddef>',
            '#include <optional>',
            '#include <vector>',
            'constexpr int SCRIPT_VERIFY_P2SH = 1;',
            'constexpr int SCRIPT_ERR_BAD = 2;',
            'bool set_error(int* s, int e) { *s = e; return false; }',
            'bool set_success(int* s) { *s = 0; return true; }',
            'struct Peer { bool fDisconnect = false; };',
            'std::optional<int> maybe_get(int x) { if (x > 0) return x; return std::nullopt; }',
            'template <bool B>',
            'bool Demo(Peer& p, int flags, int* serror, int a, int b, bool flag, const std::vector<int>& v) {',
            '    if constexpr (B) { return true; }',
            '    if ((flags & SCRIPT_VERIFY_P2SH) != 0) {',
            '        return set_error(serror, SCRIPT_ERR_BAD);',
            '    }',
            '    if (a < std::min(b, static_cast<int>(v.size()))) {',
            '        return false;',
            '    }',
            '    if (a == 0 && b != 1) {',
            '        return true;',
            '    }',
            '    if (flag) {',
            '        p.fDisconnect = true;',
            '    }',
            '    if (!v.empty()) {',
            '        bool ok = false;',
            '        int cap = a + 1;',
            '        if (auto val = maybe_get(cap)) {',
            '            ok = true;',
            '        }',
            '        if (auto val2{maybe_get(cap)}; !val2) {',
            '            return ok;',
            '        }',
            '        int chosen = flag ? a : b;',
            '        return chosen > 0;',
            '    }',
            '    while (a > 0) {',
            '        a -= 1;',
            '    }',
            '    return false;',
            '}',
        ]) + '\n'
        muts, cov = self._extract_from_cpp(src, {'Demo'})
        cats = {m['cat'] for m in muts}
        self.assertTrue({'flag', 'ret', 'logic', 'rel', 'cond_neg', 'bool_val', 'punish', 'arith_bound'}.issubset(cats))

        for m in muts:
            self.assertNotIn('if constexpr', m['mut'])
            self.assertNotIn('if (!(auto ', m['mut'])
            self.assertNotIn('static_cast<=', m['mut'])
            self.assertNotIn('vector<=', m['mut'])
            self.assertNotIn('std::min<=', m['mut'])

        decl_muts = [m for m in muts if 'maybe_get(cap)' in m['orig']]
        self.assertEqual(len(decl_muts), 2)
        self.assertIn('; false)', decl_muts[0]['mut'])
        self.assertIn('; val2)', decl_muts[1]['mut'])

        self.assertEqual(cov['covered_branches'], cov['total_branches'])
        self.assertEqual(cov['coverage_pct'], 100.0)

        cxx = os.environ.get('CXX', 'clang++')
        if shutil.which(cxx) or os.path.isfile(cxx):
            with tempfile.TemporaryDirectory() as td:
                for i, m in enumerate(muts):
                    lines = src.splitlines()
                    lines[m['line'] - 1] = m['new_line']
                    lines.append('template bool Demo<true>(Peer&, int, int*, int, int, bool, const std::vector<int>&);')
                    lines.append('template bool Demo<false>(Peer&, int, int*, int, int, bool, const std::vector<int>&);')
                    fp = Path(td) / f'm_{i}.cpp'
                    fp.write_text('\n'.join(lines) + '\n', encoding='utf-8')
                    r = subprocess.run(
                        [cxx, '-std=c++20', '-fsyntax-only', str(fp)],
                        stdout=subprocess.PIPE,
                        stderr=subprocess.PIPE,
                        text=True,
                    )
                    self.assertEqual(r.returncode, 0, f'mutant failed syntax check: {m}\n{r.stderr}')

    def test_no_string_or_log_mutations(self):
        src = '\n'.join([
            'void LogAndStr(bool ok) {',
            '    LogDebug("msg %s < %s && %s", ok ? "a" : "b", "x", "y");',
            '    const char* s = "a == b && c < d; x = true;";',
            '    if (ok) return;',
            '}',
        ]) + '\n'
        muts, cov = self._extract_from_cpp(src, {'LogAndStr'})
        self.assertEqual(len(muts), 1)
        self.assertEqual(muts[0]['cat'], 'cond_neg')
        self.assertEqual(muts[0]['line'], 4)
        self.assertEqual(cov['covered_branches'], 1)
        self.assertEqual(cov['total_branches'], 1)

    def test_parse_scope_linked_and_proved(self):
        with tempfile.TemporaryDirectory() as td:
            sp = Path(td) / 'scope'
            sp.write_text(
                'linked a.cpp Foo::Bar\n'
                'proved b.cpp Qux\n'
                'checked d.cpp Ignored\n',
                encoding='utf-8',
            )
            parsed = mutate.parse_scope(str(sp))
            self.assertEqual(parsed, {'a.cpp': {'Foo::Bar'}, 'b.cpp': {'Qux'}})

    def test_sample_mutants_cap_stratification_and_determinism(self):
        mutants = []
        idx = 0
        for rel_file in ('b.cpp', 'a.cpp'):
            for cat in ('rel', 'cond_neg', 'bool_val'):
                for k in range(5):
                    idx += 1
                    mutants.append({
                        'file': rel_file,
                        'line': k + 1,
                        'fn': 'Fn',
                        'cat': cat,
                        'orig': f'o{idx}',
                        'mut': f'm{idx}',
                        'new_line': f'm{idx}',
                    })
        s1 = mutate.sample_mutants(mutants, 12)
        s2 = mutate.sample_mutants(mutants, 12)
        self.assertEqual(len(s1), 12)
        self.assertEqual(s1, s2)
        buckets = {}
        for m in s1:
            k = (m['file'], m['cat'])
            buckets[k] = buckets.get(k, 0) + 1
        self.assertEqual(len(buckets), 6)
        for v in buckets.values():
            self.assertEqual(v, 2)
        self.assertEqual(mutate.sample_mutants(mutants, 0), mutants)
        self.assertEqual(mutate.sample_mutants(mutants, 100), mutants)

    def test_compute_operator_telemetry(self):
        results = [
            (0, {'cat': 'rel'}, 'KILLED', 'D_in:mismatches=1'),
            (1, {'cat': 'rel'}, 'KILLED', 'D_in:timeout'),
            (2, {'cat': 'rel'}, 'SURVIVED', ''),
            (3, {'cat': 'rel'}, 'BUILD_ERR', ''),
            (4, {'cat': 'cond_neg'}, 'KILLED', 'o2:MISMATCH'),
            (5, {'cat': 'cond_neg'}, 'SURVIVED', ''),
            (6, {'cat': 'bool_val'}, 'TIMEOUT', 'timeout'),
            (7, {'cat': 'rel'}, 'NOT_LINKED', ''),
        ]
        tel = mutate.compute_operator_telemetry(results)
        self.assertEqual(list(tel.keys()), ['bool_val', 'cond_neg', 'rel'])
        self.assertEqual(tel['rel'], {
            'total': 5,
            'killed': 2,
            'survived': 1,
            'build_fail': 1,
            'timeout': 1,
            'not_linked': 1,
            'kill_rate': 66.7,
            'equiv_or_survivor_rate': 33.3,
        })
        self.assertEqual(tel['cond_neg'], {
            'total': 2,
            'killed': 1,
            'survived': 1,
            'build_fail': 0,
            'timeout': 0,
            'not_linked': 0,
            'kill_rate': 50.0,
            'equiv_or_survivor_rate': 50.0,
        })
        self.assertEqual(tel['bool_val'], {
            'total': 1,
            'killed': 1,
            'survived': 0,
            'build_fail': 0,
            'timeout': 1,
            'not_linked': 0,
            'kill_rate': 100.0,
            'equiv_or_survivor_rate': 0.0,
        })

    def test_bitcoin_core_key_functions_branch_coverage(self):
        core = os.environ.get('BITCOIN_CORE', str(ROOT.parent / 'bitcoin'))
        core_src = os.environ.get('BITCOIN_SRC', os.path.join(core, 'src'))
        net_proc = os.path.join(core_src, 'net_processing.cpp')
        if not os.path.isfile(net_proc):
            self.skipTest('BITCOIN_SRC net_processing.cpp not available')
        target_fns = {
            'PeerManagerImpl::ProcessGetData',
            'PeerManagerImpl::FindTxForGetData',
            'PeerManagerImpl::PushNodeVersion',
            'PeerManagerImpl::InitializeNode',
            'PeerManagerImpl::ProcessBlock',
        }
        muts = mutate.extract_mutants_for_file('net_processing.cpp', net_proc, target_fns)
        cov = mutate.compute_extraction_branch_coverage('net_processing.cpp', net_proc, target_fns, muts)
        self.assertGreaterEqual(cov['coverage_pct'], 90.0)
        for fn in target_fns:
            self.assertIn(fn, cov['by_fn'], f'missing function {fn} in coverage')
            fn_cov = cov['by_fn'][fn]
            self.assertGreater(fn_cov['total'], 0, f'expected branches in {fn}')
            self.assertGreaterEqual(fn_cov['coverage_pct'], 90.0, f'{fn} coverage < 90%: {fn_cov}')

    def test_extract_only_cli_smoke(self):
        core = os.environ.get('BITCOIN_CORE', str(ROOT.parent / 'bitcoin'))
        core_src = os.environ.get('BITCOIN_SRC', os.path.join(core, 'src'))
        if not os.path.isfile(os.path.join(core_src, 'net_processing.cpp')):
            self.skipTest('BITCOIN_SRC not available')
        with tempfile.TemporaryDirectory() as td:
            out_json = Path(td) / 'handshake.json'
            env = os.environ.copy()
            env['BITCOIN_SRC'] = core_src
            r = subprocess.run(
                [sys.executable, str(TOOLS_DIR / 'mutate.py'), 'handshake', '--extract-only', '--json', str(out_json)],
                env=env,
                stdout=subprocess.PIPE,
                stderr=subprocess.PIPE,
                text=True,
                check=True,
            )
            self.assertIn('model=handshake', r.stdout)
            self.assertIn('branch_cov=', r.stdout)
            data = json.loads(out_json.read_text(encoding='utf-8'))
            self.assertEqual(data['model'], 'handshake')
            self.assertGreaterEqual(data['candidates'], 7)
            self.assertGreaterEqual(data['scoped_branch_coverage']['coverage_pct'], 90.0)
            self.assertIn('cond_neg', data['by_operator'])

            r2 = subprocess.run(
                [sys.executable, str(TOOLS_DIR / 'mutate.py'), 'handshake', '--extract-only', '--json', '-'],
                env=env,
                stdout=subprocess.PIPE,
                stderr=subprocess.PIPE,
                text=True,
                check=True,
            )
            data2 = json.loads(r2.stdout)
            self.assertEqual(data2['candidates'], data['candidates'])

    def _init_git_repo(self, repo_dir):
        subprocess.run(
            ['git', 'init', '-q', '-b', 'main', str(repo_dir)],
            check=True,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
        )
        subprocess.run(['git', '-C', str(repo_dir), 'config', 'user.name', 'test'], check=True)
        subprocess.run(['git', '-C', str(repo_dir), 'config', 'user.email', 'test@example.com'], check=True)
        subprocess.run(['git', '-C', str(repo_dir), 'config', 'commit.gpgsign', 'false'], check=True)

    def _git_commit_all(self, repo_dir, msg):
        subprocess.run(['git', '-C', str(repo_dir), 'add', '-A'], check=True)
        subprocess.run(
            ['git', '-C', str(repo_dir), 'commit', '-q', '-m', msg],
            check=True,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
        )

    def test_affected_symbol_and_file_filtering(self):
        with tempfile.TemporaryDirectory() as td:
            td_path = Path(td)
            fake_root = td_path / 'spec_root'
            alpha_dir = fake_root / 'models' / 'alpha'
            beta_dir = fake_root / 'models' / 'beta'
            (alpha_dir / 'link').mkdir(parents=True)
            (beta_dir / 'link').mkdir(parents=True)
            (alpha_dir / 'link' / 'fuzz_tlac_build.sh').write_text('#!/usr/bin/env bash\n', encoding='utf-8')
            (beta_dir / 'link' / 'fuzz_tlac_build.sh').write_text('#!/usr/bin/env bash\n', encoding='utf-8')
            (alpha_dir / 'scope').write_text(
                'linked foo.cpp Foo::Touched Foo::Untouched\n'
                'linked bar.cpp Bar::Untouched\n',
                encoding='utf-8',
            )
            (beta_dir / 'scope').write_text(
                'linked bar.cpp Bar::Untouched\n',
                encoding='utf-8',
            )

            core_dir = td_path / 'core'
            src_dir = core_dir / 'src'
            src_dir.mkdir(parents=True)
            self._init_git_repo(core_dir)

            foo_v1 = '\n'.join([
                'struct Foo {',
                '    bool Touched(int x);',
                '    bool Untouched(int x);',
                '    bool Unscoped(int x);',
                '};',
                'bool Foo::Touched(int x) {',
                '    if (x > 0) return true;',
                '    return false;',
                '}',
                'bool Foo::Untouched(int x) {',
                '    if (x < 0) return true;',
                '    return false;',
                '}',
                'bool Foo::Unscoped(int x) {',
                '    if (x == 0) return true;',
                '    return false;',
                '}',
            ]) + '\n'
            bar_v1 = '\n'.join([
                'struct Bar { bool Untouched(int y); };',
                'bool Bar::Untouched(int y) {',
                '    if (y > 1) return true;',
                '    return false;',
                '}',
            ]) + '\n'
            (src_dir / 'foo.cpp').write_text(foo_v1, encoding='utf-8')
            (src_dir / 'bar.cpp').write_text(bar_v1, encoding='utf-8')
            self._git_commit_all(core_dir, 'init')

            foo_v2 = foo_v1.replace('if (x > 0) return true;', 'if (x > 1) return true;').replace(
                'if (x == 0) return true;', 'if (x == 2) return true;',
            )
            (src_dir / 'foo.cpp').write_text(foo_v2, encoding='utf-8')
            self._git_commit_all(core_dir, 'touch Foo::Touched and Foo::Unscoped')

            _, _, _, full_alpha_muts, _ = mutate.extract_model_mutants(str(fake_root), str(src_dir), 'models/alpha')
            full_fns = {m['fn'] for m in full_alpha_muts}
            self.assertEqual(full_fns, {'Foo::Touched', 'Foo::Untouched', 'Bar::Untouched'})

            for rng in ('HEAD~1..HEAD', 'HEAD'):
                res = mutate.resolve_affected_mutations(str(fake_root), str(core_dir), str(src_dir), rng)
                self.assertEqual(len(res['plan']), 1)
                item = res['plan'][0]
                self.assertEqual(item['model'], 'alpha')
                self.assertEqual(item['target'], 'models/alpha')
                self.assertEqual(item['touched_scope'], {'foo.cpp': ['Foo::Touched']})
                self.assertGreater(len(item['mutants']), 0)
                for m in item['mutants']:
                    self.assertEqual(m['file'], 'foo.cpp')
                    self.assertEqual(m['fn'], 'Foo::Touched')

            cli_core = td_path / 'cli_core'
            cli_src = cli_core / 'src'
            cli_src.mkdir(parents=True)
            self._init_git_repo(cli_core)
            np_v1 = '\n'.join([
                'struct PeerManagerImpl {',
                '    void ProcessPackageResult(int a);',
                '    void ActiveTipChange(int b);',
                '};',
                'void PeerManagerImpl::ProcessPackageResult(int a) {',
                '    if (a > 0) return;',
                '}',
                'void PeerManagerImpl::ActiveTipChange(int b) {',
                '    if (b < 0) return;',
                '}',
            ]) + '\n'
            (cli_src / 'net_processing.cpp').write_text(np_v1, encoding='utf-8')
            self._git_commit_all(cli_core, 'init')
            (cli_src / 'net_processing.cpp').write_text(
                np_v1.replace('if (a > 0) return;', 'if (a > 1) return;'),
                encoding='utf-8',
            )
            self._git_commit_all(cli_core, 'touch ProcessPackageResult')

            r = subprocess.run(
                [
                    sys.executable, '-I', str(TOOLS_DIR / 'mutate.py'),
                    '--affected', 'HEAD~1..HEAD',
                    '--core-repo', str(cli_core),
                    '--extract-only',
                    '--json', '-',
                ],
                stdout=subprocess.PIPE,
                stderr=subprocess.PIPE,
                text=True,
                check=True,
            )
            data = json.loads(r.stdout)
            self.assertEqual(data['totals']['model_count'], 3)
            self.assertEqual([m['model'] for m in data['models']], ['pinning', 'pkgrelay', 'reorgtxrelay'])
            for entry in data['models']:
                self.assertEqual(
                    entry['touched_scope'],
                    {'net_processing.cpp': ['PeerManagerImpl::ProcessPackageResult']},
                )
                self.assertGreater(len(entry['mutants']), 0)
                for m in entry['mutants']:
                    self.assertEqual(m['file'], 'net_processing.cpp')
                    self.assertEqual(m['fn'], 'PeerManagerImpl::ProcessPackageResult')

    def test_affected_empty_range_and_non_scoped_commit(self):
        with tempfile.TemporaryDirectory() as td:
            core_dir = Path(td) / 'core'
            (core_dir / 'src').mkdir(parents=True)
            (core_dir / 'doc').mkdir(parents=True)
            self._init_git_repo(core_dir)
            (core_dir / 'doc' / 'notes.md').write_text('v1\n', encoding='utf-8')
            self._git_commit_all(core_dir, 'init doc')
            (core_dir / 'doc' / 'notes.md').write_text('v2\n', encoding='utf-8')
            self._git_commit_all(core_dir, 'update doc only')

            r_empty_extract = subprocess.run(
                [
                    sys.executable, '-I', str(TOOLS_DIR / 'mutate.py'),
                    '--affected', 'HEAD..HEAD',
                    '--core-repo', str(core_dir),
                    '--extract-only',
                ],
                stdout=subprocess.PIPE,
                stderr=subprocess.PIPE,
                text=True,
            )
            self.assertEqual(r_empty_extract.returncode, 0, r_empty_extract.stderr)
            self.assertIn('0 affected models / 0 mutants', r_empty_extract.stdout)

            r_empty_run = subprocess.run(
                [
                    sys.executable, '-I', str(TOOLS_DIR / 'mutate.py'),
                    '--affected', 'HEAD..HEAD',
                    '--core-repo', str(core_dir),
                    '--json', str(core_dir / 'mutate.json'),
                ],
                stdout=subprocess.PIPE,
                stderr=subprocess.PIPE,
                text=True,
            )
            self.assertEqual(r_empty_run.returncode, 0, r_empty_run.stderr)
            self.assertIn('0 affected models / 0 mutants', r_empty_run.stdout)

            r_doc_json = subprocess.run(
                [
                    sys.executable, '-I', str(TOOLS_DIR / 'mutate.py'),
                    '--affected', 'HEAD~1..HEAD',
                    '--core-repo', str(core_dir),
                    '--extract-only',
                    '--json', '-',
                ],
                stdout=subprocess.PIPE,
                stderr=subprocess.PIPE,
                text=True,
            )
            self.assertEqual(r_doc_json.returncode, 0, r_doc_json.stderr)
            payload = json.loads(r_doc_json.stdout)
            self.assertEqual(payload['models'], [])
            self.assertEqual(payload['totals']['model_count'], 0)
            self.assertEqual(payload['totals']['candidates'], 0)

    def test_affected_real_core_commit_smoke(self):
        core = os.environ.get('BITCOIN_CORE', str(ROOT.parent / 'bitcoin'))
        if not os.path.isdir(os.path.join(core, '.git')) and not os.path.isfile(os.path.join(core, '.git')):
            self.skipTest('BITCOIN_CORE git repo not available')
        if not os.path.isfile(os.path.join(core, 'src', 'net_processing.cpp')):
            self.skipTest('BITCOIN_CORE src/net_processing.cpp not available')

        preferred = '744f2773ca'
        p_check = subprocess.run(
            ['git', '-C', core, 'rev-parse', '--verify', '--quiet', f'{preferred}^{{commit}}'],
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
        )
        if p_check.returncode == 0:
            rev = preferred
        else:
            p_log = subprocess.run(
                ['git', '-C', core, 'log', '-n', '1', '--format=%H', '--', 'src/net_processing.cpp'],
                stdout=subprocess.PIPE,
                stderr=subprocess.PIPE,
                text=True,
                check=True,
            )
            rev = p_log.stdout.strip()
            if not rev:
                self.skipTest('no net_processing.cpp commit found')

        git_range = f'{rev}~1..{rev}'
        r_text = subprocess.run(
            [
                sys.executable, '-I', str(TOOLS_DIR / 'mutate.py'),
                '--affected', git_range,
                '--core-repo', core,
                '--extract-only',
            ],
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
            check=True,
        )
        self.assertIn(f'affected={git_range}', r_text.stdout)

        r_json = subprocess.run(
            [
                sys.executable, '-I', str(TOOLS_DIR / 'mutate.py'),
                '--affected', git_range,
                '--core-repo', core,
                '--extract-only',
                '--json', '-',
            ],
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
            check=True,
        )
        data = json.loads(r_json.stdout)
        self.assertEqual(data['range'], git_range)
        self.assertEqual(data['resolved_range'], git_range)

        r_single = subprocess.run(
            [
                sys.executable, '-I', str(TOOLS_DIR / 'mutate.py'),
                '--affected', rev,
                '--core-repo', core,
                '--extract-only',
                '--json', '-',
            ],
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
            check=True,
        )
        data_single = json.loads(r_single.stdout)
        self.assertEqual(data_single['resolved_range'], f'{rev}^..{rev}')
        self.assertEqual(data_single['totals'], data['totals'])

        if rev == preferred:
            by_model = {m['model']: m for m in data['models']}
            self.assertIn('pkgrelay', by_model)
            self.assertIn('txdownload', by_model)
            self.assertEqual(
                by_model['pkgrelay']['touched_scope'],
                {
                    'net_processing.cpp': ['PeerManagerImpl::ProcessPackageResult'],
                    'node/txdownloadman_impl.cpp': ['TxDownloadManagerImpl::MempoolRejectedTx'],
                },
            )
            self.assertEqual(
                by_model['txdownload']['touched_scope'],
                {'node/txdownloadman_impl.cpp': ['TxDownloadManagerImpl::MempoolRejectedTx']},
            )
            for m in by_model['pkgrelay']['mutants']:
                self.assertIn(m['fn'], {'PeerManagerImpl::ProcessPackageResult', 'TxDownloadManagerImpl::MempoolRejectedTx'})
            for m in by_model['txdownload']['mutants']:
                self.assertEqual(m['fn'], 'TxDownloadManagerImpl::MempoolRejectedTx')
            _, _, _, full_txdl, _ = mutate.extract_model_mutants(str(ROOT), os.path.join(core, 'src'), 'txdownload')
            self.assertLess(by_model['txdownload']['candidates'], len(full_txdl))

    def test_affected_diff_maps_hunks_at_range_end(self):
        with tempfile.TemporaryDirectory() as td:
            core = Path(td) / 'core'
            (core / 'src').mkdir(parents=True)
            src = core / 'src' / 'a.cpp'
            genv = dict(os.environ, GIT_AUTHOR_NAME='t', GIT_AUTHOR_EMAIL='t@t', GIT_COMMITTER_NAME='t', GIT_COMMITTER_EMAIL='t@t')

            def git(*args):
                return subprocess.run(['git', '-C', str(core), *args], env=genv, check=True, capture_output=True, text=True).stdout.strip()

            git('init', '-q')
            body = ['int f(int x) {', '    return x + 1;', '}', '', 'int g(int x) {', '    return x * 2;', '}', '']
            src.write_text('\n'.join(body), encoding='utf-8')
            git('add', '-A')
            git('commit', '-q', '-m', 'one')
            body[5] = '    return x * 3;'
            src.write_text('\n'.join(body), encoding='utf-8')
            git('commit', '-q', '-am', 'two')
            rev = git('rev-parse', 'HEAD')
            pad = ['int h(int x) {'] + ['    x += 1;'] * 10 + ['    return x;', '}', '']
            src.write_text('\n'.join(pad + body), encoding='utf-8')
            git('commit', '-q', '-am', 'three')
            dg = mutate._load_dep_graph()
            _, queries = mutate.run_core_diff_at_range(dg, str(core), f'{rev}~1..{rev}')
            self.assertEqual(queries, ['a.cpp:g'])

    def test_header_dependents_skip_core_scan_when_harness_includes(self):
        with tempfile.TemporaryDirectory() as td:
            core = Path(td) / 'src'
            core.mkdir()
            (core / 'lib.h').write_text('inline int f() { return 1; }\n', encoding='utf-8')
            (core / 'other.cpp').write_text('#include <lib.h>\nint g() { return f(); }\n', encoding='utf-8')
            mdir = Path(td) / 'model'
            (mdir / 'link').mkdir(parents=True)
            (mdir / 'link' / 'fuzz_tlac.cpp').write_text('#include <lib.h>\n', encoding='utf-8')
            self.assertEqual(mutate.discover_header_dependents('lib.h', str(core), model_dir=str(mdir)), [])
            (mdir / 'link' / 'fuzz_tlac.cpp').write_text('int main() { return 0; }\n', encoding='utf-8')
            self.assertEqual(mutate.discover_header_dependents('lib.h', str(core), model_dir=str(mdir)), ['other.cpp'])

    def test_write_mutated_file_no_resource_warning(self):
        with tempfile.TemporaryDirectory() as td:
            src = Path(td) / 'orig.cpp'
            dst = Path(td) / 'sub' / 'mut.cpp'
            src.write_text('int f(int x) {\n    if (x > 0) return 1;\n    return 0;\n}\n', encoding='utf-8')
            mut = {'line': 2, 'new_line': '    if (x >= 0) return 1;'}
            with warnings.catch_warnings(record=True) as caught:
                warnings.simplefilter('always', ResourceWarning)
                mutate.write_mutated_file(str(src), str(dst), mut)
            res_warns = [w for w in caught if issubclass(w.category, ResourceWarning)]
            self.assertEqual(res_warns, [])
            self.assertEqual(
                dst.read_text(encoding='utf-8').splitlines()[1],
                '    if (x >= 0) return 1;',
            )

    def test_runtime_rpath_ldflags_orders_nix_before_runtime_dirs(self):
        with (
            mock.patch.object(mutate, 'detect_nix_rpaths', return_value=['/nix/glibc/lib', '/nix/gcc/lib']),
            mock.patch.object(mutate, 'detect_runtime_lib_dirs', return_value=['/nix/gcc/lib', '/nix/capnp/lib', '/usr/lib/x86_64-linux-gnu']),
        ):
            flags = mutate.runtime_rpath_ldflags('/fake/build', '/nix/clang++', '-L/custom')
            self.assertEqual(
                flags,
                '-L/custom -Wl,--disable-new-dtags -Wl,-rpath,/nix/glibc/lib -Wl,-rpath,/nix/gcc/lib -Wl,-rpath,/nix/capnp/lib -Wl,-rpath,/usr/lib/x86_64-linux-gnu',
            )
            dedup = mutate.runtime_rpath_ldflags('/fake/build', '/nix/clang++', '-Wl,--disable-new-dtags -Wl,-rpath,/nix/glibc/lib')
            self.assertEqual(dedup.count('-Wl,--disable-new-dtags'), 1)
            self.assertEqual(dedup.count('-Wl,-rpath,/nix/glibc/lib'), 1)

    def test_prepare_and_run_fuzz_tlac_uses_ldflags_and_isolated_tmpdir(self):
        with tempfile.TemporaryDirectory() as td:
            td_path = Path(td)
            fake_root = td_path / 'repo'
            core_src = td_path / 'core' / 'src'
            core_build = td_path / 'core' / 'build'
            work_dir = td_path / 'work'
            (fake_root / 'models' / 'demo' / 'link').mkdir(parents=True)
            (fake_root / 'tools').mkdir(parents=True)
            (fake_root / 'models' / 'demo' / 'link' / 'configs.txt').write_text('K_one link match\n', encoding='utf-8')
            core_src.mkdir(parents=True)
            core_build.mkdir(parents=True)
            work_dir.mkdir(parents=True)
            (core_src / 'demo.cpp').write_text('int f(int x) {\n    if (x > 0) return 1;\n    return 0;\n}\n', encoding='utf-8')

            recorded = []

            def fake_run_killpg(cmd, env=None, text=False, timeout=None, check=False):
                recorded.append((list(cmd), dict(env or {})))
                if (env or {}).get('FUZZ_TLAC_BUILD_ONLY') == '1':
                    mbin = Path((env or {})['TLAC_FUZZ_OUT']) / 'demo_bin'
                    mbin.parent.mkdir(parents=True, exist_ok=True)
                    mbin.write_text('#!/bin/sh\nexit 0\n', encoding='utf-8')
                    return subprocess.CompletedProcess(cmd, 0, str(mbin) + '\n', '')
                if 'CORE_TREE' not in (env or {}):
                    return subprocess.CompletedProcess(cmd, 0, 'tlac-bfs-link: behaviours=3 mismatches=0\n', '')
                return subprocess.CompletedProcess(cmd, 1, 'tlac-bfs-link: behaviours=1 mismatches=1\n', '')

            with (
                mock.patch.object(mutate, 'runtime_rpath_ldflags', return_value='-Wl,--disable-new-dtags -Wl,-rpath,/fake/lib'),
                mock.patch.object(mutate, 'run_killpg', side_effect=fake_run_killpg),
            ):
                ref = mutate.prepare_fuzz_tlac_reference(
                    'demo', str(fake_root), str(core_src), str(core_build), str(work_dir), ['K_one'], jobs=1,
                    progress_stream=io.StringIO(),
                )
                self.assertEqual(ref['ldflags'], '-Wl,--disable-new-dtags -Wl,-rpath,/fake/lib')
                self.assertNotIn('cxx_wrap', ref)
                self.assertFalse((work_dir / 'cxx_wrap').exists())
                self.assertEqual(recorded[0][1]['LDFLAGS'], ref['ldflags'])
                self.assertEqual(recorded[0][1]['TLAC_FUZZ_OUT'], str(work_dir / 'ref'))
                self.assertEqual(recorded[0][1]['CCACHE_NOHASHDIR'], '1')
                self.assertFalse(recorded[0][1].get('CXX', '').endswith('cxx-wrap'))
                self.assertTrue(recorded[0][1]['TMPDIR'].startswith(str(work_dir)))

                mut = {
                    'file': 'demo.cpp',
                    'line': 2,
                    'fn': 'f',
                    'cat': 'rel',
                    'orig': 'if (x > 0) return 1;',
                    'mut': 'if (x >= 0) return 1;',
                    'new_line': '    if (x >= 0) return 1;',
                }
                res = mutate.run_fuzz_tlac_mutant(
                    'demo', 0, mut, str(fake_root), str(core_src), str(core_build), str(work_dir), ref,
                )
                self.assertEqual(res[2], 'KILLED')
                self.assertEqual(res[3], 'K_one:mismatches=1')
                self.assertEqual(recorded[2][1]['LDFLAGS'], ref['ldflags'])
                self.assertEqual(recorded[2][1]['CORE_TREE'], str(work_dir / 'm_0000' / 'tree'))
                self.assertEqual(recorded[2][1]['TLAC_FUZZ_OUT'], str(work_dir / 'm_0000'))
                self.assertEqual(recorded[2][1]['TLAC_FUZZ_EXTRA_SRCS'], 'demo.cpp')
                self.assertFalse(recorded[2][1].get('CXX', '').endswith('cxx-wrap'))
                self.assertTrue(recorded[2][1]['TMPDIR'].startswith(str(work_dir / 'm_0000')))
                self.assertEqual(recorded[3][1]['TMPDIR'], recorded[2][1]['TMPDIR'])

    def test_multi_model_parallel_deterministic_order_and_continue_on_error(self):
        with tempfile.TemporaryDirectory() as td:
            td_path = Path(td)
            json_multi = td_path / 'multi.json'
            json_err = td_path / 'err.json'
            json_single = td_path / 'single.json'

            sample_muts = {
                'banman': [{
                    'file': 'banman.cpp', 'line': 10, 'fn': 'BanMan::Ban', 'cat': 'rel',
                    'orig': 'if (a > 0)', 'mut': 'if (a >= 0)', 'new_line': 'if (a >= 0)',
                }],
                'headerssync': [{
                    'file': 'headerssync.cpp', 'line': 20, 'fn': 'HeadersSyncState::ProcessNextHeaders', 'cat': 'cond_neg',
                    'orig': 'if (ok)', 'mut': 'if (!(ok))', 'new_line': 'if (!(ok))',
                }],
            }
            seen_jobs = {}

            def fake_extract(root, core_src, model, **kwargs):
                if model not in sample_muts:
                    raise ValueError(f'unsupported model for mutation testing: {model}')
                mdir = os.path.join(root, 'components', model)
                bcov = {'total_branches': 1, 'covered_branches': 1, 'coverage_pct': 100.0, 'by_file': {}}
                return ('fuzz_tlac', model, mdir, list(sample_muts[model]), bcov)

            def fake_exec(model_label, backend, target_model, root, core_src, core_build, muts, args, cfg_list, **kwargs):
                seen_jobs[model_label] = kwargs.get('jobs', args.jobs)
                if model_label == 'banman':
                    time.sleep(0.05)
                    return ([(0, muts[0], 'KILLED', 'K_basic:mismatches=1')], 0.1, None)
                return ([(0, muts[0], 'SURVIVED', '')], 0.1, None)

            with (
                mock.patch.object(mutate, 'extract_model_mutants', side_effect=fake_extract),
                mock.patch.object(mutate, '_execute_model_mutants', side_effect=fake_exec),
                redirect_stdout(io.StringIO()),
            ):
                mutate.main(['banman', 'headerssync', '--limit', '4', '--jobs', '6', '--json', str(json_multi)])
                data = json.loads(json_multi.read_text(encoding='utf-8'))
                self.assertEqual([m['model'] for m in data['models']], ['banman', 'headerssync'])
                self.assertEqual(data['errors'], [])
                self.assertEqual(data['totals']['model_count'], 2)
                self.assertEqual(data['totals']['killed'], 1)
                self.assertEqual(data['totals']['survived'], 1)
                self.assertEqual(seen_jobs['banman'], 3)
                self.assertEqual(seen_jobs['headerssync'], 3)

                mutate.main([
                    'banman', 'bogus_model_xyz', 'headerssync',
                    '--continue-on-error', '--jobs', '4', '--json', str(json_err),
                ])
                err_data = json.loads(json_err.read_text(encoding='utf-8'))
                self.assertEqual([m['model'] for m in err_data['models']], ['banman', 'headerssync'])
                self.assertEqual(len(err_data['errors']), 1)
                self.assertEqual(err_data['errors'][0]['model'], 'bogus_model_xyz')

                with self.assertRaises(ValueError):
                    mutate.main(['banman', 'bogus_model_xyz', '--jobs', '2'])

                mutate.main(['banman', '--limit', '4', '--jobs', '2', '--json', str(json_single)])
                sdata = json.loads(json_single.read_text(encoding='utf-8'))
                self.assertEqual(sdata['model'], 'banman')
                self.assertNotIn('models', sdata)
                self.assertEqual(sdata['killed'], 1)

    def test_merge_mutate_json_preserves_other_models(self):
        with tempfile.TemporaryDirectory() as td:
            out_path = os.path.join(td, 'mutate.json')
            rec_a = {
                'model': 'cmpctblock',
                'model_dir': 'components/cmpctblock',
                'backend': 'fuzz_tlac',
                'candidates': 10,
                'selected': 4,
                'killed': 3,
                'survived': 1,
                'build_fail': 0,
                'timeout': 0,
                'valid': 4,
                'mutation_score': 75.0,
                'by_operator': {'cmp': {'total': 4, 'killed': 3, 'survived': 1, 'build_fail': 0, 'timeout': 0}},
                'survivors': [],
            }
            rec_b = dict(rec_a, model='lean/cmpctblock', model_dir='lean/cmpctblock', backend='lean_fuzz', killed=4, survived=0, mutation_score=100.0, by_operator={'cmp': {'total': 4, 'killed': 4, 'survived': 0, 'build_fail': 0, 'timeout': 0}})
            mutate._write_json_output(out_path, rec_a, merge=True)
            mutate._write_json_output(out_path, rec_b, merge=True)
            data = json.loads(Path(out_path).read_text(encoding='utf-8'))
            self.assertEqual([(m['model_dir'], m['backend']) for m in data['models']], [('components/cmpctblock', 'fuzz_tlac'), ('lean/cmpctblock', 'lean_fuzz')])
            self.assertEqual(data['totals']['model_count'], 2)
            self.assertEqual(data['totals']['killed'], 7)
            self.assertEqual(data['totals']['survived'], 1)
            rec_a2 = dict(rec_a, killed=4, survived=0, mutation_score=100.0, by_operator={'cmp': {'total': 4, 'killed': 4, 'survived': 0, 'build_fail': 0, 'timeout': 0}})
            mutate._write_json_output(out_path, rec_a2, merge=True)
            data2 = json.loads(Path(out_path).read_text(encoding='utf-8'))
            self.assertEqual(data2['totals']['model_count'], 2)
            self.assertEqual(data2['totals']['killed'], 8)
            self.assertEqual(data2['totals']['survived'], 0)

    def test_empty_scope_yields_no_mutants(self):
        with tempfile.TemporaryDirectory() as td:
            root = Path(td) / 'repo'
            core_src = Path(td) / 'core' / 'src'
            mdir = root / 'models' / 'demo'
            (mdir / 'link').mkdir(parents=True)
            core_src.mkdir(parents=True)
            (mdir / 'link' / 'fuzz_tlac_build.sh').write_text('#!/usr/bin/env bash\n', encoding='utf-8')
            (mdir / 'scope').write_text('', encoding='utf-8')
            (core_src / 'demo.cpp').write_text('int DemoFn(int x) {\n    if (x > 0) return 1;\n    return 0;\n}\n', encoding='utf-8')
            _, _, _, muts, _ = mutate.extract_model_mutants(str(root), str(core_src), 'demo')
            self.assertEqual(muts, [])

    def test_pow_default_configs_and_t_ref_ordering(self):
        pow_dir = str(ROOT / 'models' / 'pow')
        expected = [
            'retarget_periods_core',
            'retarget_compact_core',
            'mindiff_compact_core',
            'min_difficulty_core',
            'timewarp_testnet4_core',
            'no_retargeting_core',
            'vb_signalling_core',
            'vb_period1_core',
            'vb_always_core',
            'vb_never_core',
            'deploy_status_core',
        ]
        self.assertFalse(hasattr(mutate, 'TLA_MODELS'))
        self.assertFalse(hasattr(mutate, 'MODULE_ORDER'))
        self.assertFalse(hasattr(mutate, 'CONFIG_ORDER'))
        self.assertFalse(hasattr(mutate, 'TLA_MODEL_ALIASES'))
        self.assertFalse(hasattr(mutate, 'tla_model_dir_name'))
        self.assertFalse(hasattr(mutate, 'default_tla_configs'))
        self.assertEqual(mutate.default_configs_from_txt(pow_dir), expected)
        self.assertEqual(mutate.order_tla_configs(expected), expected)
        ordered = mutate.order_tla_configs(
            expected,
            {'vb_never_core': 0.3, 'retarget_periods_core': 5.0, 'vb_always_core': 0.3, 'min_difficulty_core': 1.2},
        )
        self.assertEqual(ordered[:4], ['vb_always_core', 'vb_never_core', 'min_difficulty_core', 'retarget_periods_core'])
        self.assertEqual(ordered[4:], [c for c in expected if c not in ordered[:4]])

    def test_per_row_mutant_timeout_scaling(self):
        self.assertEqual(mutate.tla_row_timeout(-5.0), mutate.TLA_ROW_TIMEOUT_MIN)
        self.assertEqual(mutate.tla_row_timeout(0.0), mutate.TLA_ROW_TIMEOUT_MIN)
        self.assertEqual(mutate.tla_row_timeout(0.2), mutate.TLA_ROW_TIMEOUT_MIN)
        self.assertLess(mutate.tla_row_timeout(0.2), 60)
        self.assertEqual(mutate.tla_row_timeout(1.0), 27)
        self.assertEqual(mutate.tla_row_timeout(5.0), 75)
        self.assertEqual(mutate.tla_row_timeout(25.0), 315)
        self.assertEqual(mutate.tla_row_timeout(40.0), 495)
        self.assertGreater(mutate.tla_row_timeout(25.0), 240)
        self.assertGreater(mutate.tla_row_timeout(40.0), 240)
        self.assertEqual(mutate.tla_row_timeout(100.0), mutate.TLA_ROW_TIMEOUT_MAX)

        self.assertEqual(mutate.lean_replay_row_timeout(None, fallback=120), 120)
        self.assertEqual(mutate.lean_replay_row_timeout(0.2, fallback=60), mutate.LEAN_REPLAY_TIMEOUT_MIN)
        self.assertEqual(mutate.lean_replay_row_timeout(2.0, fallback=60), 35)
        self.assertEqual(mutate.lean_replay_row_timeout(30.0, fallback=60), 315)
        self.assertEqual(mutate.lean_replay_row_timeout(100.0, fallback=60), mutate.LEAN_REPLAY_TIMEOUT_MAX)

        with tempfile.TemporaryDirectory() as td:
            td_path = Path(td)
            fake_root = td_path / 'repo'
            core_src = td_path / 'core' / 'src'
            core_build = td_path / 'core' / 'build'
            work_dir = td_path / 'work'
            (fake_root / 'models' / 'demo' / 'link').mkdir(parents=True)
            (fake_root / 'tools').mkdir(parents=True)
            core_src.mkdir(parents=True)
            core_build.mkdir(parents=True)
            work_dir.mkdir(parents=True)
            (core_src / 'demo.cpp').write_text('int f(int x) {\n    if (x > 0) return 1;\n    return 0;\n}\n', encoding='utf-8')
            seen_timeouts = []

            def fake_run(cmd, env=None, text=False, timeout=None, check=False):
                if (env or {}).get('FUZZ_TLAC_BUILD_ONLY') == '1':
                    mbin = Path((env or {})['TLAC_FUZZ_OUT']) / f'bin_{cmd[-1]}'
                    mbin.parent.mkdir(parents=True, exist_ok=True)
                    mbin.write_text('#!/bin/sh\nexit 0\n', encoding='utf-8')
                    return subprocess.CompletedProcess(cmd, 0, str(mbin) + '\n', '')
                seen_timeouts.append((Path(cmd[0]).name, timeout))
                return subprocess.CompletedProcess(cmd, 0, 'tlac-bfs-link: behaviours=3 mismatches=0\n', '')

            ref = {
                'ref_dir': str(work_dir / 'ref'),
                'tlac_out': str(work_dir / 'ref' / 'tlac_out'),
                'configs': ['slow_row', 'fast_row'],
                't_ref': {'fast_row': 0.2, 'slow_row': 35.0},
                'ldflags': '',
            }
            mut = {
                'file': 'demo.cpp', 'line': 2, 'fn': 'f', 'cat': 'rel',
                'orig': 'if (x > 0) return 1;', 'mut': 'if (x >= 0) return 1;', 'new_line': '    if (x >= 0) return 1;',
            }
            with mock.patch.object(mutate, 'run_killpg', side_effect=fake_run):
                res = mutate.run_fuzz_tlac_mutant(
                    'demo', 0, mut, str(fake_root), str(core_src), str(core_build), str(work_dir), ref,
                )
            self.assertEqual(res[2], 'SURVIVED')
            self.assertEqual(seen_timeouts, [('bin_fast_row', 20), ('bin_slow_row', 435)])

        replay_timeouts = []

        def fake_replay(cmd, env=None, text=False, timeout=None, check=False):
            replay_timeouts.append((env.get('FUZZ_MODE'), timeout))
            return subprocess.CompletedProcess(cmd, 0, '', '')

        lref = {
            'corpus_dir': '/c',
            'mode_corpora': [('fast', '/c/fast'), ('slow', '/c/slow'), ('unmeasured', '/c/unmeasured')],
            'row_replay_secs': {'fast': 0.1, 'slow': 30.0},
        }
        with mock.patch.object(mutate, 'run_killpg', side_effect=fake_replay):
            rc, _, _, _ = mutate.lean_fuzz_replay(lref, '/bin/f', '/w', 60)
        self.assertEqual(rc, 0)
        self.assertEqual(replay_timeouts, [('fast', 20), ('slow', 315), ('unmeasured', 60)])

    def test_link_config_envs_and_allow_truncated(self):
        serve_envs = mutate.link_config_envs_from_txt(str(ROOT / 'models' / 'serve'))
        self.assertEqual(serve_envs.get('mixed_messages'), {})
        self.assertEqual(serve_envs.get('target_peers_getdata'), {})
        self.assertIsNone(mutate.parse_bfs_summary('tlac-bfs-link: behaviours=10 mismatches=0 truncated=1\n'))
        self.assertEqual(
            mutate.parse_bfs_summary('tlac-bfs-link: behaviours=10 mismatches=0 truncated=1\n', allow_truncated=True),
            (10, 0),
        )
        lvl_cfgs = mutate.default_configs_from_txt(str(ROOT / 'models' / 'leveldb'))
        for cfg in ('two_perfile_manfault', 'four_garbage_manfault', 'compact_posix_manfault'):
            self.assertIn(cfg, lvl_cfgs)

        with tempfile.TemporaryDirectory() as td:
            td = Path(td)
            fake_root = td / 'repo'
            demo_dir = fake_root / 'models' / 'demo'
            (demo_dir / 'link').mkdir(parents=True)
            (demo_dir / 'specs').mkdir(parents=True)
            (demo_dir / 'link' / 'configs.txt').write_text(
                'capped_row link match TLAC_BFS_MAX_EDGES=5000 TLAC_BFS_ALLOW_TRUNCATED=1\n'
                'plain_row link match\n',
                encoding='utf-8',
            )
            demo_envs = mutate.link_config_envs_from_txt(str(demo_dir))
            self.assertEqual(
                demo_envs.get('capped_row'),
                {'TLAC_BFS_MAX_EDGES': '5000', 'TLAC_BFS_ALLOW_TRUNCATED': '1'},
            )
            self.assertEqual(demo_envs.get('plain_row'), {})
            core_src = td / 'core' / 'src'
            core_build = td / 'core' / 'build'
            core_src.mkdir(parents=True)
            core_build.mkdir(parents=True)
            (core_src / 'demo.cpp').write_text('int f(int x) {\n    if (x > 0) return 1;\n    return 0;\n}\n', encoding='utf-8')
            work_dir = td / 'work'
            (work_dir / 'ref' / 'tlac_out').mkdir(parents=True)
            seen_envs = []

            def fake_run(cmd, env=None, text=False, timeout=None, check=False):
                if cmd and cmd[0] == 'bash':
                    mbin = work_dir / f'bin_{cmd[-1]}'
                    mbin.write_text('#!/bin/sh\nexit 0\n', encoding='utf-8')
                    return subprocess.CompletedProcess(cmd, 0, str(mbin) + '\n', '')
                seen_envs.append({k: env.get(k) for k in ('TLAC_BFS_MAX_EDGES', 'TLAC_BFS_ALLOW_TRUNCATED')})
                return subprocess.CompletedProcess(cmd, 0, 'tlac-bfs-link: behaviours=4 mismatches=0 truncated=1\n', '')

            ref = {
                'ref_dir': str(work_dir / 'ref'),
                'tlac_out': str(work_dir / 'ref' / 'tlac_out'),
                'configs': ['capped_row'],
                't_ref': {'capped_row': 1.0},
                'ldflags': '',
            }
            mut = {
                'file': 'demo.cpp', 'line': 2, 'fn': 'f', 'cat': 'rel',
                'orig': 'if (x > 0) return 1;', 'mut': 'if (x >= 0) return 1;', 'new_line': '    if (x >= 0) return 1;',
            }
            with mock.patch.object(mutate, 'run_killpg', side_effect=fake_run):
                res = mutate.run_fuzz_tlac_mutant(
                    'demo', 0, mut, str(fake_root), str(core_src), str(core_build), str(work_dir), ref,
                )
            self.assertEqual(res[2], 'SURVIVED')
            self.assertEqual(seen_envs, [{'TLAC_BFS_MAX_EDGES': '5000', 'TLAC_BFS_ALLOW_TRUNCATED': '1'}])

    def test_tla_bfs_jobs_and_ref_bfs_timing(self):
        with mock.patch.dict(os.environ, {}, clear=False):
            os.environ.pop('TLAC_BFS_JOBS', None)
            self.assertEqual(mutate.tla_bfs_jobs(1, nproc=96), 16)
            self.assertEqual(mutate.tla_bfs_jobs(8, nproc=96), 12)
            self.assertEqual(mutate.tla_bfs_jobs(16, nproc=96), 6)
            self.assertEqual(mutate.tla_bfs_jobs(96, nproc=96), 1)
        with mock.patch.dict(os.environ, {'TLAC_BFS_JOBS': '3'}, clear=False):
            self.assertEqual(mutate.tla_bfs_jobs(8, nproc=96), 3)

        with tempfile.TemporaryDirectory() as td:
            td = Path(td)
            fake_root = td / 'repo'
            demo_dir = fake_root / 'models' / 'demo'
            (demo_dir / 'link').mkdir(parents=True)
            (demo_dir / 'specs').mkdir(parents=True)
            (demo_dir / 'link' / 'configs.txt').write_text('row_a link match\nrow_b link match\n', encoding='utf-8')
            core_src = td / 'core' / 'src'
            core_build = td / 'core' / 'build'
            core_src.mkdir(parents=True)
            core_build.mkdir(parents=True)
            work_dir = td / 'work'
            work_dir.mkdir(parents=True)
            ref_bfs_envs = []

            def fake_run(cmd, env=None, text=False, timeout=None, check=False):
                if cmd and cmd[0] == 'bash':
                    self.assertEqual(env.get('FUZZ_TLAC_BUILD_ONLY'), '1')
                    mbin = work_dir / f'ref_{cmd[-1]}'
                    mbin.write_text('#!/bin/sh\nexit 0\n', encoding='utf-8')
                    return subprocess.CompletedProcess(cmd, 0, str(mbin) + '\n', '')
                ref_bfs_envs.append((Path(cmd[0]).name, env.get('TLAC_MODE'), env.get('TLAC_BFS_JOBS')))
                return subprocess.CompletedProcess(cmd, 0, 'tlac-bfs-link: behaviours=5 mismatches=0\n', '')

            with mock.patch.dict(os.environ, {}, clear=False), \
                 mock.patch.object(os, 'cpu_count', return_value=64), \
                 mock.patch.object(mutate, 'run_killpg', side_effect=fake_run):
                os.environ.pop('TLAC_BFS_JOBS', None)
                ref = mutate.prepare_fuzz_tlac_reference(
                    'demo', str(fake_root), str(core_src), str(core_build), str(work_dir), None, jobs=8,
                )
            self.assertEqual(ref['bfs_jobs'], 8)
            self.assertEqual(sorted(ref_bfs_envs), [('ref_row_a', 'bfs', '16'), ('ref_row_b', 'bfs', '16')])

    def test_zero_comments_and_zero_docstrings(self):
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


if __name__ == '__main__':
    unittest.main()

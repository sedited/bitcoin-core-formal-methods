import os
import sys
import tempfile
import unittest

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

import cfgmeta


class ShowsTest(unittest.TestCase):
    def test_phrases(self):
        cases = [
            ({}, 'pass', '', 'pass'),
            ({'fix': 'FixA'}, 'pass', '', 'fix FixA'),
            ({'fix': 'FixA', 'kind': 'fix_violates'}, 'invariant', 'Inv', 'fix FixA fails Inv'),
            ({'witness': 'WNoTried'}, 'invariant', 'WNoTried', 'reach Tried'),
            ({'witness': 'W_Group'}, 'invariant', 'W_Group', 'reach Group'),
            ({'witness': 'WReachedX'}, 'property', 'WReachedX', 'reach X'),
            ({'witness': 'WNoX', 'kind': 'unreachable'}, 'pass', '', 'unreach X'),
            ({'mut': 'bad_tried'}, 'invariant', 'DisjointTables', 'catch bad_tried'),
            ({'mut': 'm', 'witness': 'WNoX'}, 'invariant', 'Other', 'catch m'),
            ({'mut': 'm', 'witness': 'WNoX', 'kind': 'mutant'}, 'invariant', 'WNoX', 'catch m'),
            ({'mut': 'm', 'kind': 'equivalent'}, 'pass', '', 'equiv m'),
            ({}, 'invariant', 'NetWaitBounded', 'bug NetWaitBounded'),
            ({'kind': 'design'}, 'invariant', 'Inv', 'design Inv'),
            ({'kind': 'old_bug'}, 'invariant', 'Inv', 'old bug Inv'),
            ({'witness': 'NoX', 'kind': 'bug'}, 'invariant', 'NoX', 'bug NoX'),
            ({}, 'temporal', '', 'bug liveness'),
            ({'prop': 'Settles'}, 'temporal', '', 'bug Settles'),
            ({}, 'deadlock', '', 'bug deadlock'),
            ({'kind': 'link'}, 'pass', '', 'link'),
            ({'kind': 'link_cal', 'mut': 'x'}, 'pass', '', 'link; cal x'),
            ({'kind': 'cal', 'mut': 'no_tbe'}, 'pass', '', 'cal no_tbe'),
            ({'kind': 'fix_cal', 'mut': 'm', 'fix': 'FixA'}, 'pass', '', 'fixcal FixA'),
            ({'kind': 'fix_cal', 'mut': 'm'}, 'pass', '', 'fixcal m'),
            ({'bound': 'AddrWork'}, 'pass', '', 'bound AddrWork'),
            ({'bound': 'AddrWork', 'fix': 'FixA'}, 'pass', '', 'bound AddrWork fix FixA'),
            ({'bound': 'AddrWork', 'fix': 'FixA', 'kind': 'fix'}, 'pass', '', 'fix FixA'),
            ({'kind': 'link'}, 'skip', '', 'skip'),
            ({}, '', '', 'no expectation'),
            (None, 'pass', '', 'pass'),
        ]
        for d, verdict, name, want in cases:
            self.assertEqual(cfgmeta.shows(d, verdict, name), want, (d, verdict, name))

    def test_happened(self):
        self.assertEqual(cfgmeta.happened('pass'), 'pass')
        self.assertEqual(cfgmeta.happened('invariant', 'Inv'), 'fails Inv')
        self.assertEqual(cfgmeta.happened('temporal'), 'fails liveness')
        self.assertEqual(cfgmeta.happened('capped'), 'capped')
        self.assertEqual(cfgmeta.happened('error', 'exit 2'), 'error exit 2')

    def test_write_derives_and_overrides(self):
        with tempfile.TemporaryDirectory() as d:
            specs = os.path.join(d, 'specs')
            os.makedirs(specs)
            os.makedirs(os.path.join(d, 'link'))
            with open(os.path.join(d, 'link', 'configs.txt'), 'w') as f:
                f.write('a link match\na cal mismatch Y_CAL=z\nb cal mismatch X_MUT=flip\n')
            files = {
                'a.cfg': 'CONSTANTS\n  Mut = "none"\nINVARIANTS\n  TypeOK\n',
                'b.cfg': 'CONSTANTS\n  Mut <- MC_Mut\nINVARIANT TypeOK\n',
                'MC_b.tla': 'MC_Mut == "drop"\n',
                'c.cfg': 'CONSTANTS\n  Mut = "drop"\n  MutNoCap = TRUE\n  FixA = TRUE\n  FixB = FALSE\n  FixP = "fwd"\nINVARIANTS\n  WNoX\n  Safe\nPROPERTIES\n  WReachedY\n',
                'd.cfg': 'INVARIANTS\n  Safe\n',
            }
            for n, t in files.items():
                with open(os.path.join(specs, n), 'w') as f:
                    f.write(t)
            cfgmeta.write(specs + '/', mut={'d': ['OffA', 'OffB']}, kind={'a': 'link_cal', 'd': 'design'}, bound=cfgmeta.bounds({'d': 'MaxA,MaxB'}, {'d': ['W/Cost', 'W:4']}))
            meta = cfgmeta.read(specs)
            self.assertEqual(sorted(meta), ['a', 'b', 'c', 'd'])
            self.assertEqual((meta['a']['kind'], meta['a']['mut']), ('link_cal', 'z'))
            self.assertEqual((meta['b']['kind'], meta['b']['mut']), ('cal', 'flip'))
            self.assertEqual(meta['c']['mut'], 'drop,MutNoCap')
            self.assertEqual(meta['c']['fix'], 'FixA,FixP=fwd')
            self.assertEqual(meta['c']['witness'], 'WNoX,WReachedY')
            self.assertEqual((meta['c']['prop'], meta['d']['prop']), ('WReachedY', ''))
            self.assertEqual((meta['d']['kind'], meta['d']['mut']), ('design', 'OffA,OffB'))
            self.assertEqual(meta['d']['bound'], 'MaxA,MaxB,W')

    def test_emit_mc_and_run(self):
        with tempfile.TemporaryDirectory() as d:
            specs = os.path.join(d, 'specs')
            os.makedirs(specs)
            extra = cfgmeta.link_tla(['ActA', 'ActB'], ['ActA == TRUE /\\ A'])
            cfgmeta.emit_mc(
                specs, 'demo', 'Demo', {'N': 2, 'Mut': '"none"'},
                spec='LinkSpec', invs=['Safe'], props=['Live'],
                extra_tla=extra, tlc=True, extra_consts=['W = 4'],
            )
            with open(os.path.join(specs, 'MC_demo.tla')) as f:
                tla = f.read()
            with open(os.path.join(specs, 'demo.cfg')) as f:
                cfg = f.read()
            self.assertEqual(
                tla,
                '---- MODULE MC_demo ----\nEXTENDS Demo, TLC\n'
                'MC_N == 2\nMC_Mut == "none"\n'
                'ActA == TRUE /\\ A\nLinkNext == ActA \\/ ActB\n'
                'LinkSpec == Init /\\ [][LinkNext]_vars\n====\n',
            )
            self.assertEqual(
                cfg,
                'SPECIFICATION LinkSpec\nCONSTANTS\n  N <- MC_N\n  Mut <- MC_Mut\n  W = 4\n'
                'INVARIANTS\n  TypeOK\n  Safe\nPROPERTIES\n  Live\nCHECK_DEADLOCK FALSE\n',
            )
            self.assertEqual(cfgmeta.tla_val((True, 'x', 3)), '{TRUE, "x", 3}')

            cfgs = {
                'a': dict(mod='M', defs={'X': 1}, invs=['Safe'], live=True, props=['P']),
                'b': ('RawMod', 'SPECIFICATION Spec\nINVARIANTS\n  TypeOK\n'),
            }
            old_argv = sys.argv
            import io
            buf = io.StringIO()
            old_out = sys.stdout
            try:
                sys.argv = ['cfgs.py']
                sys.stdout = buf
                cfgmeta.run(specs, cfgs, kind={'b': 'design'})
            finally:
                sys.argv = old_argv
                sys.stdout = old_out
            self.assertEqual(buf.getvalue().strip(), 'MC_a:a RawMod:b')
            meta = cfgmeta.read(specs)
            self.assertEqual(meta['a']['module'], 'M')
            self.assertEqual(meta['b']['kind'], 'design')


if __name__ == '__main__':
    unittest.main()

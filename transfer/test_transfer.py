"""Integrity tests on archived evidence. Negative controls are not extra cases."""
import json
import math
import os
from pathlib import Path
import unittest
from capture import check_assets,read_request
from fit import history,estimate
from formula import predict
from relation import compare,score,term_id

BASE = Path(__file__).resolve().parent/'results'
B4 = Path(os.environ.get('B4_ROOT','/workspace/b4-original/B4'))


def load(path):
    return json.loads(path.read_bytes())


class Audit(unittest.TestCase):
    def test_all_prediction_rows_accounted_for(self):
        for path,size,runs in [(BASE,640,170),(BASE/'act',1120,300)]:
            with (path/'folds.jsonl').open() as f:
                rows = list(map(json.loads,f))
            self.assertEqual(len(rows),size)
            keys = {(r['case'],r['row'],r.get('mode'),r.get('method'),r.get('scheme')) for r in rows}
            self.assertEqual(len(keys),size)
            verdicts = load(path/'replay.json')
            with (path/'receipts.jsonl').open() as f:
                evidence = list(map(json.loads,f))
            self.assertEqual(len({(r['mode'],r['case']) for r in evidence}),runs)
            for r in evidence:
                self.assertEqual(r['verdict'],verdicts[r['mode']]['verdicts'][r['case']])

    def test_refuse_wrong_snapshot_and_injected_target(self):
        self.assertNotIn('verified',check_assets(BASE).values())
        with self.assertRaises(ValueError):
            read_request('{"messages":[],"tools":[],"answer":null}')

    def test_skips_diagonal(self):
        p = load(BASE/'landmarks.json')
        self.assertEqual(len(set(p['ids'])),64)
        with self.assertRaises(ValueError):
            score(p,4,4)

    @unittest.skipUnless(B4.is_dir(),'external pristine B4 archive required')
    def test_disjoint_held_cases_and_serialization(self):
        rows,k = history(B4)
        h = load(BASE/'full.json')
        for i in range(10):
            train = [x for x in rows if x[0]!=i]
            test = [x for x in rows if x[0]==i]
            self.assertTrue({x[2]['title'] for x in train}.isdisjoint(x[2]['title'] for x in test))
            p = estimate(train,'full',k)
            for _,_,r,z in test:
                y = predict(r,p)
                self.assertTrue(math.isclose(sum(y['p']),1.))
                self.assertTrue(abs(sum(y['centered']))<1e-11)
                self.assertEqual(len(z),len(y['p']))
                self.assertEqual(predict(r,h),predict(dict(r,title=''),h))
                with self.assertRaises(ValueError):
                    predict(dict(r,last='unsupported'),h)

    @unittest.skipUnless(B4.is_dir(),'external pristine B4 archive required')
    def test_relation_cli_math(self):
        p = load(BASE/'landmarks.json')
        g = load(B4/'kernel/kernel.json')
        ids = sorted(g['words'],key=term_id)[32:]
        n = 0
        for w in ids:
            choices = [v for v in ids if v!=w]
            model = compare(p,w,choices)
            truth = [g['base'][g['words'].index(w)][g['words'].index(v)] for v in choices]
            n += model.index(max(model))==truth.index(max(truth))
        self.assertEqual(n,load(BASE/'blocked.json')['scores']['int8']['nearest'])


if __name__=='__main__':
    unittest.main()

"""Sanitized receipts only. No network, package, runner or test input needed."""
from collections import Counter, defaultdict
from functools import lru_cache
import gzip
import json
from pathlib import Path
import unittest

ROOT=Path(__file__).resolve().parents[1]/'research/receipts'

@lru_cache(None)
def rows(folder):
    name=ROOT/folder/'attempts.jsonl'
    with (name.open('rb') if name.exists() else gzip.open(str(name)+'.gz')) as stream:
        return list(map(json.loads,stream))

def by_goal(folder,mode,kind=None):
    data=[r for r in rows(folder) if r['mode']==mode and (kind is None or r['kind']==kind)]
    result={r['goal_sha']:r for r in data}
    assert data and len(result)==len(data)
    return result

def passed(folder,mode,kind=None):
    return {key:(r['artifact'],r['docx_sha']) for key,r in by_goal(folder,mode,kind).items()
            if r['verdict']=='pass'}

class Receipts(unittest.TestCase):
    def test_integrity(self):
        counts=Counter()
        for path in ROOT.glob('*/*/summary.json'):
            folder=str(path.parent.relative_to(ROOT))
            groups=defaultdict(list)
            for r in rows(folder):
                counts[folder]+=1
                groups[r['mode'],r['kind']].append(r)
                ops=r['steps']
                self.assertLessEqual(len(ops),18)
                self.assertEqual(len(ops),len({s['args'] for s in ops}))
                for i,s in enumerate(ops):
                    self.assertTrue(all(0<=k<i for k in s['parents']))
                    self.assertRegex(s['receipt'],'^[0-9a-f]{64}$')
                    self.assertRegex(s['args'],'^[0-9a-f]{64}$')
                self.assertNotIn('title',r)
                self.assertNotIn('url',r)
                if r['verdict']=='pass':
                    self.assertTrue(r['docx_sha'] and r['artifact'])
                    self.assertEqual([e['op'] for e in ops[-4:]],['check','brief','readback','check'])
                if r['verdict']=='stop':
                    self.assertIsNone(r['artifact'])
            for mode,report in json.loads(path.read_bytes()).items():
                for kind,s in report['groups'].items():
                    items=groups.pop((mode,kind))
                    self.assertEqual(Counter(x['verdict'] for x in items),s['verdicts'])
                    self.assertEqual(len(items),s['total'])
                    self.assertEqual(sum(len(x['steps']) for x in items),s['steps'])
                    self.assertEqual(sum(x['bytes_read'] for x in items),s['read_bytes'])
            self.assertFalse(groups)
        self.assertEqual(sum(n for k,n in counts.items() if k[:2] in ('04','05','06','07')),6484)
        self.assertEqual(counts['09/U'],429)
        self.assertEqual(counts['09/N'],308)

    def test_score_interchange(self):
        for m,n in [('compiled','swap_to_cross'),('input','swap_to_input')]:
            a=by_goal('04/R',m,'cite')
            b=by_goal('07/T',n)
            self.assertEqual(len(a),146)
            self.assertEqual(set(a),set(b))
            for key in a:
                for field in ('verdict','artifact','docx_sha'):
                    self.assertEqual(a[key][field],b[key][field])
        self.assertEqual(len(passed('07/T','swap_to_cross')),16)
        self.assertEqual(len(passed('07/T','swap_to_input')),2)
        self.assertEqual(sum(x['verdict']=='wrong_excerpt' for x in by_goal('07/T','chars_progress').values()),9)

    def test_same_product_different_route(self):
        for folder,mode,num in [('06/P','alternative',4),('06/P','reverse_ready',4),('05/I','alternative',14)]:
            a=passed(folder,'compiled')
            self.assertEqual(len(a),num)
            self.assertEqual(a,passed(folder,mode))
            for goal in a:
                routes=[[x['op'] for x in by_goal(folder,m)[goal]['steps']] for m in ('compiled',mode)]
                self.assertNotEqual(*routes)
        self.assertEqual(len(passed('06/P','no_search_retry')),2)
        self.assertEqual(len(passed('06/P','no_projection')),0)

    def test_no_retroactive_replacement(self):
        for old,new,mode,kind,n,m in [('04/R','05/R','revised','date',84,95),
                                       ('06/M','06/repaired','fee_fix','fee',28,32)]:
            a=passed(old,'compiled',kind)
            b=passed(new,mode,kind)
            self.assertEqual((len(a),len(b)),(n,m))
            self.assertTrue(a.items()<=b.items())
        self.assertEqual(sum(x['verdict']=='docket_type_or_source'
                             for x in by_goal('05/R','revised','date').values()),1)
        self.assertEqual(sum(x['verdict']=='wrong_excerpt'
                             for x in by_goal('04/H','chars').values()),1)

    def test_changed_evidence(self):
        a,b=[json.loads((ROOT/'07'/(name+'.json')).read_bytes()) for name in ('ranges','rebound')]
        self.assertEqual(len(b),9)
        self.assertEqual(sum(x['second']=='unchanged_repeat' for x in a),1)
        self.assertEqual(sum(x['first']!=x['second'] for x in b),8)
        for x,y in zip(a,b,strict=True):
            self.assertEqual((x['goal'],x['source'],x['start']),(y['goal'],y['source'],y['start']))
            self.assertTrue(y['transitive_tamper_blocked'] and y['old_proof_blocked'])
            self.assertIsInstance(y['second'],int)

"""Standard-library inference. The score has no calibrated probability interpretation."""
import hashlib
import json
import sys


def term_id(term):
    return hashlib.sha256(term.encode()).hexdigest()[:20]


def score(params,i,j):
    if not 0 <= i < 64 or not 0 <= j < 64 or i==j:
        raise ValueError('two distinct in-domain indices required')
    return sum(a*b*s*s for a,b,s in zip(params['q'][i],params['q'][j],params['scale'],strict=True))


def compare(params,query,candidates):
    ids = params['ids']
    i = ids.index(term_id(query))
    return [score(params,i,ids.index(term_id(word))) for word in candidates]


if __name__=='__main__':
    params = json.load(open(sys.argv[1]))
    for line in sys.stdin:
        r = json.loads(line)
        print(json.dumps(compare(params,r['query'],r['options'])))

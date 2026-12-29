"""Independent scoring. No model runtime, answer keys or case tables."""
import hashlib
import json
import math
import sys


def key(*parts):
    return hashlib.sha256(json.dumps(parts, ensure_ascii=False,
                                     separators=(',', ':')).encode()).hexdigest()[:20]


def inputs(row):
    xs = row['options']
    if (not isinstance(xs, list) or not 2 <= len(xs) <= 16 or
            not all(isinstance(x, str) and x for x in xs) or len(set(xs)) != len(xs)):
        raise ValueError('invalid option menu')
    if row.get('last', ''):
        raise ValueError('no observed response to receipt text')
    return row['goal'], xs


def features(row, family, kernel):
    goal, xs = inputs(row)
    n = len(xs)
    result = []
    for i in range(n):
        x = xs[(i + (family in ('shift', 'shift_action'))) % n]
        pair = key(goal, x)
        jac = len(set(goal) & set(x)) / len(set(goal) | set(x))
        if family == 'uniform':
            f = {}
        elif family == 'char':
            f = {'J': jac}
        elif family == 'gram':
            f = {'K': kernel[pair]}
        else:
            f = {'p'+str(i): 1, 'n%d.%d' % (n, i): 1}
            if family != 'position':
                f['o'+key(x)] = 1
            if family == 'char_main':
                f['J'] = jac
            if family in ('full', 'shift', 'no_layer', 'shift_action'):
                f['t'+pair] = 1
                f['J'] = jac
                if family in ('full', 'shift'):
                    f['K'] = kernel[pair]
                    f['R'] = max(0., kernel[pair])
        result.append(f)
    return result


def center(v):
    m = sum(v) / len(v)
    return [x - m for x in v]


def probabilities(v):
    m = max(v)
    a = [math.exp(x-m) for x in v]
    return [x / sum(a) for x in a]


def predict(row, params):
    fs = features(row, params['family'], params['similarity'])
    z = center([sum(w * params['weights'].get(k, 0.) for k,w in a.items())
                for a in fs])
    return dict(centered=z, p=probabilities(z), index=z.index(max(z)))


if __name__ == '__main__':
    with open(sys.argv[1]) as f:
        params = json.load(f)
    for line in sys.stdin:
        print(json.dumps(predict(json.loads(line), params), allow_nan=False))

"""Run python3 -IB check_value.py. Finite synthetic check, no models or legal data.

Compare the full LawfulTree catalogue with independently enumerated traces.
A world is a bit mask. One policy cannot observe its group or row number.
World multiplicity affects each group mean. Utility is the minimum group
mean after costs. Risk is bounded separately for every nonempty group.

Restricted RiskValue domain: stage 1, signed literals, no attack edges,
no gaps, admitted routes with equal lower and upper reward, empty work,
fixed diagnosis cost and delay. A marked row has a mismatched path.
No inference about true tool behavior, legal validity or physical savings.
"""
from collections import Counter
from dataclasses import dataclass, replace
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, product


@dataclass(frozen=True)
class Task:
    width: int = 1
    ids: tuple = (0, 1, 2)
    grant: tuple = (0,)
    up: tuple = (0,)
    groups: tuple = ((0, 1),)
    needs: tuple = (((0, False),), ((0, True),), ())
    reward: tuple = (10, 10, 4)
    price: tuple = (0, 0, 0)
    delay: tuple = (0, 0, 0)
    damage: tuple = (0, 2, 0)
    fee: tuple = (1,)
    wait: tuple = (1,)
    exposure: tuple = (0,)
    budget: int = 1
    time: int = 1
    limit: Q = Q(1)
    mismatch: tuple = ()


# Method A. Enumerate both children even on an unreachable arm.
@lru_cache(None)
def trees(ids, ports, d):
    if not d:
        return ids
    tail = trees(ids, ports, d - 1)
    return ids + tuple(product(ports, tail, tail))


def run(p, w):
    log = []
    while isinstance(p, tuple):
        k, yes, no = p
        log.append(k)
        p = yes if (w >> k) & 1 else no
    return tuple(log), p


def evaluate(t, outcome):
    scores, risks = [], []
    for group in t.groups:
        if not group:
            return None
        net = harm = 0
        for w in group:
            log, act = outcome[w]
            if (w, act) in t.mismatch or not all(
                    bool((w >> k) & 1) == b for k, b in t.needs[act]):
                return None
            payment = t.price[act] + sum(t.fee[k] for k in log)
            elapsed = t.delay[act] + sum(t.wait[k] for k in log)
            if payment > t.budget or elapsed > t.time:
                return None
            net += t.reward[act] - payment
            harm += t.damage[act] + sum(t.exposure[k] for k in log)
        risk = Q(harm, len(group))
        if risk > t.limit:
            return None
        scores.append(Q(net, len(group)))
        risks.append(risk)
    return min(scores), tuple(risks)


# Method B. Choose a separate log and terminal ID per world. A pair of
# traces must agree until a request receives different replies. This
# excludes any decision based on a hidden bit or an unseen population.
def compatible(w, path, v, other):
    a, b = path[0], other[0]
    for i, j in zip(a, b):
        if i != j:
            return False
        if (w ^ v) & (1 << i):
            return True
    return len(a) == len(b) and path[1] == other[1]


@lru_cache(None)
def alternatives(width, ids, grant, up, d):
    keys = sorted(set(grant).intersection(up))
    candidates = [(seq, i) for n in range(d + 1)
                  for seq in product(keys, repeat=n) for i in ids]
    worlds = range(2 ** width)
    pairs = tuple(combinations(worlds, 2))
    out = set()
    for paths in product(candidates, repeat=len(worlds)):
        if all(compatible(i, paths[i], j, paths[j]) for i, j in pairs):
            out.add(paths)
    return out, len(candidates) ** len(worlds)


def exhaustive(t, outcomes):
    # Mask containment and integer resource subtraction, independently of
    # method A. Compare risks by cross-multiplication before normalizing.
    if not all(t.groups):
        return {}
    populations = [Counter(g) for g in t.groups]
    active = set().union(*populations)
    records = {}
    for paths in outcomes:
        sums = []
        for w in active:
            log, i = paths[w]
            set_mask = sum(1 << k for k, bit in t.needs[i] if bit)
            clear_mask = sum(1 << k for k, bit in t.needs[i] if not bit)
            if w & set_mask != set_mask or w & clear_mask or (w, i) in t.mismatch:
                break
            money, clock = t.budget - t.price[i], t.time - t.delay[i]
            loss = t.damage[i]
            for k, multiplicity in Counter(log).items():
                money -= t.fee[k] * multiplicity
                clock -= t.wait[k] * multiplicity
                loss += t.exposure[k] * multiplicity
            if min(money, clock) < 0:
                break
            sums.append((w, t.reward[i] - t.budget + money, loss))
        else:
            means, bounds = [], []
            for counts in populations:
                size = sum(counts.values())
                harm = sum(counts[w] * h for w, _, h in sums)
                if harm * t.limit.denominator > size * t.limit.numerator:
                    break
                means.append(Q(sum(counts[w] * val for w, val, _ in sums), size))
                bounds.append(Q(harm, size))
            else:
                records[paths] = min(means), tuple(bounds)
    return records


def check(task, d, name="", expect=None):
    assert task.groups and all(len(set(k for k, _ in req)) == len(req)
                               for req in task.needs)
    keys = tuple(k for k in task.grant if k in task.up)
    plans = trees(task.ids, keys, d)
    mapping = {p: tuple(run(p, w) for w in range(1 << task.width)) for p in plans}
    outcomes, raw = alternatives(task.width, task.ids, task.grant, task.up, d)
    assert set(mapping.values()) == outcomes
    scores = {}
    for p, log in mapping.items():
        value = evaluate(task, log)
        if value is not None:
            scores[p] = value
    records = exhaustive(task, outcomes)
    assert {mapping[p]: val for p, val in scores.items()} == records
    best = max((val for val, _ in scores.values()), default=None)
    winners = tuple(p for p, (val, _) in scores.items() if val == best)
    assert {mapping[p] for p in winners} == {
        paths for paths, (value, _) in records.items()
        if all(value >= rival for rival, _ in records.values())}
    if expect is not None:
        assert winners == expect, (name, winners, expect)
    if name:
        print(name, "d", d, "trees", len(plans), "trace products", raw,
              "behaviors", len(outcomes), "allowed trees", len(scores),
              "best", best, "winners", winners)
    return best, winners, scores


def main():
    ex = Task()
    smart = (0, 1, 0)
    assert check(ex, 0, "changingChoice-stop", (2,))[0] == 4
    assert check(ex, 1, "changingChoice-query", (smart,))[2][smart] == (9, (1,))
    check(replace(ex, limit=Q(0)), 1, "zero-risk", ((0, 2, 0),))
    check(replace(ex, groups=ex.groups + ((1,),)), 1, "extra-group", (2,))
    check(replace(ex, budget=0), 1, "budget-zero", (2,))
    check(replace(ex, grant=(), ids=(0, 1)), 1, "no-lawful-stop-or-key", ())
    check(replace(ex, up=()), 1, "port-down", (2,))
    check(replace(ex, groups=((),)), 1, "empty-group", ())
    check(replace(ex, mismatch=tuple((1, i) for i in ex.ids)), 1, "order-mismatch", ())
    check(replace(ex, fee=(6,), budget=6), 1, "no-gain-tie", (2, smart))
    check(replace(ex, fee=(7,), budget=7), 1, "costly-key", (2,))
    check(replace(ex, ids=(0, 1)), 0, "no-baseline", ())
    check(replace(ex, ids=(0, 1)), 1, "now-feasible", (smart,))
    heavier = replace(ex, damage=(0, 3, 0))
    assert smart not in check(heavier, 1, "risk-3/2")[2]
    check(replace(heavier, groups=((0, 0, 1),)), 1, "repeated-safe-row", (smart,))

    # Bits 0 and 1, all four assignments. The second question helps
    # only after a true answer to the first. Prices include route charges.
    two = Task(width=2, grant=(0, 1), up=(0, 1), groups=((0, 1, 2, 3),),
               needs=(((0, False),), ((0, True), (1, True)), ()),
               reward=(10, 18, 5), price=(1, 2, 1), delay=(1, 1, 1),
               damage=(0, 4, 0), fee=(1, 1), wait=(1, 1), exposure=(0, 0),
               budget=4, time=3)
    one, adaptive = (0, 2, 0), (0, (1, 1, 2), 0)
    assert check(two, 0, "two-bit-stop", (2,))[0] == 4
    assert check(two, 1, "two-bit-single", (one,))[0] == Q(11, 2)
    assert check(two, 2, "two-bit-adaptive", (adaptive,))[0] == 8
    check(replace(two, budget=3), 2, "one-short-cost", (one,))
    check(replace(two, time=2), 2, "one-short-time", (one,))
    check(replace(two, limit=Q(3, 4)), 2, "tight-risk", (one,))
    check(replace(two, exposure=(0, 1), limit=Q(3, 2)), 2, "risk-boundary", (adaptive,))
    check(replace(two, exposure=(0, 1), limit=Q(149, 100)), 2, "below-boundary", (one,))
    check(replace(two, groups=two.groups + ((3,),)), 2, "tail-group", (2,))
    counts = Counter()
    for cost, time, cap, exp, groups in product(
            range(5), range(4), (Q(0), Q(1), Q(3, 2), Q(2)),
            ((0, 0), (0, 1)), (two.groups, two.groups + ((3,),))):
        task = replace(two, budget=cost, time=time, limit=cap, exposure=exp, groups=groups)
        values = [check(task, d)[0] for d in range(3)]
        for a, b in zip(values, values[1:]):
            assert a is None or (b is not None and a <= b)
        counts["settings"] += 1
        counts["infeasible" if values[2] is None else
               "strict" if values[2] > values[1] else "no-strict-gain"] += 1
    print("two-bit sweep", dict(sorted(counts.items())))
    print("All feasible (action, query history) vectors, exact scores, group risks and optima agree.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions required. Run python3 -IB check_value.py")
    main()

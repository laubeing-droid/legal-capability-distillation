"""python3 -IB check_choice.py. Synthetic finite checks only.

Use two Boolean keys and terminal IDs 0, 1, 2. All worlds have the same
clock slots. The permit lasts to slot 12 and always includes destination
9. The watch domain and route work are empty. Orders are fixed by ID.
Routes are admitted, no gaps, equal high and low reward, signed facts at
stage one, no attack edges. No model or external business data.
"""
from collections import Counter
from dataclasses import dataclass, replace
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product

IDS = (0, 1, 2)
DEPTHS = (0, 1, 2)


@dataclass(frozen=True)
class Task:
    keys: tuple = (0, 1)                # granted and online
    groups: tuple = ((0, 1, 2, 3),)   # World w stores bit k at 2**k
    needs: tuple = (((0, False),), ((0, True), (1, True)), ())
    reward: tuple = (10, 18, 5)
    price: tuple = (1, 2, 1)
    tail: tuple = (1, 1, 1)
    damage: tuple = (0, 4, 0)
    fee: int = 1                      # per query; each latency is 1
    exposure: tuple = (0, 1)


@dataclass(frozen=True)
class Setting:
    budget: int = 4
    time: int = 6
    limit: Q = Q(3, 2)
    writable: tuple = (0, 1)          # observation keys only
    slots: tuple = (1, 3, 5)


@lru_cache(None)
def trees(keys, depth):
    # Keep all syntactic arms, including unreachable ones and repeated asks.
    if depth == 0:
        return IDS
    tails = trees(keys, depth - 1)
    return IDS + tuple(product(keys, tails, tails))


def bit(world, key):
    return bool(world & (1 << key))


def walk(p, w):
    log = []
    while isinstance(p, tuple):
        k, yes, no = p
        log.append(k)
        p = yes if bit(w, k) else no
    return tuple(log), p


def lawful(t, w, i):
    return all(bit(w, k) == label for k, label in t.needs[i])


@dataclass(frozen=True)
class Record:
    plan: object
    logs: tuple
    price: int
    minimum: int
    risk: Q
    value: Q


@lru_cache(None)
def catalogue(t, depth):
    # Delay and risk constraints apply to every row / group respectively.
    out = []
    for p in trees(t.keys, depth):
        logs = tuple(tuple(walk(p, w) for w in g) for g in t.groups)
        if not all(lawful(t, w, i) for group, rows in zip(t.groups, logs)
                   for w, (_, i) in zip(group, rows)):
            continue
        charges, minimum, risks, scores = [], [], [], []
        for rows in logs:
            net = harm = 0
            for path, i in rows:
                price = t.price[i] + t.fee * len(path)
                net += t.reward[i] - price
                harm += t.damage[i] + sum(t.exposure[k] for k in path)
                charges.append(price)
                minimum.append(t.tail[i] + len(path))
            scores.append(Q(net, len(rows)))
            risks.append(Q(harm, len(rows)))
        out.append(Record(p, logs, max(charges), max(minimum), max(risks), min(scores)))
    return out


def allowed(z, r):
    return r.price <= z.budget and r.minimum <= z.time and r.risk <= z.limit


def deliver(t, z, r):
    # Floor 0. After each answer at slot h the new lower clock is h+1.
    for rows in r.logs:
        for path, i in rows:
            if len(z.slots) <= len(path):
                return False
            start = 0
            for key, stamp in zip(path, z.slots):
                if key not in z.writable or not start + 1 <= stamp <= 12:
                    return False
                start = stamp + 1
            submit = z.slots[len(path)]
            if not start <= submit <= 12 or submit + t.tail[i] > z.time:
                return False
    return True


def winners(plans):
    value = max((r.value for r in plans), default=None)
    return tuple(r for r in plans if r.value == value)


def compare(t, z, d):
    nominal = [r for r in catalogue(t, d) if allowed(z, r)]
    old = winners(nominal)
    late = tuple(r for r in old if deliver(t, z, r))
    fit = [r for r in nominal if deliver(t, z, r)]
    live = winners(fit)
    assert not late or late == live
    assert not (live and not late) or live[0].value < old[0].value
    return old, late, live, fit


def reach(r):
    return max(len(path) for group in r.logs for path, _ in group)


def repeats(r):
    return any(len(set(path)) < len(path) for group in r.logs for path, _ in group)


def score(plans):
    return plans[0].value if plans else None


def show(t, z):
    for d in DEPTHS:
        old, late, live, fit = compare(t, z, d)
        print("d", d, "trees", len(trees(t.keys, d)), "offer", score(old),
              "late", score(late), "fit", len(fit), "live", score(live),
              "winners", [r.plan for r in live],
              "lengths", [[len(h) for h, _ in r.logs[0]] for r in live])


def upper(t, z, base, group):
    # Direct partition by the whole legal signature. Include the literal
    # base of high even outside eligibility. ID 42 has hypothetical income
    # 100 only to expose dependence on a value outside the listed commands.
    def income(i):
        return 100 if i == 42 else t.reward[i] - t.price[i]

    def signature(w):
        return tuple(bit(w, k) for k in t.keys)

    rows = [w for g in t.groups for w in g]
    total = 0
    for sig, count in Counter(map(signature, group)).items():
        peers = [w for w in rows if signature(w) == sig]
        choices = [i for i in IDS if t.price[i] <= z.budget and t.tail[i] <= z.time
                   and all(lawful(t, w, i) for w in peers)]
        total += count * max(map(income, [base] + choices))
    return Q(total, len(group)) - t.fee


def cutoff(t, z, base):
    # The fee is common to every legal first key in this finite domain.
    return min(upper(t, z, base, g) for g in t.groups)

def sweep(t):
    results, gains, repeated = Counter(), Counter(), Counter()
    for budget, end, limit, writable, slots in product(
            (1, 2, 3, 4), range(1, 7), (Q(0), Q(1), Q(3, 2)),
            ((), (0,), (1,), (0, 1)), ((1, 3, 5), (1, 2, 3), (2, 4, 6))):
        z = Setting(budget, end, limit, writable, slots)
        previous = None
        bound = cutoff(t, z, 2)
        for d in DEPTHS:
            old, late, live, fit = compare(t, z, d)
            results[d, "same" if late else "missed" if live else "none"] += 1
            assert all(r.value <= bound for r in fit if reach(r))
            if d:
                if previous:
                    assert live and score(live) >= score(previous)
                    improved = score(live) > score(previous)
                    gains[d, "strict" if improved else "flat"] += 1
                    # At strict gains all maximizing plans reach at least
                    # one row with a new question. Depth alone is insufficient.
                    assert all(r.value <= score(previous) or reach(r) == d for r in fit)
                    assert improved == any(reach(r) == d and r.value > score(previous)
                                           for r in fit)
                else:
                    assert not live  # fixed safe fallback in this specific grid
                    gains[d, "infeasible"] += 1
            if d == 2:
                repeated["any-fit"] += any(map(repeats, fit))
                repeated["any-win"] += any(map(repeats, live))
            previous = live
    print("comparison", sorted(results.items()))
    print("gains", sorted(gains.items()))
    print("reachable repetition at depth 2", sorted(repeated.items()))


def edges():
    # Two indistinguishable rows on permitted key 0. Repeated asks leave
    # the same observations but consume separate slots and fees.
    hidden = Task(keys=(0,), groups=((0, 2),),
                  needs=(((1, False),), ((1, True),), ()),
                  reward=(10, 10, 4), price=(0, 0, 0), tail=(0, 0, 0),
                  damage=(0, 0, 0), exposure=(0, 0))
    z = Setting(budget=2, time=5, writable=(0,))
    p = (0, 2, (0, 2, 2))
    for fee in (1, 0):
        t = replace(hidden, fee=fee)
        _, _, live, fit = compare(t, z, 2)
        item = next(r for r in fit if r.plan == p)
        best = score(live)
        assert best == 4 and reach(item) == 2 and item.value == 4 - 2 * fee
        assert (item in live) == (fee == 0)
        print("repeated", fee, "score", item.value, "best", best,
              "winning trees", len(live), "winning repeats", sum(map(repeats, live)))
    u = [(base, cutoff(hidden, z, base), cutoff(hidden, z, base) <= 4)
         for base in (2, 0, 42)]
    assert u == [(2, 3, True), (0, 9, False), (42, 99, False)]
    assert all(42 not in (i for rs in r.logs for _, i in rs)
               for r in catalogue(hidden, 2))
    print("base, bound, stop", [(b, str(value), cut) for b, value, cut in u])


def main():
    t, z = Task(), Setting()
    print("slots 1,3,5; deadline 6")
    show(t, z)
    assert [score(compare(t, z, d)[2]) for d in DEPTHS] == [4, Q(11, 2), 8]
    print("slots 1,3,5; deadline 5")
    show(t, replace(z, time=5))
    print("slots 1,2,3; deadline 6")
    show(t, replace(z, slots=(1, 2, 3)))
    print("864 finite settings, positive fees")
    sweep(t)
    edges()


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions required")
    main()

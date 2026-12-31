"""Independent exact arithmetic for the public synthetic counterexamples only."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import product


def compare(prob, fees, goal):
    """Condition on every still-compatible assignment, with fixed leaf charges."""
    states = list(product((0, 1), repeat=len(prob)))
    weights = []
    for row in states:
        w = F(1)
        for bit, p in zip(row, prob):
            w *= p if bit else 1-p
        weights.append(w)
    assert sum(weights) == 1 and min(weights) > 0

    @lru_cache(None)
    def best(rows):
        if len({goal(*states[i]) for i in rows}) == 1:
            return F(0)
        return min(choices(rows).values())

    def choices(rows):
        total = sum(weights[i] for i in rows)
        costs = {}
        for k, fee in enumerate(fees):
            yes = tuple(i for i in rows if states[i][k])
            no = tuple(i for i in rows if not states[i][k])
            if yes and no:
                p = sum(weights[i] for i in yes) / total
                costs[k] = fee + p * best(yes) + (1-p) * best(no)
        return costs

    # Independently evaluate each static order. Stop when the goal is determined.
    def ordered(order):
        total = F(0)
        for i, row in enumerate(states):
            possible = states
            for k in order:
                if len({goal(*z) for z in possible}) == 1:
                    break
                # Skip a variable with no remaining effect, proved by all pairs.
                if not any(goal(*z) != goal(*z[:k], 1-z[k], *z[k+1:]) for z in possible):
                    continue
                total += weights[i]*fees[k]
                possible = [z for z in possible if z[k] == row[k]]
            assert {goal(*z) for z in possible} == {goal(*row)}
        return total

    return choices(tuple(range(len(states)))), ordered


def schedules():
    half = F(1, 2)
    first3, _ = compare((F(3, 5), half, half), (3, 1, 20), lambda a, b, c: a or (b and c))
    assert [first3[i]*20 for i in range(3)] == [148, 160, 455]
    print("three leaves, best given first a/b/c:", *(first3[i] for i in range(3)))
    first4, ordered = compare((half,)*4, (5, 1, 1, 8), lambda a, b, c, d: a or (b and (c or d)))
    whole = []
    for cd in ((2, 3), (3, 2)):
        for right in ((1,)+cd, cd+(1,)):
            for order in ((0,)+right, right+(0,)):
                whole.append(ordered(order))
    assert len(whole) == 8 and min(whole)*16 == 106 and first4[2]*16 == 104
    print("four leaves, fixed whole orders:", *whole)
    print("four leaves, best given first a/b/c/d:", *(first4[i] for i in range(4)))
    # Here y's realized price depends on the latent bit x. Do not use compare().
    costs = [0, 0]
    for x, y in product((False, True), repeat=2):
        cy = 1 if x else 5
        costs[0] += 2 + (0 if x else cy)
        costs[1] += cy + (0 if y else 2)
    assert costs == [18, 16]
    print("cross-dependent price, x/y first:", *(F(n, 4) for n in costs))


def quantities():
    for m, d, p, q in [(100, 25, 3, 3), (100, 25, 3, 7), (101, 25, 3, 7)]:
        cap = min(d, F(m, 5))
        extra = d - cap
        a, b = 2*cap-p, extra-q
        left, pool = max(0, a)+max(0, b), max(0, a+b)
        ticks = tuple(5*x for x in (extra, left, pool))
        assert all(x.denominator == 1 for x in ticks)
        assert ticks[0] == max(0, 5*d-m)
        if b >= 0 and a >= 0:
            assert left == pool
        elif a > 0 > b:
            assert left-pool == min(a, -b)
        print("m,d,p,q:", m, d, p, q, "ticks extra,L,P:", *ticks)
    assert 5*(25-101//5) == 25 and ticks[0] == 24
    days = [d for d in range(1, 32) if min(d, 28) == 28]
    assert days == [28, 29, 30, 31]
    print("preimages at 28:", *days)


if __name__ == "__main__":
    quantities()
    schedules()

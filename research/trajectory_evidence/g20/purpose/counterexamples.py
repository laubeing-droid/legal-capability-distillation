"""Exact, finite arithmetic checks on the two public drafts. No model or tool calls."""
from fractions import Fraction as F
from itertools import combinations, product


def slot_checks():
    candidates = [lambda z: z, lambda z: 1 - z]
    true_here = [i for i, op in enumerate(candidates) if op(0) == 0]
    seen = [i for i in true_here if candidates[i](1) == 0]
    assert true_here == [0] and not seen
    print("R1.2 in-domain survivors", true_here, "after outside probe", seen)

    # One calibration score, alpha=1/2. Scores of calibration and test are iid.
    weights = {0: F(1, 4), 1: F(3, 4)}
    miss = sum(weights[c] * weights[t] for c, t in product(weights, repeat=2) if t > c)
    conditional = sum(weights[t] for t in weights if t > 0)
    assert miss < F(1, 2) < conditional
    print("R1.3 marginal miss", miss, "conditional on calibration=0", conditional)

    # All facts present. A false missing flag forces a hold, with no box failure.
    z, center, radius, flag, alpha = 1, 1, 0, True, F(1, 2)
    assert abs(z - center) <= radius
    hold = flag or (center - radius < 0 <= center + radius)
    assert int(hold) > alpha + 2 * radius
    print("R1.4 hold probability", int(hold), "draft bound", alpha + 2 * radius)
    def charge(n):
        return F(74000, n) + 150 + F(1, 10) * 1100
    assert charge(100) == 1000 > charge(101) and charge(1000) == 334
    print("R1.4 amortized cost for N=100,101,1000", *(charge(n) for n in [100, 101, 1000]))


W = list(product((0, 1), repeat=3))


def fiber(rows, i, b):
    return [w for w in rows if w[i] == b]


def select(w):
    return w[1 + w[0]]


def fixed_vs_adaptive():
    for pair in combinations(range(3), 2):
        collisions = [(a, b) for a, b in combinations(W, 2)
                      if all(a[i] == b[i] for i in pair) and select(a) != select(b)]
        assert collisions
        print("R2 fixed pair", pair, "cannot distinguish", *collisions[0])
    for w in W:
        rows = fiber(W, 0, w[0])
        field = 1 + w[0]
        assert {select(v) for v in fiber(rows, field, w[field])} == {select(w)}
    print("R2 adaptive selector certified worlds", len(W))


def outcome(w):
    a, b, c = w
    return bool(a or b == c)


def disagreement(rows):
    return sum(outcome(a) != outcome(b) for a, b in product(rows, repeat=2))


def cost(w, greedy):
    # Positions 0,1,2 denote A,B,C. Uniform worlds, cut A=1; other cut events empty.
    rows = W
    prices = [10, 1, 1]
    paid = 0
    remaining = [1, 2, 0]
    while disagreement(rows):
        active = [i for i in remaining if max(disagreement(fiber(rows, i, b))
                  for b in (0, 1)) < disagreement(rows)]
        def score(i):
            p = F(sum(v[0] for v in rows), len(rows)) if i == 0 else F(0)
            return (p + F(1, 100)) / prices[i]
        i = max(active, key=score) if greedy else remaining[0]
        paid += prices[i]
        rows = fiber(rows, i, w[i])
        remaining.remove(i)
    assert {outcome(v) for v in rows} == {outcome(w)}
    return paid


def trajectory_checks():
    means = [F(sum(cost(w, mode) for w in W), len(W)) for mode in [True, False]]
    assert means == [11, 7]
    print("R2.2 expected lookup cost, greedy and B,C,A", *means)
    # Even when the teacher makes a redundant lookup after a certificate:
    # add independent irrelevant D of cost 2, schedule B,C,D and A only if needed.
    four = list(product((0, 1), repeat=4))
    teacher = F(sum(4 + 10 * (b != c) for a, b, c, d in four), len(four))
    redundant = F(sum(2 * (b == c) for a, b, c, d in four), len(four))
    assert redundant > 0 and teacher == 9 < means[0]
    print("R2.2 teacher with extra D, mean cost and redundant part", teacher, redundant)
    # A certificate can be inclusion-minimal and still expensive.
    def certificate(keep):
        outcomes = {a or (b and c) for a,b,c in W if all((a,b,c)[i] for i in keep)}
        return len(outcomes) == 1
    keep = {0, 1, 2}
    prices = [3, 2, 2]
    for i in sorted(keep, key=prices.__getitem__, reverse=True):
        if certificate(keep - {i}):
            keep.remove(i)
    assert keep == {1, 2} and all(not certificate(keep - {i}) for i in keep)
    assert certificate({0}) and prices[0] < sum(prices[i] for i in keep)
    print("R2.1 inclusion-minimal cost and cheaper certificate", sum(prices[i] for i in keep), prices[0])
    allowed = [set("ab"), set("bc"), set("ac")]
    assert all(a & b for a, b in combinations(allowed, 2))
    assert not set.intersection(*allowed)
    print("R2.3 all pairs intersect, whole class empty")
    unseen = sum(F(1, 4) for train, test in product((0, 1), repeat=2) if train != test)
    # K=2, N=1. Since e>2, the proposed K/(e*(N+1)) is below 1/2.
    assert unseen == F(1, 2)
    print("R2.4 expected missing mass", unseen)
    scopes, failures = ["D", "public", "D"], ["revoked", "empty"]
    assert all(e != "revoked" or scopes[i] != scopes[i+1] for i, e in enumerate(failures))
    assert scopes[2] == scopes[0]
    print("R2.6 distinct tools, adjacent rule allows scopes", *scopes)
    failed_first_attempt = [False, True]
    repair = sum(failed_first_attempt)
    assert repair > int(failed_first_attempt[0]) * 1 * 1
    print("R2.6 actual retry cost", repair, "first-step bound", int(failed_first_attempt[0]))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Use Python without -O")
    slot_checks()
    fixed_vs_adaptive()
    trajectory_checks()

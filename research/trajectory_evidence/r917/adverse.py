"""Small independent synthetic counterchecks. No files, network, models or private inputs."""
from fractions import Fraction as Q
from itertools import combinations, product


def subsets(xs):
    for k in range(len(xs) + 1):
        yield from map(frozenset, combinations(xs, k))


def closure(seed, rules):
    seen = set(seed)
    while True:
        new = {i for i, body in rules if body <= seen}
        if new <= seen:
            return seen
        seen |= new


def updates():
    # Alternative heads, conjunction, an unsupported cycle and empty body.
    atoms = list(subsets(range(3)))
    bank = [(2, {0}), (2, {1}), (0, {2}), (1, {0, 2}), (1, set())]
    snapshots = [(s, r, closure(s, [bank[j] for j in r]))
                 for s in atoms for r in subsets(range(len(bank)))]
    tested = kept = 0
    for (s, old, prev), (t, new, full) in product(snapshots, repeat=2):
        cone = set(s ^ t) | {bank[j][0] for j in old ^ new}
        # Independent queue walks both graphs rather than using Horn closure.
        queue = list(cone)
        while queue:
            u = queue.pop()
            for j in old | new:
                dst, body = bank[j]
                if u in body and dst not in cone:
                    queue.append(dst)
                    cone.add(dst)
        replay = closure((prev - cone) | (t & cone),
                         [bank[j] for j in new if bank[j][0] in cone])
        assert replay == full
        kept += int(bool(prev - cone))
        tested += 1
    print("R9 snapshot pairs", tested, "retaining at least one old true bit", kept)


def distribution():
    # Forward convolution with a saturated overflow bin vs. binary enumeration.
    tested = 0
    for cap in range(6):
        for weights in product((1, 2, 4), repeat=3):
            probs = (Q(2, 3), Q(1, 4), Q(1, 2))
            bins = {0: Q(1)}
            for u, p in zip(weights, probs):
                after = {}
                for s, pr in bins.items():
                    for i, b in [(s, 1-p), (min(cap, s+u), p)]:
                        after[i] = after.get(i, Q(0)) + pr*b
                bins = after
            owed = sum((cap-s)*pr for s, pr in bins.items())
            refund = owed + sum(u*p for u, p in zip(weights, probs)) - cap
            a = b = Q(0)
            for flags in product((0, 1), repeat=3):
                pr, money = Q(1), 0
                for flag, u, p in zip(flags, weights, probs):
                    pr *= p if flag else 1-p
                    money += flag*u
                a += max(0, cap-money)*pr
                b += max(0, money-cap)*pr
            assert sum(bins.values()) == 1 and (a, b) == (owed, refund)
            tested += 1
    print("R10 rational product laws", tested)


def ledger():
    cases = 0
    for p, i, a, n, d in product(range(8), range(5), range(15), range(4), range(1, 5)):
        rate = Q(n, d)
        late = p+i-a+p*rate
        remaining = max(0, a-i)
        principal = max(0, p-remaining)
        debt = max(0, i-a) + principal*(1+rate)
        credit = max(0, remaining-p)
        gap = rate*min(p, remaining)
        assert late - (debt-credit) == gap
        assert max(0, late) - debt == max(0, gap-credit)
        assert (max(0, late) > debt) == (n > 0 and a > i and late > 0)
        cases += 1
    print("R12/R17 exact net and clipped balance checks", cases)


def tails():
    tested = 0
    for mass in product(range(1, 3), repeat=3):
        n = sum(mass)
        for flags in product((0, 1), repeat=3):
            for extra in product((0, 1, 9), repeat=3):
                rows = list(zip(mass, flags, extra, (1, 9, 3), (1, 1, 2)))
                f = sum(m*i for m, i, *_ in rows)
                u = sum(m*y for m, _, y, *_ in rows)
                delta = sum(m*(t-a-i*y) for m, i, y, t, a in rows)
                save = sum(m*(t-a) for m, i, _, t, a in rows if not i)
                loss = sum(m*(a+y-t) for m, i, y, t, a in rows if i)
                assert delta == save-loss
                xvar = sum(m*(n*i-f)**2 for m, i, *_ in rows)
                yvar = sum(m*(n*y-u)**2 for m, _, y, *_ in rows)
                dot = sum(m*(n*i-f)*(n*y-u) for m, i, y, *_ in rows)
                s = n*(n*sum(m*(t-a) for m, _, _, t, a in rows) - f*u)
                assert dot*dot <= xvar*yvar and s-dot == n*n*delta
                if s > 0 and s*s > xvar*yvar:
                    assert delta > 0
                tested += 1
    print("R13 weighted tail decompositions", tested)


def calendars():
    tests = 0
    for work in subsets(range(7)):
        for u, v in combinations(range(7), 2):
            a, b = [min((d for d in work if d >= t), default=None) for t in (u, v)]
            if b is None:
                continue
            assert a <= b and (a < b) == any(t in work for t in range(u, v))
            tests += 1
    print("R14/R17 successful date pairs", tests)


def masks():
    count = 0
    worst = 0
    for m in range(1, 9):
        universe = set(range(1, m+1))
        for r in range(1, m+1):
            for h in subsets(sorted(universe)):
                if len(h) > r:
                    continue
                # Determine exactly which keys remain true, with no max-key oracle.
                queries = []

                def ask(u, z):
                    assert 0 <= z <= u <= m
                    queries.append((u, z))
                    return bool(h) and h <= universe - set(range(z+1, u+1))

                found = []
                if ask(m, m):
                    lo, hi = 1, m
                    for _ in range(r):
                        u = hi
                        while lo < hi:
                            mid = (lo+hi)//2
                            if ask(u, mid):
                                hi = mid
                            else:
                                lo = mid+1
                        if not lo:
                            break
                        found.append(lo)
                        lo, hi = 0, lo-1
                assert found == sorted(h, reverse=True)
                assert len(queries) <= 1+r*(m-1).bit_length()
                count += 1
                worst = max(worst, len(queries))
    print("R17 hidden gates", count, "largest probe count", worst)


def attack():
    # Independent grounded label iteration removes defeated vertices.
    def accepted(vertices, arrows):
        unseen, yes = set(vertices), set()
        while unseen:
            ready = unseen - {y for x, y in arrows if x in unseen}
            if not ready:
                break
            yes |= ready
            unseen -= ready | {y for x, y in arrows if x in ready}
        return yes

    alt = [accepted([i], set()) for i in (0, 1)]
    assert all(alt) and not set.intersection(*alt)
    chain = {(1, 0), (2, 1)}
    assert all(0 in accepted(v, chain) for v in ([0], [0, 1, 2]))
    assert 0 not in accepted([0, 1], chain) and not accepted([0], {(0, 0)})
    print("R17 alternative supports, coupled defense, missing defense and self-attack OK")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions required")
    for check in (updates, distribution, ledger, tails, calendars, masks, attack):
        check()

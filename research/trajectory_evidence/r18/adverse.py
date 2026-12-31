"""Finite counterchecks on public, synthetic inputs. No network, cases or models."""
from itertools import combinations, product


def assignments(n):
    return list(product((False, True), repeat=n))


def graph():
    # Enumerate all subsets only for n<=4. The larger run iterates a
    # product and checks maximality against the undirected edges.
    small = 0
    for n in range(5):
        v = tuple(range(3*n))
        edges = {frozenset(p) for p in combinations(v, 2) if p[0]//3 == p[1]//3}
        allowed = [frozenset(x for x, yes in zip(v, flags) if yes)
                   for flags in assignments(len(v))]
        independent = [s for s in allowed if not any(e <= s for e in edges)]
        maximal = [x for x in independent if not any(x < y for y in independent)]
        assert len(maximal) == 3**n and all(len(s) == n for s in maximal)
        small += len(allowed)
        if n == 3:
            shared = [x for x in independent if len(x) <= 2]
            constrained = [s for s in shared if not any(s < t for t in shared)]
            assert not set(shared).intersection(maximal) and len(constrained) == 27
    v = set(range(30))
    adj = {x: {y for y in v if x != y and x//3 == y//3} for x in v}
    assert sum(map(len, adj.values())) == 60
    rows = set()
    for colors in product(range(3), repeat=10):
        row = frozenset(3*i+x for i, x in enumerate(colors))
        assert all(not (row & adj[x]) for x in row)
        assert all(row & adj[x] for x in v-row)
        rows.add(row)
    assert len(rows) == 59049 and sum(map(len, rows)) == 590490
    print("K3 subsets n<=4", small, "n=10 records", len(rows), "vertices", sum(map(len, rows)))


def visibility():
    # Exhaust all binary support matrices on four worlds and two IDs.
    worlds = assignments(2)
    fixed, split, measurable = 0, 0, 0
    for bits in assignments(8):
        possible = [{j for j in range(2) if bits[2*i+j]} for i in range(4)]
        common = bool(set.intersection(*possible))
        can = all(possible)
        fixed += int(common)
        split += int(can)
        for width in range(3):
            obs = [w[:width] for w in worlds]
            domain = assignments(width)
            ok = all(set.intersection(*(s for s, u in zip(possible, obs) if u == o))
                     for o in domain)
            by_policy = any(all(choice[domain.index(o)] in eligible
                                for o, eligible in zip(obs, possible))
                            for choice in product(range(2), repeat=len(domain)))
            assert ok == by_policy
            if width == 0:
                assert ok == common
            if width == 1:
                measurable += int(ok)
            if width == 2:
                assert ok == can
    assert fixed < measurable < split
    print("Two supports / valid matrices with 0,1,2 visible bits", fixed, measurable, split)


def coverage():
    # Attempt trace versus work union. Values are synthetic additive units.
    tested = 0
    for a, b, c in product(range(6), repeat=3):
        # a = A-only, b = B-only, c = shared
        targets = {"A": set(range(a+c)), "B": set(range(a, a+c+b))}
        for seq in product("AB", repeat=3):
            paid = 0
            visited = set()
            value = 0
            for action in seq:
                extra = len(targets[action]-visited)
                visited.update(targets[action])
                paid += 6
                value += extra - 6
                assert value == len(visited) - paid
            tested += 1
    assert (10-6, 10-12, 2*10-12) == (4, -2, 8)
    print("Ordered marginal / full union", tested, "single, both, duplicate", 4, -2, 8)


def cuts():
    # All cuts including broken edges. Two rewards, two operations.
    totals = 0
    for req in product(assignments(2), repeat=2):
        for val in product((0, 1, 3), repeat=2):
            for fee in product((0, 1, 4), repeat=2):
                bound = 1 + sum(val)
                profits, results = {}, []
                for x in assignments(2):
                    due = sum(p for p, buy in zip(fee, x) if buy)
                    full = tuple(all(not need or buying for need, buying in zip(r, x))
                                 for r in req)
                    profits[x] = sum(v for v, used in zip(val, full) if used)-due
                    for y in assignments(2):
                        loss = sum(v for v, used in zip(val, y) if not used)
                        violations = sum(take and edge and not buy
                                         for take, r in zip(y, req)
                                         for edge, buy in zip(r, x))
                        cost = loss + due + violations*bound
                        results.append((cost, x, violations))
                        if y == full:
                            assert cost == sum(val)-profits[x]
                        totals += 1
                best = min(c for c, _, _ in results)
                for cost, x, bad in results:
                    if cost == best:
                        assert not bad and profits[x] == max(profits.values())
    print("Finite capacity cuts checked", totals)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Use python3 -IB adverse.py")
    graph()
    visibility()
    coverage()
    cuts()

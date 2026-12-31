"""Finite synthetic cross-check for Core20. Run python3 -IB check_core.py.

Exhaust every ordered 0/1 matrix with m=0..4 source columns, n=0..4
candidate rows, m+n<=7. Row IDs and column IDs are distinct even if
profiles coincide. Try every column deletion order, including the sole
empty order. Additional alias and diagonal fixtures are separate.

One solver call materializes its entire n-by-k matrix before reduction.
Reported costs count only these calls, submitted keys and Boolean cells.
They exclude the independent brute-force audit, runtime and memory.
"""
from itertools import combinations, permutations, product


def solve(rows, keys):
    cells = [[row[i] for i in keys] for row in rows]
    return any(all(row) for row in cells), sum(map(len, cells))


def trial(rows, keys):
    if len(set(keys)) != len(keys):
        return "duplicate", ()
    live, size = solve(rows, keys)
    log = [(keys, live, size)]
    if live:
        return "consistent", log
    active = keys
    for i in keys:
        smaller = tuple(j for j in active if i != j)
        live, size = solve(rows, smaller)
        log.append((smaller, live, size))
        if not live:
            active = smaller
    return frozenset(active), log


def brute(rows, subsets):
    # Independent representation. A subset works if one row covers it.
    allowed = [{j for j, bit in enumerate(row) if bit} for row in rows]
    feasible = {s for s in subsets if any(s <= a for a in allowed)}
    conflicts = set(subsets) - feasible
    cores = {s for s in conflicts if all(t in feasible for t in subsets if t < s)}
    return feasible, cores


def exhaustive():
    matrices = runs = conflict = empty = multiple = mixed = larger = 0
    calls = cells = trials = submitted = exact = 0
    histogram = [0] * 5
    for m in range(5):
        keys = tuple(range(m))
        orders = tuple(permutations(keys))
        subsets = [frozenset(s) for r in range(m + 1) for s in combinations(keys, r)]
        for n in range(5):
            if n + m > 7:
                continue
            for rows in product(product((False, True), repeat=m), repeat=n):
                matrices += 1
                feasible, cores = brute(rows, subsets)
                assert (frozenset(keys) in feasible) == (not cores)
                assert (frozenset() in cores) == (n == 0)
                sizes = {len(s) for s in cores}
                multiple += len(cores) > 1
                mixed += len(sizes) > 1
                selected = set()
                for order in orders:
                    runs += 1
                    result, log = trial(rows, order)
                    calls += len(log)
                    volume = sum(len(test) for test, _, _ in log[1:])
                    cost = sum(size for _, _, size in log)
                    cells += cost
                    assert all(ok == (frozenset(test) in feasible) and size == n * len(test)
                               for test, ok, size in log)
                    assert cost == n * (m + volume)
                    if not cores:
                        assert result == "consistent" and len(log) == 1
                        continue
                    assert result in cores and len(log) == m + 1
                    assert all(s in feasible for s in subsets if s < result)
                    assert (not result) == (n == 0)
                    assert volume <= m * max(m - 1, 0) and cost <= n * m * m
                    exact += (m > 0 and n > 0 and cost == n * m * m)
                    trials += len(log) - 1
                    submitted += volume
                    conflict += 1
                    empty += not result
                    histogram[len(result)] += 1
                    larger += len(result) > min(sizes)
                    selected.add(result)
                assert selected == cores
    assert calls == runs + trials and sum(histogram) == conflict
    assert mixed > 0 and larger > 0 and exact > 0
    print("exhaustive m,n=0..4 m+n<=7 matrices", matrices, "ordered runs", runs)
    print("matrices with multiple minimal cores", multiple, "different core sizes", mixed)
    print("consistent runs", runs - conflict, "conflicts", conflict, "empty background", empty)
    print("returned core size 0..4", *histogram, "larger than minimum", larger)
    print("initial calls", runs, "deletion calls", trials, "all calls", calls)
    print("keys in deletion calls", submitted, "all matrix cells", cells)
    print("positive n,m conflicts attaining n*m*m cells", exact)


def fixtures():
    rows = ((True, False, True), (False, True, True))
    assert trial(rows, (0, 0)) == ("duplicate", ())
    for ids in ((0, 1), (0, 0, 1)):
        material = tuple(rows[i] for i in ids)
        case, log = trial(material, (0, 1))
        assert case == frozenset({0, 1})
        assert sum(size for _, _, size in log) == 4 * len(ids)
        answers = [i for i in ids if rows[i][0]]
        assert answers == list(ids[:-1])
        print("fixture row IDs", ids, "key 0 answers", answers,
              "keys 0+1 conflict cells", 4 * len(ids))
    for m in range(13):
        keys = tuple(range(m))
        rows = tuple(tuple(i != j for i in keys) for j in keys)
        core, log = trial(rows, keys)
        assert core == frozenset(keys) and len(log) == m + 1
        assert sum(size for _, _, size in log) == m ** 3
    print("diagonal fixture one order per m=0..12 exact m^3 cells incl. initial test")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions required. Run python3 -IB check_core.py")
    exhaustive()
    fixtures()

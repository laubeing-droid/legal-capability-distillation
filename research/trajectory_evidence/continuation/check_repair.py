"""Synthetic finite countercheck of CoreRepair. No input files, network or Lean."""
from collections import Counter
from itertools import product

KEYS = range(3)
SETS = tuple(frozenset(i for i in KEYS if code >> i & 1) for code in range(8))
ALL = SETS[-1]


def exhaustive(rows):
    # Every admitted row is an independent position, even if two bit
    # patterns are identical. Compute all feasible subsets directly.
    feasible = {s for s in SETS if any(all(row[i] for i in s) for row in rows)}
    cores = [s for s in SETS if s not in feasible and
             all(t in feasible for t in SETS if t < s)]
    for d in SETS:
        assert ((ALL - d) in feasible) == all(d & c for c in cores)
    return feasible, cores


def row_algorithm(rows, protected):
    # Non-short-circuit materialization, including failures of protected tests.
    billed = 0
    options = []
    for w, row in enumerate(rows):
        tests = [(j, row[j]) for j in KEYS]
        billed += len(tests)
        gaps = frozenset(j for j, ok in tests if not ok)
        if not gaps & protected:
            options.append((w, gaps))
    assert billed == len(rows) * len(KEYS)
    calls = sent = retry = 0
    active = protected
    if not options:
        for j in sorted(protected):
            trial = active - {j}
            cells = [[r[k] for k in sorted(trial)] for r in rows]
            calls += 1
            sent += len(trial)
            retry += sum(map(len, cells))
            if not any(map(all, cells)):
                active = trial
        n = len(protected)
        assert calls == n and sent <= n * max(0, n - 1)
        assert retry == len(rows) * sent
    return options, active, calls, sent, billed, retry


def winners(options, fees):
    best, chosen = None, []
    for w, gaps in options:
        rank = sum(fees[k] for k in gaps), len(gaps)
        if best is None or rank < best:
            best, chosen = rank, []
        if rank == best:
            chosen.append((w, gaps))
    return chosen


def main():
    count = Counter()
    patterns = tuple(product((False, True), repeat=3))
    prices = tuple(product(range(3), repeat=3))
    for size in range(4):
        for rows in product(patterns, repeat=size):
            f, cores = exhaustive(rows)
            count["tables"] += 1
            count["cores_by_table"] += len(cores)
            for locked in SETS:
                payable = [d for d in SETS if not d & locked and ALL - d in f]
                bids, core, calls, sent, cells, extra = row_algorithm(rows, locked)
                assert bool(bids) == bool(payable) == (locked in f)
                if not bids:
                    assert core in cores and core <= locked
                for fee in prices:
                    # Independent search over every legal exclusion, then
                    # enumerate all distinct witnessing positions in row order.
                    values = {d: (sum(cost for i, cost in enumerate(fee) if i in d), len(d))
                              for d in payable}
                    optimum = min(values.values(), default=None)
                    plans = {d for d in payable if values[d] == optimum}
                    expected = [(w, d) for w, r in enumerate(rows) for d in plans
                                if all(r[i] for i in ALL - d)]
                    actual = winners(bids, fee)
                    assert {d for _, d in actual} == plans and actual == expected
                    count["instances"] += 1
                    count["with_lock"] += bool(locked)
                    count["with_zero_fee"] += 0 in fee
                    count["impossible"] += not bids
                    count["empty_obstruction"] += not bids and not core
                    count["empty_exclusion"] += frozenset() in plans
                    count["different_optimal_exclusions"] += len(plans) > 1
                    count["multiple_rows_for_same_optimum"] += len(actual) > len(plans)
                    count["matrix_cells_initial"] += cells
                    count["matrix_cells_obstruction"] += extra
                    count["obstruction_trials"] += calls
                    count["trial_key_occurrences"] += sent
    assert count["instances"] == sum(8**n for n in range(4)) * 8 * 27
    print("Synthetic only. 3 ordered keys, 0..3 ordered rows, all Boolean matrices.")
    print("8 lock masks, all fees in {0,1,2} per key. Minimize fee then cardinality.")
    print("Core counts per table. Other counters per priced instance, including repeated schedules.")
    print("Categories overlap. Cells are logical row/key tests, excluding reference enumeration.")
    print("No runtime, solver cost, external correctness or legal conclusion inferred.")
    for k, v in sorted(count.items()):
        print(k, v)
    print("Exact agreement on all optimal exclusions, witness rows and failure checks.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run python3 -IB check_repair.py")
    main()

"""Independent finite checks. These only use constructed guards and assignments."""
from itertools import product


def supported(edges, rules, known, allowed):
    # Bottom up. A possible objection must be answered even if it cannot
    # itself be used as a positive witness.
    active = {i for i, rule in enumerate(rules) if 1 - known not in rule}
    secured = set()
    for _ in range(2):
        secured = {i for i in allowed if i in active and
                   all(edges[j] & secured for j in edges[i] & active)}
    return bool(edges[0] & secured)


def reduced(edges, rules, known, allowed, may_answer):
    # Top down at depth two using a base with one unknown bit. The
    # submitted observation resolves that bit and changes the guards.
    rows = []
    for i in edges[0] & allowed:
        for j in edges[i]:
            if 1 - known in rules[j]:
                continue
            # In the last defense round a live attack must be absent.
            if not any(rules[k] <= {known} and
                       all(1 - known in rules[t] for t in edges[k])
                       for k in edges[j] & may_answer):
                break
        else:
            rows.append((i, rules[i]))
    small = [(i, a) for i, a in rows if not any(b < a for _, b in rows)]
    return any(a <= {known} for _, a in small)


def guards():
    # All labelled loop-free directed graphs on three nodes, including cycles.
    n = 3
    vertices = set(range(n))
    pairs = [(i, j) for i in vertices for j in vertices if i != j]
    trials = passed = permissive = 0
    for mask in range(1 << len(pairs)):
        edges = [set() for _ in range(n)]
        for bit, (i, j) in enumerate(pairs):
            if (mask >> bit) & 1:
                edges[i].add(j)
        for rules in product((set(), {0}, {1}, {0, 1}), repeat=n):
            for known, access in product(range(2), range(1 << n)):
                allowed = {i for i in vertices if access >> i & 1}
                truth = supported(edges, rules, known, allowed)
                checked = reduced(edges, rules, known, allowed, allowed)
                weak = reduced(edges, rules, known, allowed, vertices)
                assert checked == truth
                assert not checked or weak
                trials += 1
                passed += int(checked)
                permissive += int(weak and not checked)
    assert permissive > 0
    print("depth-2 guard cases / accepted / outer-only false positives",
          trials, passed, permissive)


def plans():
    # Three optional actions. All 256 families, including no way and
    # the unconditional empty way. A second job is held fixed.
    combos = range(8)
    def indices(bits):
        return frozenset(i for i in range(3) if bits >> i & 1)

    trials = tied = need_base = 0
    for bits in range(256):
        original = [k for k in combos if bits >> k & 1]
        sets = [indices(mask) for mask in original]
        small = [a for a in sets if not any(b < a for b in sets)]

        def gross(g):
            return 7 * any((r & g) == r for r in original) + 5 * ((g & 6) == 6)

        def via_sets(s):
            return 7 * any(a <= s for a in small) + 5 * ({1, 2} <= s)

        assert all(gross(g) == via_sets(indices(g)) for g in combos)
        for fixed, costs in product(combos, product((0, 2, 6), repeat=3)):
            choices = [g for g in combos if g & fixed == 0]

            def charge(g):
                return sum(c for j, c in enumerate(costs) if g & (1 << j))

            a = {g: gross(fixed | g) - charge(fixed | g)
                 - (gross(fixed) - charge(fixed)) for g in choices}
            b = {g: via_sets(indices(g) | indices(fixed)) - via_sets(indices(fixed))
                 - sum(costs[i] for i in indices(g)) for g in choices}
            assert a == b and a[0] == 0
            best = {g for g in choices if a[g] == max(a.values())}
            no_base = {g: gross(g) - gross(0) - charge(g) for g in choices}
            naive = {g for g in choices if no_base[g] == max(no_base.values())}
            trials += 1
            tied += int(len(best) > 1)
            need_base += int(best != naive)
    assert need_base and tied
    print("portfolio cases / tied best / different best sets without base",
          trials, tied, need_base)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Use python3 -IB check_choice.py")
    guards()
    plans()

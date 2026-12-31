"""Finite mathematical counterchecks. No model, hosted tool, or case records."""
from fractions import Fraction
from itertools import product
from json import dumps


def guards():
    # Parent ports, required literals, produced port. Repeated port is an OR.
    # Literal 0 = source hit, 1/2 = two absence receipts, 3 = alternate.
    rows = [([], [0], 1), ([1], [1], 2), ([1], [2], 2), ([], [3], 2)]
    spec = [{0, 1}, {0, 2}, {3}]
    good = cases = mismatches = 0
    for keep in product((False, True), repeat=4):
        plan = [r for r, live in zip(rows, keep) if live]
        forms = {}
        for parents, tests, out in plan:
            clauses = [set(tests)]
            for k in parents:
                clauses = [x | y for x in clauses for y in forms.get(k, [])]
            forms.setdefault(out, []).extend(clauses)
        proposal = forms.get(2, [])

        def entails(xs, ys):
            return all(any(y <= x for y in ys) for x in xs)

        ok = entails(proposal, spec) and entails(spec, proposal)
        equal = True
        for bits in product((False, True), repeat=4):
            live = set()
            for parents, tests, out in plan:
                if set(parents) <= live and all(bits[j] for j in tests):
                    live.add(out)
            predicted = any(all(bits[j] for j in term) for term in proposal)
            assert predicted == (2 in live)
            expected = bits[3] or (bits[0] and (bits[1] or bits[2]))
            equal &= predicted == expected
            cases += 1
            mismatches += predicted != expected
        assert ok == equal
        good += ok
    assert good == 1
    return {"subplans": 16, "exact_plans": good, "plan_valuations": cases,
            "wrong_against_spec": mismatches}


def images():
    count = bare = false_bare = safe = threshold = hop = 0
    for labels in product((0, 1), repeat=3):
        full = set(labels)
        for mask in product((False, True), repeat=3):
            image = {y for y, bit in zip(labels, mask) if bit}
            shortcut = len(image) == 1
            permit = shortcut and full <= image
            assert permit == (any(mask) and len(full) == 1)
            count += 1
            bare += shortcut
            false_bare += shortcut and len(full) > 1
            safe += permit
        kept = [i for i, s in enumerate([955, 44, 1]) if s >= 50]
        one = kept + [i + 1 for i in kept]
        threshold += len({labels[i] for i in kept}) == 1 and len(full) > 1
        hop += len({labels[i] for i in one}) == 1 and len(full) > 1
    return {"label_subset_pairs": count, "bare_singletons": bare,
            "bare_hiding_disagreement": false_bare, "certified_singletons": safe,
            "label_tables": 8, "cutoff_hidden": threshold, "one_hop_hidden": hop}


def pricing():
    n = positives = extra = tie = 0
    for mass in range(1, 11):
        for hits in range(mass + 1):
            p = Fraction(hits, mass)
            for c, f, v in product(range(7), repeat=3):
                utility = p*v - c - (1-p)*f
                good = v+f > 0 and p > Fraction(c+f, v+f)
                bad = v+c+f > 0 and p > Fraction(c+f, v+c+f)
                assert (utility > 0) == good
                assert not good or bad
                n += 1
                positives += good
                extra += bad and not good
                tie += utility == 0
    return {"tuples": n, "positive": positives, "zero": tie,
            "bad_denominator_extra_triggers": extra}


if __name__ == "__main__":
    print(dumps({"EXP-8.3": guards(), "EXP-8.4": images(), "EXP-8.5": pricing()},
                indent=2, sort_keys=True))

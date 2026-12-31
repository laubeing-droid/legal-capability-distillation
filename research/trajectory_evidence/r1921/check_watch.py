"""Finite synthetic checks. Does not run Lean, read files or call services."""
from itertools import combinations, product


def result(rule, env):
    # Six possible contents of a slot. 0 deletes it. Output includes
    # version, verdict and the active leaf's pending times, with duplicates.
    if rule == 0:
        return None
    if rule == 1:
        return 1, 0, (1,)
    if rule in (2, 3):
        if env[0] == 1:
            return rule - 1, 1, (1, 1)
        return rule - 1, 0, (1,)
    if rule == 4:
        if env[0] == 1:
            return 1, 1, (1, 1)
        if env[1] is None:
            return 1, 0, (2,)
        return 1, 0, (1,)
    return 1, 0, (2,) if env[1] == 0 else ()


def bells(cache, slots):
    return [(t, i, cache[i][0]) for i in slots if cache[i] for t in cache[i][2]]


def watches():
    # Two slots. Inputs contain signed family key 2 or 3, constant
    # here, then the full static decision tree, including dormant reads.
    keys = range(4)
    slots = range(2)
    refs = ((), (2,), (2, 0), (2, 0), (2, 0, 1), (3, 1))
    books = list(product(range(6), repeat=2))
    envs = list(product((None, 0, 1), repeat=2))
    index = {b: [[i for i in slots if k in refs[b[i]]] for k in keys] for b in books}
    table = {(b, e): tuple(result(r, e) for r in b) for b in books for e in envs}
    cases = ticks = old_only = omitted = duplicates = churn = 0
    for a, b in product(books, repeat=2):
        changed = [i for i in slots if a[i] != b[i]]
        x = index[a]
        y = [[i for i in x[k] if i not in changed] +
             [i for i in changed if k in refs[b[i]]] for k in keys]
        # Bucket order can differ after patch. Compare contents.
        assert all(sorted(y[k]) == index[b][k] for k in keys)
        churn += y != index[b]
        for s, t in product(envs, repeat=2):
            cases += 1
            delta = [k for i in slots for k in refs[a[i]] + refs[b[i]]
                     if k < 2 and s[k] != t[k]]
            rows = changed + [i for k in delta for i in x[k] + y[k]]
            hits = list(dict.fromkeys(reversed(rows)))[::-1]
            assert set(hits) == set(changed) | {
                i for i in slots if any(k < 2 and s[k] != t[k]
                                        for k in refs[a[i]] + refs[b[i]])}
            duplicates += len(rows) - len(hits)
            old, ref = table[a, s], table[b, t]
            copy = list(old)
            for i in hits:
                copy[i] = result(b[i], t)
            assert tuple(copy) == ref
            # Two deliberately broken protocols. First, use only old
            # postings without structural edits. Second, even with edits
            # suppress the changed environment key 1 from both indexes.
            short = {i for k in delta for i in x[k]}
            omit = set(changed) | {i for k in delta if k != 1 for i in x[k] + y[k]}
            mismatches = {i for i in slots if old[i] != ref[i]}
            old_only += not mismatches <= short
            omitted += not mismatches <= omit
            queue = sorted([e for e in bells(old, slots) if e[1] not in hits]
                           + bells(copy, hits))
            target = bells(ref, slots)
            # Reconcile first, then tick. Compare multisets, not tie priority.
            for now in (0, 1, 2):
                ticks += 1
                p = 0
                while p < len(queue) and queue[p][0] <= now:
                    p += 1
                assert queue[:p] == sorted(e for e in target if e[0] <= now)
                assert queue[p:] == sorted(e for e in target if e[0] > now)
    assert cases == 6**4 * 3**4 and ticks == 3 * cases
    assert old_only and omitted and duplicates and churn
    print('Watch snapshot pairs', cases, 'reconciled ticks', ticks)
    print('Reordered indexes (book pairs)', churn, 'redundant wake entries', duplicates)
    print('Wrong caches (snapshot pairs): old postings alone', old_only,
          'edits but omit key 1', omitted)


def registers():
    # Two distinct IDs, same participants. Fixed, trusted initial offer
    # (tag 13, parent 0, time 1) per ID. One visible reply per ID.
    # Snapshot now=3. Domain [1,3), fixed capability valid throughout.
    # A reply varies time, tag, price match, parent, sender direction,
    # signature. All other data are admitted in this projection.
    tags = (0, 20, 21, 24)
    choices = list(product((1, 2, 3), tags, (0, 1), (0, 1), (0, 1), (0, 1)))
    masks = list(combinations(range(4), 2))

    def expected(d, x):
        time, tag, diff, parent, other, signed = x
        # Direct classification of the two-packet local histories.
        if time == 2 and parent == other == signed == 1:
            if tag == 20 and not diff:
                return 'assent', d, 1, 3
            if tag == 21 and diff:
                return 'waiting', 1-d, 2, 3
            if tag == 24:
                return 'waiting', d, 1, 3
        return 'hold', d, 1, 2

    packets = {}
    for d, x in product(range(2), choices):
        time, tag, diff, parent, other, signed = x
        packets[d, x] = ((d, 1, 13, d, 0, 0, 1),
                         (d, time, tag, d ^ diff, parent, other, signed))

    def replay(stream):
        state = [('start', 0, 0, 0)] * 2
        for d, time, tag, value, parent, other, signed in stream:
            stage, amount, rev, earliest = state[d]
            state[d] = 'hold', amount, rev, earliest
            if not (signed and earliest <= time < 3 and parent == rev
                    and other == (rev % 2)):
                continue
            if stage == 'start' and tag == 13:
                state[d] = 'waiting', value, rev+1, time+1
            if stage == 'waiting':
                if tag == 20 and amount == value:
                    state[d] = 'assent', amount, rev, time+1
                if tag == 21 and amount != value:
                    state[d] = 'waiting', value, rev+1, time+1
                if tag == 24:
                    state[d] = 'waiting', amount, rev, time+1
        return tuple(state)

    streams = both = one = 0
    for a, b in product(choices, repeat=2):
        local = (expected(0, a), expected(1, b))
        for mask in masks:
            it = (iter(packets[0, a]), iter(packets[1, b]))
            actual = replay(next(it[int(i not in mask)]) for i in range(4))
            assert actual == local
            streams += 1
            count = sum(row[0] == 'assent' for row in actual)
            both += count == 2
            one += count == 1
    assert streams == 192**2 * 6 and both == 6 and one == 2 * 191 * 6
    print('Register reply pairs', len(choices)**2, 'order-preserving streams',
          streams, 'both assent', both, 'exactly one assent', one)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Use python3 -IB check_watch.py')
    watches()
    registers()

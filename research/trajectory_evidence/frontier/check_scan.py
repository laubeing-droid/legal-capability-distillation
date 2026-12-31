#!/usr/bin/env python3
"""Finite statement-scan comparison. Output headerless ASCII CSV on stdout."""
import sys
from itertools import product

ROW = 5


def baseline(word, mask):
    """Check each matching row from zero. Include the visit that rejects."""
    trace = []
    for digit in word:
        trace.append(ROW)
        if digit >= 4:
            return False, trace
        for index in range(digit + 1):
            trace.append(index + 1)
            if not mask & (1 << index):
                return False, trace
    return True, trace


def incremental(word, mask):
    """A cursor belongs to this one immutable mask and one target key."""
    trace = []
    cursor = 0
    for digit in word:
        trace.append(ROW)
        if digit // 4:
            return False, trace
        while cursor <= digit % 4:
            trace.append(cursor + 1)
            if (mask >> cursor) % 2 == 0:
                return False, trace
            cursor += 1
    return True, trace


def encode(trace):
    code = 0
    for token in trace:
        code = code * 10 + token
    return code


def evaluate(word, mask):
    old_ok, old = baseline(word, mask)
    new_ok, new = incremental(word, mask)
    # Independent whole-input condition, including the empty statement.
    width = max(word, default=-1) + 1
    allowed = width <= 4 and mask % (1 << width) == (1 << width) - 1
    assert old_ok == new_ok == allowed
    # Remove only repeated position probes. Never discard row checks.
    trimmed = []
    for token in old:
        if token == ROW or token not in trimmed:
            trimmed.append(token)
    assert trimmed == new
    rows = old.count(ROW)
    before = [x for x in old if x != ROW]
    after = [x for x in new if x != ROW]
    assert after == list(range(1, len(after) + 1)) and len(after) <= 4
    assert rows == len(word) if allowed else 1 <= rows <= len(word)
    old_fee = rows + sum(x * x for x in before)
    new_fee = rows + sum(x * x for x in after) + 1 + rows
    repeats = sum((before.count(x) - 1) * x * x for x in set(before))
    assert old_fee + 1 + rows == new_fee + repeats
    return (int(old_ok), rows, encode(old), encode(new), len(before), len(after),
            old_fee, new_fee)


def records():
    for size in range(4):
        for number, word in enumerate(product(range(8), repeat=size)):
            for mask in range(16):
                yield (size, number, mask) + evaluate(word, mask)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Assertions required')
    for row in records():
        sys.stdout.buffer.write((','.join(map(str, row)) + '\n').encode('ascii'))

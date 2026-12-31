"""Finite differential check of event ordering, including malformed replicas."""
from itertools import chain, product
import sys
from typing import NamedTuple


class Key(NamedTuple):
    tenant: int
    action: int
    item: int
    seq: int
    payload: int


class Event(NamedTuple):
    serial: int
    worker: int
    key: Key
    gen: int
    op: tuple[str, Key, int, int]
    valid: bool
    overhead: int


K = Key(1, 1, 7, 2, 10)
J = Key(1, 2, 7, 2, 20)
FIRST = Event(0, 2, K, 0, ("offer", K, 9, 4), True, 1)
OTHER = Event(1, 8, K, 0, ("offer", K, 9, 7), True, 1)
ALPHABET = (
    FIRST,
    OTHER,
    FIRST._replace(serial=2),
    FIRST._replace(key=J),
    FIRST._replace(key=K._replace(seq=3)),
    FIRST._replace(valid=False),
    FIRST._replace(op=("offer", J, 9, 4)),
    FIRST._replace(overhead=2),
)


def reference(left, right, limit):
    """Pair check, retain first, then compare sorted sequence to the watermark."""
    entries = left + right
    for a in entries:
        for b in entries:
            if a.serial == b.serial and a != b:
                return None
    retained, seen = [], []
    for x in entries:
        if x.serial not in seen:
            seen.append(x.serial)
            retained.append(x)
    retained.sort(key=lambda x: x.serial)
    if [x.serial for x in retained] == list(range(limit)):
        return tuple(retained)
    return None


def indexed(left, right, limit):
    if limit > len(left) + len(right):
        return None
    slots = [None] * limit
    for x in chain(left, right):
        if x.serial >= limit:
            return None
        current = slots[x.serial]
        if current is None:
            slots[x.serial] = x
        elif current != x:
            return None
    return None if None in slots else tuple(slots)


def rows():
    for size in range(4):
        for number, records in enumerate(product(ALPHABET, repeat=size)):
            unique = set(records)
            keys = {x.serial for x in unique}
            for split in range(size + 1):
                left, right = records[:split], records[split:]
                for limit in range(5):
                    before = reference(left, right, limit)
                    after = indexed(left, right, limit)
                    assert before == after
                    complete = len(keys) == len(unique) and keys == set(range(limit))
                    assert complete == (after is not None)
                    if after is None:
                        code = 0
                    else:
                        assert len(after) == limit and set(after) == unique
                        code = 1
                        for i, event in enumerate(after):
                            assert event.serial == i
                            code = code * 10 + ALPHABET.index(event) + 1
                    yield size, number, split, limit, code


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions required")
    for row in rows():
        sys.stdout.buffer.write((",".join(map(str, row)) + "\n").encode("ascii"))

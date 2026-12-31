#!/usr/bin/env python3
"""Independent finite replay of the pre-relay ReceiptGate.inspect contract."""
from itertools import product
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
    op: tuple
    valid: bool = True
    overhead: int = 1


class Slot(NamedTuple):
    gen: int = 0
    mode: str = "free"
    uid: int = 0  # unused when free


def step(k, slot, row):
    if row.key != k or row.gen != slot.gen or not row.valid:
        return "skip"
    if row.op[0] == "offer" and slot.mode == "free":
        _, grant, expiry, _ = row.op
        if k == grant and row.serial <= expiry:
            return "send"
    if slot.mode == "waiting":
        if row.op == ("clear", slot.uid):
            return "failed"
        if row.op == ("confirm", slot.uid):
            return "success"
    return "skip"


def replay(k, prefix):
    """Replay the actual prior steps per queried key, with no echo index."""
    slot = Slot()
    marked = []
    for row in prefix:
        mark = step(k, slot, row)
        marked.append((mark, row))
        if mark == "send":
            slot = Slot(slot.gen, "waiting", row.serial)
        elif mark == "failed":
            slot = Slot(slot.gen + 1)
        elif mark == "success":
            slot = Slot(slot.gen, "sealed", row.serial)
    return slot, marked


def inspect(prefix, suffix):
    for row in suffix:
        tag = row.op[0]
        if tag in ("clear", "confirm"):
            goal = "failed" if tag == "clear" else "success"
            slot, marked = replay(row.key, prefix)
            if step(row.key, slot, row) != goal:
                if not row.valid or not any(
                    m == goal and a.gen == row.gen and a.op == row.op
                    for m, a in marked
                ):
                    return False
        prefix = prefix + (row,)
    return True


k = Key(1, 1, 7, 2, 10)
j = Key(1, 2, 7, 2, 20)


def fire(x, i, w, g, q):
    return Event(i, w, x, g, ("offer", x, 9, q))


def reply(x, i, g, u):
    return Event(i, 8, x, g, ("confirm", u))


first = fire(k, 0, 2, 0, 4)
other = fire(k, 1, 8, 0, 7)
revoke = Event(3, 2, k, 0, ("clear", 0))
retry = fire(k, 5, 8, 1, 5)
yes5 = reply(k, 6, 1, 5)
echo = reply(k, 7, 1, 5)
events = (first, other, Event(2, 2, k, 0, ("timeout",)), revoke,
          Event(4, 8, k, 1, ("restart",)), retry, yes5, echo)


def letter(s, d):
    return (
        fire(j, s, 2, 0, 4), reply(j, s, 0, 0), reply(k, s, 0, 0),
        revoke._replace(serial=s), reply(k, s, 1, 5),
        echo._replace(serial=s, valid=False), reply(k, s, 0, 5),
        Event(s, 8, k, 1, ("clear", 5)),
    )[d]


def attacks():
    assert inspect((), events)
    _, trace = replay(k, events)
    assert [m for m, _ in trace] == [
        "send", "skip", "skip", "failed", "skip", "send", "success", "skip"
    ]
    assert inspect(events, (revoke._replace(serial=8, worker=7, overhead=9),))
    assert inspect(events, (reply(k, 8, 1, 5),))
    for bad in (reply(k, 8, 0, 0), reply(k, 8, 0, 5), reply(j, 8, 1, 5),
                letter(8, 5), letter(8, 7), reply(k._replace(seq=3), 8, 1, 5)):
        assert not inspect(events, (bad,))
    suffix = (fire(k, 3, 8, 1, 5), reply(k, 4, 1, 3))
    a = (first, other, revoke._replace(serial=2)) + suffix
    b = (first._replace(valid=False), other, Event(2, 2, k, 0, ("clear", 1))) + suffix
    assert inspect((), a) and inspect((), b)
    assert replay(k, a)[0] == replay(k, b)[0] == Slot(1, "sealed", 4)
    late = (revoke._replace(serial=5),)
    assert inspect(a, late) and not inspect(b, late)
    fake = (reply(k, 0, 0, 0),)
    assert not inspect(fake, (reply(k, 1, 0, 0),))
    tail = (other, reply(k, 2, 0, 1))
    assert inspect(fake, tail) and not inspect((), fake + tail)


def rows():
    for p in (0, 1, 4, 6, 7, 8):
        prefix = events[:p]
        for m in range(4):
            for n, digits in enumerate(product(range(8), repeat=m)):
                suffix = tuple(letter(p + i, d) for i, d in enumerate(digits))
                ok = inspect((), prefix + suffix)
                assert ok == inspect(prefix, suffix)
                yield p, m, n, int(ok)


if __name__ == "__main__":
    attacks()
    for row in rows():
        print(*row, sep=",")

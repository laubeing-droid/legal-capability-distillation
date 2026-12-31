#!/usr/bin/env python3
"""Five-position synthetic ActionBank comparison. Emit CSV bytes only."""
import sys
from itertools import product
from typing import NamedTuple

A = (1, 1, 1, 0, 5)
B = (1, 2, 1, 0, 6)
SKIP, SEND, FAILED, SUCCESS = range(4)
# Each letter specifies key, generation, operation, referenced offer serial.
ALPHABET = (
    (A, 0, 'offer', None), (A, 0, 'offer', None),
    (B, 0, 'offer', None), (A, 0, 'clear', 0),
    (A, 0, 'confirm', 0), (A, 1, 'offer', None),
    (A, 1, 'confirm', 3), (A, 0, 'restart', None),
)


class Frame(NamedTuple):
    serial: int
    worker: int
    key: tuple
    generation: int
    operation: str
    uid: object
    grant: object
    expiry: int
    quoted: int
    valid: bool
    overhead: int


def frame(position, symbol):
    key, gen, op, uid = ALPHABET[symbol]
    offer = op == 'offer'
    return Frame(position, symbol, key, gen, op, uid, key if offer else None,
                 8 if offer else 0, 5 if offer else 0, True, 1)


class Account:
    """One shared slot per key. Worker identity is not part of slot identity."""
    def __init__(self):
        self.gen = 0
        self.pending = None
        self.sealed = None
        self.quoted = 0
        self.marks = []
        self.gens = []

    def post(self, event):
        if event.generation != self.gen or not event.valid or self.sealed is not None:
            return SKIP
        if event.operation == 'offer':
            if (event.key != event.grant or event.serial > event.expiry
                    or self.pending is not None):
                return SKIP
            self.pending = event.serial
            self.quoted += event.quoted
            self.gens.append(event.generation)
            return SEND
        if self.pending is None or event.uid != self.pending:
            return SKIP
        if event.operation == 'clear':
            self.pending = None
            self.gen += 1
            return FAILED
        if event.operation == 'confirm':
            self.pending = None
            self.sealed = event.serial
            return SUCCESS
        return SKIP

    @property
    def opened(self):
        return int(self.pending is not None)

    def check(self):
        assert self.marks.count(FAILED) == self.gen
        assert self.marks.count(SUCCESS) == int(self.sealed is not None)
        assert self.marks.count(SEND) == self.gen + self.opened + self.marks.count(SUCCESS)
        assert self.gens == list(range(len(self.gens)))


def evaluate(word):
    bank = {A: Account(), B: Account()}
    encoded = 0
    for i, letter in enumerate(word):
        event = frame(i, letter)
        for key, slot in bank.items():
            mark = slot.post(event) if event.key == key else SKIP
            slot.marks.append(mark)
        encoded = 4 * encoded + bank[A].marks[-1]
    a, b = bank[A], bank[B]
    a.check()
    b.check()
    return (a.marks.count(SEND), a.marks.count(FAILED), a.marks.count(SUCCESS),
            a.opened, a.gen, b.marks.count(SEND), b.opened,
            a.quoted + b.quoted, encoded)


def rows():
    words = product(range(len(ALPHABET)), repeat=5)
    for index, word in enumerate(words):
        yield (index,) + evaluate(word)


if __name__ == '__main__':
    for row in rows():
        sys.stdout.buffer.write((','.join(map(str, row)) + '\n').encode('ascii'))

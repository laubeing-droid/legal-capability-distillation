"""Offline ner-cn-v3 WordPiece and offset BIO projection (Python code points)."""

import re
import unicodedata as ud
from operator import index
from pathlib import Path


_SPECIAL = re.compile(r"\[(?:PAD|UNK|CLS|SEP|MASK)\]")
_CJK = ((0x4E00, 0x9FFF), (0x3400, 0x4DBF), (0x20000, 0x2A6DF),
        (0x2A700, 0x2B73F), (0x2B740, 0x2B81F), (0x2B820, 0x2CEAF),
        (0xF900, 0xFAFF), (0x2F800, 0x2FA1F))
LABELS = ("O", "B-PER", "I-PER", "B-ORG", "I-ORG", "B-address", "I-address")


class _InlineSpecial(tuple):
    """Literal [CLS]/[SEP] retain their source span, but are skipped in BIO."""


def _basic(text, start, end):
    run = []
    for pos in range(start, end):
        ch = text[pos]
        cp, cat = ord(ch), ud.category(ch)
        space = ch in " \t\n\r" or cat.startswith("Z")
        if not space and (cp == 0xFFFD or cat in ("Cc", "Cf")):
            continue
        isolated = (cat.startswith("P") or 33 <= cp <= 47 or 58 <= cp <= 64
                    or 91 <= cp <= 96 or 123 <= cp <= 126
                    or any(lo <= cp <= hi for lo, hi in _CJK))
        if space or isolated:
            if run:
                yield run
                run = []
            if space:
                continue
        for unit in ud.normalize("NFD", ch.lower()):
            if ud.category(unit) != "Mn":
                run.append((unit, pos))
        if isolated and run:
            yield run
            run = []
    if run:
        yield run


class Codec:
    def __init__(self, vocab_path):
        lines = Path(vocab_path).read_bytes().decode("utf-8").split("\n")
        self.vocab = {w: i for i, line in enumerate(lines) if (w := line.removesuffix("\r"))}
        if not all(t in self.vocab for t in ("[CLS]", "[SEP]", "[UNK]", "[PAD]", "[MASK]")):
            raise ValueError("incomplete WordPiece vocabulary")

    def _pieces(self, run):
        word = "".join(unit for unit, _ in run)
        bounds = (run[0][1], run[-1][1] + 1)
        if word in self.vocab:
            return [(self.vocab[word], bounds)]
        unknown = [(self.vocab["[UNK]"], bounds)]
        if len(word.encode("utf-16-le")) > 200:
            return unknown
        pieces = []
        start = 0
        while start < len(word):
            prefix = "##" if start else ""
            for end in range(len(word), start, -1):
                token_id = self.vocab.get(prefix + word[start:end])
                if token_id is not None:
                    pieces.append((token_id, (run[start][1], run[end - 1][1] + 1)))
                    start = end
                    break
            else:
                return unknown
        return pieces

    def encode(self, text, max_length=None):
        """Return (token_ids, offsets). No truncation unless explicitly requested."""
        if max_length is not None and max_length < 2:
            raise ValueError("max_length must include CLS and SEP")
        pieces = [(self.vocab["[CLS]"], (0, 0))]
        cursor = 0
        for match in _SPECIAL.finditer(text):
            for run in _basic(text, cursor, match.start()):
                pieces.extend(self._pieces(run))
            token = match.group()
            span = match.span()
            if token in ("[CLS]", "[SEP]"):
                span = _InlineSpecial(span)
            pieces.append((self.vocab[token], span))
            cursor = match.end()
        for run in _basic(text, cursor, len(text)):
            pieces.extend(self._pieces(run))
        if max_length is not None:
            del pieces[max_length - 1:]
        pieces.append((self.vocab["[SEP]"], (0, 0)))
        return [i for i, _ in pieces], [span for _, span in pieces]


def decode(labels, offsets, *, with_review=False, token_ids=None):
    """Project BIO to exact spans. For serialized offsets supply ner-cn-v3 token_ids."""
    if len(labels) != len(offsets) or (token_ids is not None and len(token_ids) != len(labels)):
        raise ValueError("unaligned BIO inputs")
    spans = []
    current = None
    for i, (label, pair) in enumerate(zip(labels, offsets)):
        tag = index(label)
        if not 0 <= tag < len(LABELS):
            raise ValueError("invalid ner-cn-v3 label")
        start, end = map(index, pair)
        if (start, end) == (0, 0) or isinstance(pair, _InlineSpecial):
            continue
        if token_ids is not None and token_ids[i] in (101, 102):
            continue
        if start < 0 or end <= start:
            raise ValueError("invalid piece offsets")
        if tag == 0:
            current = None
            continue
        kind = LABELS[tag][2:]
        inside = tag % 2 == 0
        if inside and current is not None and current["label"] == kind:
            current["end"] = end
        else:
            current = {"start": start, "end": end, "label": kind}
            if inside and with_review:
                current["reviewRequired"] = True
            spans.append(current)
    return spans

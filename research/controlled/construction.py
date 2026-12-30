"""Finite checks of the non-NER paper example. All numbers are exact rationals."""
from fractions import Fraction as F
from itertools import product, combinations
import json

from signals import inv, check


def dot(a, b):
    return sum(x*y for x, y in zip(a, b, strict=True))


def mv(m, v):
    return tuple(dot(row, v) for row in m)


def relu(x):
    return max(0, x)


def recover(scores):
    u, v = scores
    d = u-v
    h = relu(d)/F(4)
    return u-2*h, v+h


def verify():
    # Left and right affine pieces from the stipulated mathematical teacher.
    left = ((1, 0, 0, 0), (0, 1, 0, 0))
    right = ((3, -2, 0, 0), (-1, 2, 0, 0))
    jump = tuple(tuple(y-x for x, y in zip(a, b, strict=True))
                 for a, b in zip(left, right, strict=True))
    n = (1, -1, 0, 0)
    w = tuple(r[0] for r in jump)
    check(all(tuple(t*j for j in n) == row for t, row in zip(w, jump)), "hinge")
    transition = ((1, 0, 1, 0), (0, 1, 0, 0), (0, 0, 0, 0), (0, 0, 0, 1))
    rows = [*left, *right]
    post = [mv(tuple(zip(*transition)), r) for r in rows]
    check(all(r[3] == 0 for r in rows + post), "unused coordinate")
    det, _ = inv([r[:3] for r in (rows[0], rows[1], post[0])])

    def teacher(x):
        return mv(right if x[0] > x[1] else left, x)

    def extracted(z):
        a, b, c = (relu(i)-relu(-i) for i in z)
        h = relu(a-b)
        return (a+w[0]*h, b+w[1]*h), (a+c, b, 0)

    grid = [F(i, 2) for i in range(-3, 4)]
    count = 0
    worst = F(0)
    for x in product(grid, repeat=4):
        z = x[:3]
        update = mv(transition, x)
        first, z1 = extracted(z)
        second, z2 = extracted(z1)
        check((first, second) == (teacher(x), teacher(update)), "two outputs")
        check(z1 == update[:3] == z2, "transition")
        a, b = recover(first)
        c = recover(second)[0] - a
        check((a, b, c) == z, "recovered quotient")
        # Explicit quantizer on [-3/2,3/2], unit step, ties-to-even.
        approx, _ = extracted(extracted(tuple(round(v) for v in z))[1])
        worst = max(worst, max(abs(i-j) for i, j in zip(approx, second)))
        count += 1
    check(worst == 4, "sharp error on this grid")

    now, nxt = extracted((0, 1, 2))
    later, _ = extracted(nxt)
    check(now == extracted((0, 1, 0))[0] == (0, 1) and later == (4, 0), "delay")
    changed, _ = extracted((2+F(1, 2), 1+F(1, 4), 0))
    check(changed == (5, 0), "protected output")
    # Pairwise compatibility does not give a common acceptable terminal output.
    sets = [{0, 1}, {1, 2}, {0, 2}]
    check(all(a & b for a, b in combinations(sets, 2)) and not set.intersection(*sets),
          "three-way incompatibility")
    check(min(len(chosen) for size in range(1, 4)
              for chosen in combinations(range(3), size)
              if all(s.intersection(chosen) for s in sets)) == 2, "hitting number")
    return {"kind": "paper construction only", "hinge_normal": n, "jump_coefficients": w,
            "rank_now": 2, "rank_one_step": 3, "three_by_three_det": int(det),
            "rational_grid_points": count, "unit_rounding_max_abs_on_grid": str(worst),
            "before": now, "after": later, "protected_edit": [str(x) for x in changed],
            "conflict_graph_colors": 1, "minimum_acceptable_messages": 2}


if __name__ == "__main__":
    print(json.dumps(verify(), indent=2, sort_keys=True))

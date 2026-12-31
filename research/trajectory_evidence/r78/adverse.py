"""Independent finite arithmetic for the frozen public claims. No host calls."""
from fractions import Fraction as Q
from itertools import product
from math import ceil


def fees():
    # Unnormalised sums. No appeal to a second population or an inferred price.
    cases = 0
    errors = [0, 0]
    for p, q, m, n, a, b, f, g in product(
            range(1, 6), range(1, 6), range(6), range(6),
            range(1, 4), range(1, 4), (0, 1), (0, 1)):
        w = a + b
        rate = Q(a*f+b*g, w)
        primary = Q(m*a+n*b, w)
        baseline = Q(a*p+b*q, w)
        spent = Q((m+f*p)*a+(n+g*q)*b, w)
        extra = Q(f*a*p+g*b*q, w)
        assert spent == primary + extra
        if rate:
            assert rate * Q(a*f*p+b*g*q, a*f+b*g) == extra
        else:
            assert extra == 0
        printed = primary / baseline + rate < 1
        actual = spent < baseline
        assert actual == ((primary+extra) / baseline < 1)
        if extra == rate * baseline:
            assert actual == printed
        errors[0] += printed and not actual
        errors[1] += actual and not printed
        cases += 1
    print("cost grid, false passes, false rejections:", cases, *errors)
    assert all(errors)
    for primary, mask in ((1, (0, 1)), (3, (1, 0))):
        costs = [1, 9]
        old = Q(primary, 5) + Q(1, 2)
        new = Q(sum(primary+x*y for x, y in zip(mask, costs)), 10)
        print("cost ratios, printed vs realised:", old, new)


def classify(center, radius):
    answers = {int(z <= 200) for z in (center-radius, center+radius)}
    return answers.pop() if len(answers) == 1 else None


def calibration():
    total = 0
    for n in range(1, 13):
        for m, k, s, e in product(range(n+1), range(1, n+1), range(1, 6), range(1, 13)):
            # Directly order rational residuals, with no ceiling on the residual.
            cal = sorted([Q(200, e)]*m + [Q(0)]*(n-m))
            q = cal[n-k]
            got = (classify(100, ceil(q*s)), classify(300, ceil(q*e)))
            if m < k:
                assert got == (1, 0)
            else:
                assert got == ((None if e < 2*s else 1), None)
            total += 1
    print("ordered calibration checks:", total)
    split = [t for t in range(99, 202) if (100 <= t) != (200 <= t)]
    assert split == list(range(100, 200))
    print("split first/last:", split[0], split[-1])


def identification():
    for k in range(2, 11):
        n = 2**k
        def query(i, z):
            if z == 0:
                return i <= k
            return i == z-1 if i <= k else i <= z-1

        survivors = [i for i in range(1, n+1) if query(i, 0)]
        assert survivors == list(range(1, k+1))
        largest = []
        for z in range(n+2):
            y = sum(query(i, z) for i in survivors)
            largest.append(max(y, k-y))
        # All greater query indices give the same response on this group.
        assert min(largest) == k-1
        worst = 0
        for target in range(1, n+1):
            used = 1
            if query(target, 0):
                for i in range(k, 0, -1):
                    used += 1
                    if query(target, i+1):
                        ans = i
                        break
            else:
                l, r = 1, n
                while l < r:
                    mid = (l+r)//2
                    used += 1
                    if query(target, mid+1):
                        r = mid
                    else:
                        l = mid+1
                ans = l
            assert ans == target
            worst = max(worst, used)
        assert worst == k+1
    print("mixed queries, k=2..10, last H, worst calls, retained:", n, worst, min(largest))


def readout(active, coeff, kv, prefix, fresh, output):
    # Add each position individually instead of using the triangular formula.
    size = prefix + fresh
    count = sum(prefix+i+1 for i in range(fresh)) + sum(size+i+1 for i in range(output))
    read = sum(size+i for i in range(output))
    return (2*active*(fresh+output) + coeff*count,
            (1+output)*active + kv*(prefix+fresh+output+read))


def physical():
    exact = readout(20*10**9, 4*60*4096, 10**5, 0, 16500, 400)
    rounded = readout(20*10**9, 10**6, 10**5, 0, 16500, 400)
    small = readout(8*10**9, 300000, 60000, 0, 16000, 50)
    window = readout(8*10**9, 300000, 60000, 0, 128, 10)
    primary = tuple(x + Q(y, 5) for x, y in zip(small, window))
    assert exact == (816391333888000, 8689670000000)
    assert primary == (295884957960000, 474654056000)
    print("synthetic teacher, literal coefficient, operations/bytes:", *exact)
    print("synthetic teacher, rounded coefficient, operations/bytes:", *rounded)
    print("synthetic main plus 1/5 window, operations/bytes:", *primary)
    print("KV terms, one window:", (window[1]-11*8*10**9)//60000)

    # Explicit extra choices. All execution times here are dimensioned model
    # estimates, under a mean-preserving 4% callback and zero launch burden.
    def model(count, combine):
        return combine((Q(count[0], 400*10**12), Q(count[1], 2000*10**9)))

    for combine in (sum, max):
        t = model(rounded, combine) + Q(36, 100)
        s = model(small, combine) + model(window, combine)/5 + Q(245, 1000)
        all_in = s + t/25
        print("hypothetical seconds", combine.__name__, f"{float(t):.10f}", f"{float(all_in):.10f}")
        if combine == max:
            pooled = model(primary, combine) + Q(245, 1000) + t/25
            assert pooled < all_in
            print("hypothetical seconds, pooled max:", f"{float(pooled):.10f}")


if __name__ == "__main__":
    fees()
    calibration()
    identification()
    physical()

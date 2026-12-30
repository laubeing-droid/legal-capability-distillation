"""Check the supplied finite witnesses, independent of the generating programs.
Only the standard library, cut_result.json, and frozen teacher dev outputs are read.
Run: python3 -B research/capacity/independent.py | cmp - research/capacity/independent.json
"""
from fractions import Fraction
from hashlib import sha256
from io import BytesIO
from itertools import combinations, permutations, product
import json
from math import prod
from pathlib import Path
from struct import unpack_from
from zipfile import ZipFile

HERE = Path(__file__).resolve().parent
RAW = "df32f95601617bbb3199a6c0cde6eb7c9c3d22def91a66f44aba726f90977133"


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def ticks(word):
    """Exact binary32 in units of 2**(-149), using integer fields only."""
    exp = (word >> 23) & 255
    require(exp < 255, "nonfinite")
    frac = word & ((1 << 23) - 1)
    units = frac if not exp else ((1 << 23) + frac) << (exp - 1)
    return -units if word >> 31 else units


def points():
    with ZipFile(HERE.parents[1]/"ner4/results/receipts.zip") as z:
        raw = z.read("devrun/teacher/raw.npz")
        meta = json.loads(z.read("devrun/teacher/cost.json"))
    require(sha256(raw).hexdigest() == RAW == meta["raw"], "teacher dev pin")
    require(meta["name"] == "teacher" and meta["stage"] == "dev", "scope")
    with ZipFile(BytesIO(raw)) as z:
        full, lengths = z.read("direct.npy"), z.read("direct_sizes.npy")
    # Exact archive pin fixes v1 NPY headers to 128 bytes and the two shapes.
    require(len(full) == 128+958*28 and len(lengths) == 128+24*8, "shape")
    sizes = unpack_from("<24q", lengths, 128)
    require(sum(sizes) == 958 and min(sizes) >= 3, "boundaries")
    selected = []
    offset = 0
    for n in sizes:
        for i in range(offset+1, offset+n-1):
            row = [ticks(v) for v in unpack_from("<7I", full, 128+28*i)]
            selected.append([v-row[0] for v in row[1:]])
        offset += n
    # Remove common factors of two in the contrasts themselves.
    factor = min(abs(v) & -abs(v) for row in selected for v in row if v)
    scale, remainder = divmod(1 << 149, factor)
    require(remainder == 0 and len(selected) == 910 == meta["direct_tokens"], "scale")
    return [[v//factor for v in row] for row in selected], scale


def bits(n):
    k = 0
    while (1 << k) < n:
        k += 1
    return k


def finite(rows, scale, cert):
    e = Fraction(cert["epsilon"])
    twice = 2 * e * scale
    witness = cert["witness"]
    cover = cert["cover"]
    require(sorted(i for group in cover for i in group) == list(range(len(rows))), "partition")
    require(all(0 <= i < len(rows) for i in witness), "index")
    separation = min(max(abs(x-y) for x,y in zip(rows[i], rows[j]))
                     for i,j in combinations(witness, 2))
    require(separation > twice, "common-code exclusion")
    # Construct each admissible readout directly, using doubled midpoint coordinates.
    worst = 0
    for group in cover:
        require(group, "empty code")
        center2 = [min(col)+max(col) for col in zip(*(rows[i] for i in group))]
        worst = max(worst, max(abs(2*x-c) for i in group for x,c in zip(rows[i],center2)))
    require(worst <= twice, "out-of-budget readout")
    lower, upper = len(witness), len(cover)
    require([lower,upper] == cert["codes"] and lower <= upper, "code count")
    b = bits(lower)
    require(b == bits(upper) and [b,b] == cert["bits"], "bit sandwich")
    return dict(epsilon=str(e), minimum_separation=str(Fraction(separation,scale)),
                cover_error=str(Fraction(worst,2*scale)), code_range=[lower,upper],
                fixed_bits=b, pairs=lower*(lower-1)//2)


def det(matrix):
    """Leibniz expansion on integer entries. No pivoting or inversion."""
    n = len(matrix)
    value = 0
    for p in permutations(range(n)):
        odd = sum(p[i] > p[j] for i,j in combinations(range(n),2)) % 2
        term = prod(matrix[i][p[i]] for i in range(n))
        value += -term if odd else term
    return value


def affine(rows, scale, cert):
    # A = [1, y], B = [1, scale*y].  C is the cofactor matrix of B.
    # A^(-T)(0,t) = scale*C(0,t)/det(B).
    # The dual maximization uses 64 slope signs, instead of 128 residual signs.
    ids = cert["indices"]
    require(len(ids)==7 and all(0<=i<len(rows) for i in ids), "minor")
    B = [[1]+rows[i] for i in ids]
    D = det(B)
    require(D != 0, "zero determinant")
    C = [[(-1)**(i+j)*det([r[:j]+r[j+1:] for r in B[:i]+B[i+1:]])
          for j in range(7)] for i in range(7)]
    for i,j in product(range(7),repeat=2):
        require(sum(B[k][i]*C[k][j] for k in range(7)) == D*(i==j), "cofactor identity")
    dual = max(sum(abs(sum(a*b for a,b in zip(row[1:],t))) for row in C)
               for t in product((-1,1),repeat=6))
    M = Fraction(scale*dual, abs(D))
    require(M == Fraction(cert["inverse_norm"]) and 1/M == Fraction(cert["radius"]), "dual")
    signs = cert["cube_vertex"]
    require(len(signs)==7 and set(signs) <= {-1,1}, "residual vertex")
    coef = [sum(r[j]*s for r,s in zip(C,signs)) for j in range(7)]
    require(sum(map(abs,coef[1:])) == dual, "primal attainment")
    require(cert["minimum_width_below_radius"] == 6, "dimension")
    # Move all seven points to one hyperplane by altering contrasts only.
    # In B units the displacement is -s_i D sign(coef_j)/dual for j>=1.
    for row,s in zip(B,signs):
        shifted = [dual] + [v*dual - s*D*((w>0)-(w<0)) for v,w in zip(row[1:],coef[1:])]
        require(sum(a*b for a,b in zip(shifted,coef)) == 0, "hyperplane")
        require(max(abs(x*dual-y) for x,y in zip(row,shifted)) == abs(D), "attainment")
    return dict(indices=ids, integer_scale=scale, determinant=D, dual_sign_patterns=64,
                exact_radius=str(1/M), shared_affine_width_for_strictly_smaller_error=6)


def main():
    cert = json.loads((HERE/"cut_result.json").read_bytes())
    rows, scale = points()
    require(cert["teacher_raw"]==RAW and cert["active"]==len(rows), "identity")
    require([v["epsilon"] for v in cert["bounds"]]==["0","1/64","1/8","1/4","1/2","1","2"], "grid")
    return dict(teacher_dev_sha256=RAW, active=len(rows),
                partition=[finite(rows,scale,line) for line in cert["bounds"]],
                hyperplane=affine(rows,scale,cert["affine"]))


if __name__ == "__main__":
    print(json.dumps(main(),sort_keys=True,indent=2))

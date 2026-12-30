"""Finite mathematical certificates on archived, unlabeled *development* emissions.
All comparisons and geometry are exact integer or rational arithmetic. No model evaluation.
"""
from fractions import Fraction as Q
from itertools import product
import io, json, math, zipfile
from path_check import ROOT, SOURCE, sha, check, array

FROZEN = "bb7035e69e9102ca0ff7a7cf1f4a7dca609ea8c649d200b8d4ba64b55f8b0635"
TEACHER = "22182b3d3b7230ddd0a52eb4762a091466ca0493caa6e4547b465d43fde0546f"


def teacher():
    check(sha(SOURCE.read_bytes()) == FROZEN, "receipt digest")
    with zipfile.ZipFile(SOURCE) as outer:
        meta = json.loads(outer.read("devrun/teacher/cost.json"))
        raw = outer.read("devrun/teacher/raw.npz")
    check(meta["sha"] == TEACHER and meta["stage"] == "dev" and meta["raw"] == sha(raw), "teacher provenance")
    with zipfile.ZipFile(io.BytesIO(raw)) as ar:
        rows = array(ar, "direct", "<f4", (958, 7), "<7f")
        sizes = [n for n, in array(ar, "direct_sizes", "<i8", (24,), "<q")]
    scale = max(v.as_integer_ratio()[1] for row in rows for v in row)
    points = []
    k = 0
    for n in sizes:
        for row in rows[k+1:k+n-1]:
            vals = [int(v*scale) for v in row]
            points.append(tuple(v-vals[0] for v in vals[1:]))
        k += n
    check(k == len(rows) and len(points) == 910, "active tokens")
    return points, scale, sha(raw)


def distances(x):
    return [[max(abs(a-b) for a,b in zip(u,v)) for v in x] for u in x]


def bounds(d, scale, eps):
    # In L-infinity a set of diameter <= 2 eps has an eps-center (box midpoint).
    threshold = 2 * eps * scale
    n = len(d)
    neighbors = [{j for j,v in enumerate(row) if v <= threshold} for row in d]
    todo = set(range(n))
    pack = []
    while todo:
        i = min(todo, key=lambda j:(len(neighbors[j] & todo),j))
        pack.append(i)
        todo.difference_update(neighbors[i])
    groups = []
    allowed = []
    for i in sorted(range(n), key=lambda j:(len(neighbors[j]),j)):
        index = next((k for k,s in enumerate(allowed) if i in s),None)
        if index is None:
            allowed.append(neighbors[i].copy())
            groups.append([i])
        else:
            allowed[index].intersection_update(neighbors[i])
            groups[index].append(i)
    check(all(d[i][j] > threshold for k,i in enumerate(pack) for j in pack[:k]), "packing")
    check(sorted(i for g in groups for i in g)==list(range(n)), "partition")
    check(all(d[i][j] <= threshold for g in groups for i in g for j in g), "cover")
    m, c = len(pack), len(groups)
    check(m <= c, "bounds")
    return dict(epsilon=str(eps), codes=[m,c], bits=[(m-1).bit_length(),(c-1).bit_length()],
                witness=pack, cover=groups)


def affine(x,scale):
    # Choose a single affinely independent minor by exact pivoting. This
    # constructs a witness, without optimizing a teacher or a student.
    ids = [0]
    residual = [[Q(a-b) for a,b in zip(r,x[0])] for r in x]
    for j in range(6):
        k = max(range(len(x)), key=lambda i:abs(residual[i][j]))
        check(residual[k][j]!=0, "affine pivot")
        ids.append(k)
        pivot = [v/residual[k][j] for v in residual[k]]
        residual = [[v-row[j]*p for v,p in zip(row,pivot)] for row in residual]
    A = [[Q(1)]+[Q(v,scale) for v in x[i]] for i in ids]
    aug = [r+[Q(k==i) for k in range(7)] for i,r in enumerate(A)]
    for i in range(7):
        k = next(k for k in range(i,7) if aug[k][i])
        aug[i],aug[k] = aug[k],aug[i]
        aug[i] = [v/aug[i][i] for v in aug[i]]
        for k in range(7):
            if k!=i:
                aug[k] = [a-aug[k][i]*b for a,b in zip(aug[k],aug[i])]
    inv = [r[7:] for r in aug]
    def mul(row,col):
        return sum(a*b for a,b in zip(row,col))
    check(all(mul(row,col)==int(i==j) for i,row in enumerate(A)
              for j,col in enumerate(zip(*inv))),"inverse")
    def normal(sign):
        return [mul(row,sign) for row in inv]
    M, s = max((sum(map(abs,normal(v)[1:])),v) for v in product((-1,1),repeat=7))
    eps = 1/M
    line = normal(s)
    direction = [Q(0)]+[Q((v>0)-(v<0)) for v in line[1:]]
    for row,sgn in zip(A,s):
        projected = [a-sgn*eps*u for a,u in zip(row,direction)]
        check(mul(projected,line)==0 and max(abs(a-b) for a,b in zip(projected,row))==eps,
              "threshold hyperplane")
    return dict(indices=ids, cube_vertex=s, inverse_norm=str(M), radius=str(eps),
                radius_display=float(eps), minimum_width_below_radius=6)


def empirical():
    results = ROOT/"ner4/results"
    report = json.loads((results/"diagnosis.json").read_bytes())["models"]
    data = {}
    for arm in ("tune","lex-8","long-8","wide-8"):
        folder = ROOT/"ner/results/tune" if arm=="tune" else results/arm
        m = json.loads((folder/"manifest.json").read_bytes())
        data[arm] = dict(N=m["parameter_count"], model_bytes=m["files"]["s1.onnx"]["bytes"],
                         brier=report[arm]["raw"]["brier"])
    a,b,c,d = data.values()
    check(a["N"]==b["N"] and a["brier"]!=b["brier"], "equal N")
    check(c["N"]<d["N"] and c["brier"]<d["brier"], "reversal")
    # Lower bounds on sup residual, not statistical confidence limits.
    return dict(anchors=data, equal_size_floor=(a["brier"]-b["brier"])/2,
                monotone_pair_floor=(d["brier"]-c["brier"])/2)


if __name__=="__main__":
    points, scale, digest = teacher()
    dist = distances(points)
    cert = [bounds(dist,scale,e) for e in (Q(0),Q(1,64),Q(1,8),Q(1,4),Q(1,2),Q(1),Q(2))]
    print(json.dumps(dict(teacher_raw=digest, active=len(points), common_scale=scale,
                          bounds=cert, affine=affine(points,scale), empirical=empirical()),
                     separators=(",",":"),sort_keys=True,allow_nan=False))

#!/usr/bin/env python3
"""Exact check of a rational binary local model."""
# version 0.10 - Use rounded rational coordinates, exhaustive support planes and a Frobenius remainder.
import argparse
from fractions import Fraction
import gzip
import hashlib
import json
from math import isqrt
from pathlib import Path
import numpy as np

DIRECTORY = Path(__file__).resolve().parent
HASH = "0fb3c2679da70984661caf28b1f2928a27bdce668cd3eeb8f3ddb02dca9dd7a6"
SCALE = 10**12
COUNT = 721
MASS = 10**12
INRADIUS_SQ = Fraction(996557, 1000000)
NOISE = Fraction(8, 10000)
LOCAL = Fraction(6918, 10000)
CLAIM = Fraction(6888, 10000)


def require(test, message):
    if not test:
        raise ValueError(message)


def source():
    packed = (DIRECTORY / "data/cert_q5_f12_6918.json.gz").read_bytes()
    require(hashlib.sha256(packed).hexdigest() == HASH, "certificate digest")
    return json.loads(gzip.decompress(packed))


def times(pair, factor):
    # a+b sqrt(5) multiplied by m+n sqrt(5)
    a0, a1 = pair
    m0, m1 = factor
    return a0*m0 + 5*a1*m1, a0*m1 + a1*m0


def reflect(coords):
    normal = ((-2, 0), (-1, 1), (-1, -1))
    parts = [times(coord, fact) for coord, fact in zip(coords, normal, strict=True)]
    proj = tuple(sum(column)/8 for column in zip(*parts))
    return tuple((a0-b0, a1-b1) for (a0,a1), (b0,b1) in
                 zip(coords, [times(proj, fact) for fact in normal], strict=True))


def opposite(coord):
    return -coord[0], -coord[1]


def neighbors(coords):
    first, second, third = coords
    return ((opposite(first), second, third), (first, second, opposite(third)),
            reflect(coords))


def seeds(specs):
    points = set()
    for row in specs:
        factor = Fraction(row["s_den"], 2*row["c_den"]*row["s_num"])
        aa, bb, cc = row["c_nums"]
        initial = ((2*aa, 0), (aa+2*bb+3*cc, aa+cc), (2*cc, 0))
        origin = tuple((a0*factor,a1*factor) for a0,a1 in initial)
        orbit = closure(origin, neighbors, 120)
        require(len(orbit) == row["orbit_size"], "seed orbit")
        points.update(orbit)
    return points


def closure(start, step, size):
    seen, pending = {start}, [start]
    while pending:
        for candidate in step(pending.pop()):
            if candidate not in seen:
                seen.add(candidate)
                pending.append(candidate)
                require(len(seen) <= size, "orbit size")
    return seen


def coordinate_data(specs):
    raw = seeds(specs)
    root = Fraction(isqrt(5*10**60), 10**30)
    def integer(point):
        return tuple(round(SCALE*(a0+root*a1)) for a0,a1 in point)
    half = sorted(row for row in raw if integer(row) > (0,0,0))
    require(len(half) == COUNT and len(raw) == 2*COUNT, "point count")
    full = half + [tuple(map(opposite, row)) for row in half]
    require(set(full) == raw, "antipodes")
    vertices = [integer(row) for row in full]
    require(len(set(vertices)) == 2*COUNT, "repeated point")
    return vertices, permutations(full)


def permutations(full):
    index = {row: pos for pos,row in enumerate(full)}
    maps = list(zip(*[tuple(index[other] for other in neighbors(row)) for row in full]))
    def step(order):
        return [tuple(action[item] for item in order) for action in maps]
    group = closure(tuple(range(2*COUNT)), step, 120)
    require(len(group) == 120, "signed permutation family")
    for order in group:
        require(sorted(item % COUNT for item in order[:COUNT]) == list(range(COUNT)),
                "not a permutation")
    return sorted(group)


def vector_normal(vertices, face):
    base, left, right = [vertices[item] for item in face]
    aa, bb, cc = [x1-x0 for x0,x1 in zip(base, left)]
    dd, ee, ff = [x1-x0 for x0,x1 in zip(base, right)]
    normal = (bb*ff-cc*ee, cc*dd-aa*ff, aa*ee-bb*dd)
    offset = sum(uu*vv for uu,vv in zip(base,normal))
    if offset < 0:
        return tuple(-item for item in normal), -offset
    return normal, offset


def check_face(vertices, face, radius):
    (aa,bb,cc), offset = vector_normal(vertices, face)
    require(offset > 0, "flat face")
    square = aa*aa+bb*bb+cc*cc
    require(offset**2 * radius.denominator >= square*SCALE**2 * radius.numerator,
            "inradius too small")
    for pos,(xx,yy,zz) in enumerate(vertices):
        if pos not in face:
            require(aa*xx+bb*yy+cc*zz < offset, "not a strict facet")


def coverage(vertices, group, representatives):
    faces = {tuple(sorted(order[ii] for ii in triple)) for triple in representatives
             for order in group}
    require(len(faces) == 2*len(vertices)-4, "Euler facet count")
    for face in faces:
        require(len(face) == len(set(face)) == 3, "bad triangle")
        check_face(vertices, face, INRADIUS_SQ)
    print("strict facets", len(faces), "r^2 >=", INRADIUS_SQ, flush=True)
    return min(faces)


def signs(names):
    packed = np.array([list(bytes.fromhex(label)) for label in names], dtype=np.uint8)
    bits = np.unpackbits(packed, axis=1, bitorder="little")[:, :COUNT]
    require(bits.shape == (len(names),COUNT), "sign dimensions")
    return 2 * bits.astype(np.int64) - 1


def local_integer(atoms):
    weights, left, right = zip(*atoms)
    require(all(type(val) is int and val > 0 for val in weights)
            and sum(weights) == MASS, "probabilities")
    scaled = signs(left) * np.asarray(weights, dtype=np.int64)[:, None]
    return scaled.T.copy() @ signs(right)


def symmetrize(matrix, group):
    # Every summand is a signed relabeling, optionally exchanging parties.
    total = np.zeros_like(matrix)
    require(2*len(group)*MASS < 2**63, "integer overflow risk")
    for order in group:
        values = np.asarray(order[:COUNT])
        indices = values % COUNT
        phase = np.where(values < COUNT, 1, -1)
        total += matrix[np.ix_(indices,indices)] * phase[:,None] * phase[None,:]
    return total + total.T, 2*len(group)*MASS


def residual(vertices, matrix, den):
    require(np.array_equal(matrix, matrix.T), "asymmetry")
    gram_scale = SCALE**2 * LOCAL.denominator
    gram_mult = LOCAL.numerator * den
    total = 0
    for row,(aa,bb,cc) in enumerate(vertices[:COUNT]):
        for col,(xx,yy,zz) in enumerate(vertices[:row+1]):
            diff = gram_mult*(aa*xx+bb*yy+cc*zz) - gram_scale*int(matrix[row,col])
            total += (1 if col == row else 2) * diff**2
    return Fraction(total,(den*gram_scale)**2)


def must_reject(action, message):
    try:
        action()
    except ValueError as err:
        require(message in str(err), "wrong rejection")
        return
    raise ValueError("accepted false statement: "+message)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--test", action="store_true", required=True)
    parser.parse_args()
    data = source()
    vertices, group = coordinate_data(data["orbit_specs"])
    face = coverage(vertices, group, data["exact_facet_reps"])
    must_reject(lambda: check_face(vertices,face,Fraction(1)), "inradius too small")
    must_reject(lambda: local_integer(data["atoms"][1:]), "probabilities")
    base = local_integer(data["atoms"])
    mixed, den = symmetrize(base,group)
    squared = residual(vertices, mixed, den)
    print("exact squared residual", squared, "required <=", NOISE**2)
    require(squared <= NOISE**2, "Frobenius residual")
    require(residual(vertices, -mixed, den) > NOISE**2, "wrong-sign control")
    lower = LOCAL*INRADIUS_SQ/(1+NOISE)
    require(lower >= CLAIM, "insufficient projective bound")
    print("projective visibility >=",lower,">=",CLAIM,"controls passed")


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""Stdlib-only projective certificate."""
# version 0.10 - Check the supplied integer points and sign responses without orbit algebra or NumPy.
import argparse
from fractions import Fraction
import gzip
import json
from pathlib import Path


def require(truth, failure):
    if not truth:
        raise ValueError(failure)


def actions(generators, size):
    maps = []
    for perm in generators:
        require(all(type(ii) is int and 0<=ii<2*size for ii in perm), "bad index")
        require(sorted(ii%size for ii in perm)==list(range(size)), "permutation")
        maps.append(perm+[(ii+size)%(2*size) for ii in perm])
    identity = tuple(range(2*size))
    seen,queue = {identity},[identity]
    for order in queue:
        for perm in maps:
            result = tuple(order[ii] for ii in perm)
            if result not in seen:
                seen.add(result)
                queue.append(result)
                require(len(queue)<=120,"too many permutations")
    require(len(queue)==120,"missing permutations")
    return queue


def dot(left,right):
    return sum(aa*bb for aa,bb in zip(left,right,strict=True))


def plane(coords,face):
    uu,vv,ww = (coords[ii] for ii in face)
    aa,bb,cc = [uu[jj]-vv[jj] for jj in range(3)]
    dd,ee,ff = [ww[jj]-vv[jj] for jj in range(3)]
    vec = (cc*ee-bb*ff,aa*ff-cc*dd,bb*dd-aa*ee)
    distance = dot(vec,vv)
    require(distance!=0,"degenerate plane")
    return (vec if distance>0 else tuple(-num for num in vec)),abs(distance)


def facets(sites,perms,representatives,scale):
    points = sites+[tuple(-val for val in row) for row in sites]
    require(len(set(points))==len(points),"duplicate coordinates")
    triangles = {tuple(sorted(order[jj] for jj in triple)) for order in perms
                 for triple in representatives}
    require(len(triangles)==2*len(points)-4,"wrong face count")
    worst = Fraction(2)
    for triangle in triangles:
        require(len(set(triangle))==len(triangle)==3,"bad face")
        vec,offset = plane(points,triangle)
        aa,bb,cc = vec
        values = [aa*xx+bb*yy+cc*zz for xx,yy,zz in points]
        require(max(values)==offset and values.count(offset)==3,"support plane")
        worst = min(worst,Fraction(offset**2,scale**2*dot(vec,vec)))
    require(worst>=Fraction(996557,10**6),"radius")
    print("verified planes",len(triangles),"minimum squared distance",worst,flush=True)


def columns(numbers, width):
    # Bit k marks whether strategy k has a one in this column.
    return [int("".join("1" if num & (1<<bit) else "0" for num in numbers),2)
            for bit in range(width)]


def integer_model(atoms, count):
    weights,left,right = zip(*atoms)
    require(all(type(val) is int and val>0 for val in weights), "weight sign")
    mass = sum(weights)
    require(mass==10**12,"weight sum")
    planes = list(enumerate(columns(weights,max(weights).bit_length())))
    def unpack(stream):
        return columns([int.from_bytes(bytes.fromhex(key),"little") for key in stream],count)
    alice,bob = unpack(left),unpack(right)
    def score(differ):
        loss = sum((mask & differ).bit_count()<<idx for idx,mask in planes)
        return mass-2*loss
    return [[score(aa^bb) for bb in bob] for aa in alice],mass


def squared_error(sites,scale,perms,matrix,mass):
    count = len(sites)
    full = []
    for ii,row in enumerate(matrix):
        sym = [val+matrix[jj][ii] for jj,val in enumerate(row)]
        full.append(sym+[-val for val in sym])
    full += [[-val for val in row] for row in full]
    den = 2*len(perms)*mass
    angles = list(zip(*perms))
    total = 0
    for ii,point in enumerate(sites):
        rows = [full[kk] for kk in angles[ii]]
        for jj in range(ii+1):
            corr = sum(row[kk] for row,kk in zip(rows,angles[jj],strict=True))
            delta = 6918*den*dot(point,sites[jj]) - 10000*scale**2*corr
            total += delta**2*(1 if ii==jj else 2)
    return Fraction(total,(10000*den*scale**2)**2)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--test",action="store_true",required=True)
    parser.parse_args()
    root = Path(__file__).resolve().parent
    input_data = json.loads((root/"geometry.json").read_text())
    with gzip.open(root/"data/cert_q5_f12_6918.json.gz","rt") as stream:
        source = json.load(stream)
    sites,scale = list(map(tuple,input_data["sites"])),input_data["scale"]
    require(len(sites)==721 and scale==10**12 and type(scale) is int,"geometry")
    require(all(len(row)==3 and all(type(pos) is int for pos in row) for row in sites),"coordinates")
    perms = actions(input_data["actions"],len(sites))
    facets(sites,perms,source["exact_facet_reps"],scale)
    matrix,mass = integer_model(source["atoms"],len(sites))
    error = squared_error(sites,scale,perms,matrix,mass)
    print("exact squared residual",error,flush=True)
    require(Fraction(799,10**6)**2 < error <= Fraction(8,10000)**2,"Frobenius test")
    require(6918*996557 >= 6888*1000800,"visibility")
    print("PASS projective .6888")


if __name__ == "__main__":
    main()

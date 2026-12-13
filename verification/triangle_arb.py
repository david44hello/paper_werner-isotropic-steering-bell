#!/usr/bin/env python3
"""Certify support by covering triangle shapes."""
# version 0.20 - Include both stages of the nested support construction with a smaller endpoint guard.
import argparse
from collections import Counter
from fractions import Fraction
from functools import lru_cache
import flint
from flint import arb, ctx

DEPTH = 24
DEN = 12 * 2**DEPTH
REGION = ((0, DEN//2, DEN//2), (DEN//4,DEN//4,DEN//2), (DEN//3,)*3)
BINARY = Fraction(6888,10000)
RESOURCE = Fraction(5624,10000)
TARGET = Fraction(5325,10000)
RATIO = Fraction(10889,10000)


def require(valid, message):
    if not valid:
        raise ValueError(message)


def as_ball(fraction):
    return arb(fraction.numerator)/fraction.denominator


@lru_cache(maxsize=200000)
def sine(position):
    return (arb(position)/DEN).sin_pi()


def coefficients(triangle, visibility, resource):
    bounds = [(min(axis),max(axis)) for axis in zip(*triangle)]
    upper_sum = sum(sine(hi)**2 for _,hi in bounds)
    radius = (2/upper_sum).sqrt()
    result = []
    for lo,hi in bounds:
        half = radius*sine(lo)
        haar = half/8 - visibility*hi/(2*DEN)
        # On [0,1/6] the chord bound implies h >= 0, even when lo=0.
        if hi <= DEN//6 and not haar > 0:
            haar = arb(0)
        result.append((haar, (resource*half-visibility)/2))
    return result


def allocation(pairs, ratio):
    required, room, free = arb(0),arb(0),False
    for haar, projective in pairs:
        if projective >= 0:
            free = True
            if not haar >= 0:
                if not projective > 0:
                    return False
                required += (-haar.lower())/projective
        else:
            if not haar >= 0:
                return False
            room += haar/(-projective.lower())
    return (required <= ratio) and (free or room >= ratio)


def middle(first,second):
    return tuple((xx+yy)//2 for xx,yy in zip(first,second,strict=True))


def children(triangle):
    aa, bb, cc = triangle
    ab, bc, ca = middle(aa,bb), middle(bb,cc), middle(cc,aa)
    return ((aa,ab,ca),(ab,bb,bc),(bc,ca,cc),(ab,bc,ca))


def cover(visibility, resource, ratio):
    todo = [(REGION,0)]
    stats = Counter()
    while todo:
        triangle,depth = todo.pop()
        if allocation(coefficients(triangle,visibility,resource),ratio):
            stats[depth] += 1
            continue
        require(depth < DEPTH, ("unresolved",triangle,depth))
        todo.extend((part, depth+1) for part in children(triangle))
    require(sum(num * 4**(DEPTH-level) for level,num in stats.items()) == 4**DEPTH,
            "area")
    print("leaves",sum(stats.values()),"depths",sorted(stats.items()),flush=True)


def test_controls(target,resource,ratio):
    require(target**2 < arb(3)/8, "small angle argument")
    require((arb(1)/2+ratio*resource) >= (1+ratio)*target, "pair")
    for vertex in REGION:
        require(sum(vertex) == DEN, "angle sum")
        require(allocation(coefficients([vertex]*3,target,resource),ratio),"vertex")
    flat = [REGION[0]]*3
    equal = [REGION[2]]*3
    require(not allocation(coefficients(flat, target, resource),arb(1)/2), "wrong mixture")
    require(not allocation(coefficients(equal, target, resource),arb(2)), "wrong geometry")
    require(not allocation(coefficients(flat,arb(61)/100,resource),ratio), "excess target")
    print("vertex checks and negative controls pass")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--test",action="store_true",required=True)
    parser.add_argument("--bits",type=int,choices=[128,192],default=128)
    args = parser.parse_args()
    ctx.prec = args.bits
    print("python-flint",flint.__version__,"precision",ctx.prec)
    inner = Fraction(5887,10000)
    outer = Fraction(5451,10000)
    require(BINARY**2*2 >= RESOURCE**2*3, "Bob shrink")
    for certified,base,weight in ((TARGET,RESOURCE,RATIO),
                                   (inner,BINARY,Fraction(88904,100000)),
                                   (outer,inner,Fraction(10402,10000))):
        print("testing",certified,base,weight,flush=True)
        parameters = tuple(map(as_ball,(certified,base,weight)))
        test_controls(*parameters)
        cover(*parameters)
        print("PASS v",certified,"R",base,"alpha",weight/(1+weight))


if __name__ == "__main__":
    main()

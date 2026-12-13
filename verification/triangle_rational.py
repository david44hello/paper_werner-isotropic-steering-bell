#!/usr/bin/env python3
"""Standalone integer interval check of the nested bounds."""
# version 0.10 - Rectangular covers, exact Machin and sine remainders, explicit budget allocation.
import argparse
from collections import Counter
from fractions import Fraction as Fr
from functools import lru_cache
from math import factorial, isqrt

GRID = 6 << 22
SCALE = 10**13
PI_LOW = 3141592653589793
PI_UNIT = 10**15
TOTAL = 10**10


def check(condition, reason):
    if not condition:
        raise ValueError(reason)


def atan_bounds(inv):
    # Even number of terms ends on a negative term.
    partial = sum(Fr((-1)**jj, (2*jj+1)*inv**(2*jj+1)) for jj in range(16))
    return partial, partial+Fr(1,33*inv**33)


def check_pi():
    low, high = atan_bounds(5)
    small, large = atan_bounds(239)
    check(PI_LOW < PI_UNIT*(16*low-4*large), "pi lower")
    check(PI_UNIT*(16*high-4*small) < PI_LOW+1, "pi upper")


@lru_cache(None)
def sine(index):
    # Evaluate the Taylor series at a slightly smaller argument and use Lipschitz 1.
    check(0 <= index <= GRID//2, "angle range")
    num, den = index*PI_LOW, GRID*PI_UNIT
    if num == 0:
        return 0,0
    bottom = factorial(17)*den**17
    terms = [num**jj * den**(17-jj) * (factorial(17)//factorial(jj))
             for jj in range(1,18,2)]
    upper = sum(terms[::2])-sum(terms[1::2])
    return ((upper-terms[-1])*SCALE//bottom,
            (upper*SCALE+bottom-1)//bottom+1)


def intervals(box):
    # Coordinates are smallest angle and largest angle, divided by pi.
    left,right,low,high = box
    mid_low = max(left, GRID-right-high)
    mid_high = min(high, GRID-left-low)
    if mid_low > mid_high:
        return None
    return ((left,right),(mid_low,mid_high),(low,high))


def feasible(ranges, target, resource, units):
    upper = sum(sine(end)[1]**2 for start,end in ranges)
    spent, room = 0,0
    for start,end in ranges:
        chord = isqrt(2*SCALE**2*sine(start)[0]**2//upper)
        # 8 * GRID * SCALE * 10000 times the two coefficients.
        linear = 10000*GRID*chord - 4*target*end*SCALE
        slope = 4*GRID*(resource*chord-target*SCALE)
        if 6*end <= GRID and 8*target**2 < 3*10000**2:
            linear = max(linear,0)
        if slope > 0:
            spent += max(0,(-linear*TOTAL+slope-1)//slope)
            room += units
        elif linear < 0:
            return False
        elif slope == 0:
            room += units
        else:
            room += linear*TOTAL//(-slope)
    return spent <= units <= room


def halves(box):
    left,right,low,high = box
    if right-left >= high-low:
        cut = (left+right)//2
        check(left < cut < right, ("unresolved",box))
        return (left,cut,low,high),(cut,right,low,high)
    cut = (low+high)//2
    check(low < cut < high, ("unresolved",box))
    return (left,right,low,cut),(left,right,cut,high)


def verify(target,resource,units):
    check(TOTAL*(5000-target)+units*(resource-target) >= 0,"antipodes")
    flat = intervals((0,0,GRID//2,GRID//2))
    equal = intervals((GRID//3,)*4)
    check(not feasible(flat,target,resource,TOTAL//2), "flat control")
    check(not feasible(equal,target,resource,2*TOTAL), "equal control")
    queue = [(0,GRID//3,GRID//3,GRID//2)]
    counts = Counter()
    area = 0
    while queue:
        box = queue.pop()
        ranges = intervals(box)
        if ranges is None or feasible(ranges,target,resource,units):
            counts["outside" if ranges is None else "proved"] += 1
            area += (box[1]-box[0])*(box[3]-box[2])
        else:
            queue.extend(halves(box))
    check(area == GRID**2//18, "lost rectangle")
    print("v",Fr(target,10000),"R",Fr(resource,10000),"alpha",Fr(units,units+TOTAL),
          dict(counts),"area",area,flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--test",action="store_true",required=True)
    parser.parse_args()
    check_pi()
    check(sine(GRID//2)[0] <= SCALE <= sine(GRID//2)[1], "endpoint")
    verify(5887,6888,88904*(TOTAL//100000))
    verify(5451,5887,10402*(TOTAL//10000))
    print("PASS nested rational check")


if __name__ == "__main__":
    main()

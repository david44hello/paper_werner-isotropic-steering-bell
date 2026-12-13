#!/usr/bin/env python3
"""Independent exact moment check for projective qutrits."""
# version 0.10 - Clip the simplex by active sets and integrate degree-two polynomials exactly.
import argparse
from fractions import Fraction as F
from itertools import combinations
from math import factorial

CORNERS = [(F(1),F(0),F(0)), (F(0),F(1),F(0)), (F(0),F(0),F(1))]


def check(valid,reason):
    if not valid:
        raise ValueError(reason)


def clipped(poly,test):
    result = []
    for aa,bb in zip(poly,poly[1:]+poly[:1]):
        fa,fb = test(aa),test(bb)
        if fa >= 0:
            result.append(aa)
        if fa*fb < 0:
            result.append(tuple((fa*yy-fb*xx)/(fa-fb) for xx,yy in zip(aa,bb)))
    return result


def signed(point,eps):
    return tuple((1+eps)*xx-eps/3 for xx in point)


def threshold(point,active,eps):
    coords = signed(point,eps)
    return (sum(coords[ii] for ii in active)-1)/len(active)


def partition(eps):
    for size in (1,2,3):
        for active in combinations(range(3),size):
            poly = CORNERS
            for idx in range(3):
                def test(point,idx=idx):
                    diff = signed(point,eps)[idx]-threshold(point,active,eps)
                    return diff if idx in active else -diff
                poly = clipped(poly,test)
            for jj in range(2,len(poly)):
                yield active,(poly[0],poly[jj-1],poly[jj])


def volume(tri):
    aa,bb,cc = tri
    return abs((bb[0]-aa[0])*(cc[1]-aa[1])-(bb[1]-aa[1])*(cc[0]-aa[0]))


def sample(point,eps):
    raw = signed(point,eps)
    tau = max(threshold(point,active,eps) for size in (1,2,3)
              for active in combinations(range(3),size))
    prob = [max(F(0),ss-tau) for ss in raw]
    check(sum(prob)==1,"projection")
    err = 3*(prob[0]-raw[0])
    return err,err**2,err*(3*point[0]-1)


def moments(eps):
    area,mean,norm,cross = (F(0),)*4
    for active,tri in partition(eps):
        cell = volume(tri)
        area += cell
        for aa,bb in combinations(tri,2):
            point = tuple((xx+yy)/2 for xx,yy in zip(aa,bb))
            error,square,both = sample(point,eps)
            mean += cell*error/3
            norm += cell*square/3
            cross += cell*both/3
    check(area==1 and mean==0,"bad partition")
    return norm,-2*cross


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--test",action="store_true",required=True)
    parser.parse_args()
    eps = F(5,48)
    norm,shift = moments(eps)
    check((norm,shift)==(F(4625,12943872),F(24075,2382032)),"moment mismatch")
    check(moments(F(0))==(0,0),"unclipped control")
    check(moments(F(1,8))==(F(19,31104),F(251,17496)),"different epsilon")
    bound = F(18447,10**6)
    check(F(10,9)*(norm-shift**2/2)<bound**2,"norm")
    angle = F(22,25)
    sinh = sum(angle**jj/factorial(jj) for jj in range(1,8,2))
    check(sinh+angle**9*F(100,99)/factorial(9)<1,"rounding constant")
    eta = F(2,3)*(1+eps-shift)/(1+F(200,63)*bound)
    check(F(689,1000)<eta<F(690,1000),"visibility control")
    print("mean=0 variance",norm,"linear shrink",shift)
    print("PASS explicit qutrit PVM x PVM",eta,"> 689/1000")


if __name__=="__main__":
    main()

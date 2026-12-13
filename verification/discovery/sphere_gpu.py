#!/usr/bin/env python3
"""Unequal-radius spherical support search on L4."""
# version 0.30 - Reintegrate all poorly closed cells and the best candidates at 50 decimal digits.
import argparse
import math
import time
import torch
from mpmath import mp
from torch import pi


def dot(left, right):
    return (left*right).sum(-1)


def unit(array):
    return torch.nn.functional.normalize(array, dim=-1)


def planes(points, radii, vis):
    # For each cell i, cyclically index its other labels.
    count = points.shape[1]
    indexes = torch.arange(count,device=points.device)
    others = (indexes[:,None]+indexes[None,1:]) % count
    diff = points[:,:,None,:] - points[:,others,:]
    length = torch.linalg.vector_norm(diff,dim=-1)
    levels = vis*(radii[:,:,None]-radii[:,others])/length
    return unit(diff), levels, others


def arcs(normal,level):
    # Choose the local x axis along the next constraint projected onto each edge plane.
    radius = (1-level**2).sqrt()
    nearby = normal.roll(-1,2)
    cosine = dot(normal,nearby)
    side = unit(torch.linalg.cross(normal,nearby))
    frame = unit(torch.linalg.cross(side,normal))
    scale = radius*dot(frame,nearby)
    width = ((level.roll(-1,2)-level*cosine)/scale).clamp(-1,1).acos()
    if normal.shape[2] == 2:
        return frame,side,radius,width[...,None],torch.zeros_like(width[...,None])
    far = normal.roll(1,2)
    along,across = dot(frame,far),dot(side,far)
    span = radius * torch.hypot(along,across)
    width2 = ((level.roll(1,2)-level*dot(normal,far))/span).clamp(-1,1).acos()
    phase = torch.atan2(across,along)[...,None]
    phase = torch.cat((phase-2*pi,phase,phase+2*pi),-1)
    lower = torch.maximum(-width[...,None],phase-width2[...,None])
    upper = torch.minimum(width[...,None],phase+width2[...,None])
    return frame,side,radius,(upper-lower).clamp_min(0)/2,(upper+lower)/2


def integrate(normal,level):
    frame,side,radius,half,center = arcs(normal,level)
    # Stokes area gauge pole is opposite the first constraint, always outside its cell.
    pole = normal[:,:,:1,:]
    axial = dot(pole,normal)
    const = 1+level*axial
    wave = dot(pole,frame)[...,None]*center.cos()+dot(pole,side)[...,None]*center.sin()
    numer = (level+axial)[...,None]
    denom = const[...,None]*half.cos()+radius[...,None]*wave
    angle = torch.atan2(numer.abs()*half.sin(),denom)*numer.sign()
    area = torch.where(half>0, angle-level[...,None]*half,0).sum((2,3))/(2*pi)
    # Vector area = half the integral of x cross dx.
    chord = half.sin()
    tangent = frame*(chord*center.cos()).sum(-1,True)+side*(chord*center.sin()).sum(-1,True)
    vec = normal*(radius**2*half.sum(-1))[...,None]-tangent*(level*radius)[...,None]
    return area,vec.sum(2)/(4*pi)


def regions(pos,vis):
    normal,level,others = planes(pos, pos.norm(dim=-1),vis)
    mass,moment = integrate(normal,level)
    err = torch.stack(((mass.sum(1)-1).abs(),
                       moment.sum(1).norm(dim=-1),(-mass.min(1).values).clamp_min(0),
                       (moment.norm(dim=-1)-mass).amax(1).clamp_min(0)),1).amax(1)
    return mass,moment,err,others


def decode(param):
    # Center latent points so that their directions have an explicit positive balance.
    latent = param[:,:,:3]
    directions = unit(latent - latent.mean(1,True))
    weights = param[:,:,3].softmax(1)*param.shape[1]
    return directions*weights[:,:,None]


def support(pos,vis,resource,ratio):
    mass,moment,err,others = regions(pos.detach(),vis)
    weights = pos.norm(dim=-1)
    haar = (dot(pos,moment)-vis*weights*mass).sum(1)
    lengths = (pos[:,:,None,:]-pos[:,others,:]).norm(dim=-1)
    project = (resource*lengths-vis*(weights[:,:,None]+weights[:,others])).amax((1,2))/2
    return (haar+ratio*project)/(1+ratio),err


def compare_quadrature(pos,vis,count=160000,strict=True):
    idx = torch.arange(count,device="cuda",dtype=torch.float64)
    zz = (idx+.5)*2/count-1
    angle = (3-math.sqrt(5))*pi*idx
    rad = (1-zz**2).sqrt()
    samples = torch.stack((rad*angle.cos(),rad*angle.sin(),zz))
    direct = (pos @ samples - vis*pos.norm(dim=-1,keepdim=True)).amax(1).mean(1)
    area,moment,err,_ = regions(pos,vis)
    arcs_value = (dot(pos,moment) - vis*pos.norm(dim=-1)*area).sum(1)
    loss = (arcs_value-direct).abs().max().item()
    print("independent Fibonacci max error",loss,"geometric closure",err.max().item())
    if strict and (not loss < 5e-6 or not err.max() < 1e-8):
        raise ArithmeticError("spherical integral control")


def controls():
    triangle = [[1.,0.,0.],[-.5,math.sqrt(.75),0.],[-.5,-math.sqrt(.75),0.]]
    tetra = [[1.,1.,1.],[-1.,-1.,1.],[1.,-1.,-1.],[-1.,1.,-1.]]
    tests = [(triangle,3*math.sqrt(3)/8),(tetra,3*math.acos(-1/3)*math.sqrt(2/3)/(2*pi))]
    for shape,expected in tests:
        pos = unit(torch.tensor([shape],device="cuda"))
        mass,moment,err,_ = regions(pos,.6)
        value = dot(pos,moment).sum().item()
        print("symmetric",len(shape),value,expected,flush=True)
        if not abs(value-expected)<1e-10 or not err.max()<1e-10:
            raise ArithmeticError("symmetry control")
        random = decode(torch.randn(24,len(shape),4,device="cuda"))
        compare_quadrature(random,.6)


def hp_dot(aa,bb):
    return sum(xx*yy for xx,yy in zip(aa,bb,strict=True))


def hp_cross(aa,bb):
    return (aa[1]*bb[2]-aa[2]*bb[1], aa[2]*bb[0]-aa[0]*bb[2], aa[0]*bb[1]-aa[1]*bb[0])


def hp_norm(vec):
    return mp.sqrt(hp_dot(vec,vec))


def hp_arcs(normal,level,others):
    # Independent scalar clipping. Parameterize the circle by [-pi,pi].
    along = [0,0,0]
    along[min(range(3),key=lambda idx: abs(normal[idx]))] = 1
    first = hp_cross(normal,along)
    basis = tuple(num/hp_norm(first) for num in first)
    ortho = hp_cross(normal,basis)
    radius = mp.sqrt(1-level**2)
    intervals = [(-mp.pi,mp.pi)]
    for axis,threshold in others:
        xx,yy = hp_dot(axis,basis),hp_dot(axis,ortho)
        phase = mp.atan2(yy,xx)
        arg = (threshold-level*hp_dot(axis,normal))/(radius*mp.hypot(xx,yy))
        span = mp.acos(max(-1,min(1,arg)))
        pieces = []
        for lower,upper in intervals:
            for index in (-1,0,1):
                center = phase+2*mp.pi*index
                start,stop = max(lower,center-span),min(upper,center+span)
                if stop > start:
                    pieces.append((start,stop))
        intervals = pieces
    return basis,ortho,radius,intervals


def hp_edge(normal,level,others,gauge):
    basis,ortho,radius,intervals = hp_arcs(normal,level,others)
    axial = hp_dot(gauge,normal)
    mass,vector = 0,[0]*3
    for start,stop in intervals:
        half,midpoint = (stop-start)/2,(stop+start)/2
        axis = [aa*mp.cos(midpoint)+bb*mp.sin(midpoint) for aa,bb in zip(basis,ortho)]
        denom = (1+level*axial)*mp.cos(half)+radius*hp_dot(axis,gauge)
        phase = mp.atan2(abs(level+axial)*mp.sin(half),denom)
        mass += (mp.sign(level+axial)*phase-level*half)/(2*mp.pi)
        for dim in range(3):
            increment = radius**2*normal[dim]*half-level*radius*mp.sin(half)*axis[dim]
            vector[dim] += increment/(4*mp.pi)
    return [mass,*vector]


def hp_cell(point,points,vis,base):
    constraints,project = [],-mp.inf
    for other in points:
        if point is other:
            continue
        diff = tuple(aa-bb for aa,bb in zip(point,other))
        length = hp_norm(diff)
        constraints.append((tuple(num/length for num in diff),
                            vis*(hp_norm(point)-hp_norm(other))/length))
        project = max(project,(base*length-vis*(hp_norm(point)+hp_norm(other)))/2)
    edges = [hp_edge(axis,level,constraints[:idx]+constraints[idx+1:],constraints[0][0])
             for idx,(axis,level) in enumerate(constraints)]
    cell = list(map(sum,zip(*edges)))
    return hp_dot(point,cell[1:])-vis*hp_norm(point)*cell[0],project,cell


def hp_check(rows,base):
    points = [tuple(map(mp.mpf,row)) for row in rows]
    cc = (1+2*mp.sqrt(3))/4
    initial = mp.mpf(6888)/10000
    actual = initial if base > .65 else initial*(.5+cc)/(initial+cc)
    ratio = cc/actual
    vis = actual*(.5+cc)/(actual+cc)
    haar,proj,cells = zip(*(hp_cell(row,points,vis,actual) for row in points))
    total = list(map(sum,zip(*cells)))
    defect = max(abs(total[0]-1),hp_norm(total[1:]),-min(row[0] for row in cells),
                 max(hp_norm(row[1:])-row[0] for row in cells))
    if not defect < mp.mpf("1e-28"):
        raise ArithmeticError(("high-precision closure",defect,rows))
    return (sum(haar)+ratio*max(proj))/(1+ratio),defect


def hp_recheck(samples,base,record):
    mp.dps = 50
    winner,closure = hp_check(record.tolist(),base)
    print("50-digit reevaluation of accepted minimum",mp.nstr(winner,22),flush=True)
    weakest = mp.inf
    for row in samples:
        score,defect = hp_check(row,base)
        weakest,closure = min(weakest,score),max(closure,defect)
    print("50-digit rechecked",len(samples),"exception minimum",mp.nstr(weakest,22),
          "largest closure defect",mp.nstr(closure,10),flush=True)
    if min(weakest,winner) < 0:
        raise ArithmeticError("inspect negative candidate")


def search(count,base,batch,steps):
    constant = (1+2*math.sqrt(3))/4
    vis = base*(.5+constant)/(base+constant)
    ratio = constant/base
    print("testing",count,"labels R",base,"v",vis,"ratio",ratio,flush=True)
    param = torch.randn(batch,count,4,device="cuda")
    param[:batch//2,:,3] *= .12
    param.requires_grad_(True)
    optim = torch.optim.Adam([param],lr=.015)
    best,invalid = 1e9,0
    worst, badfinite = -1.,0
    high,samples = 0,[]
    for step in range(steps+1):
        pos = decode(param)
        slack,err = support(pos,vis,base,ratio)
        good = torch.isfinite(slack) & (err<1e-8)
        values = torch.where(good,slack.detach(),torch.inf)
        winner = values.argmin()
        smallest = values[winner].item()
        invalid += (~good).sum().item()
        samples.extend(pos.detach()[~good].tolist())
        high += (err > 1e-6).sum().item()
        badfinite += (~(torch.isfinite(slack) & torch.isfinite(err))).sum().item()
        defect = err.nan_to_num().max().item()
        if defect > worst:
            worst, outlier = defect, pos[err.nan_to_num().argmax()].detach().clone()
        if smallest < best:
            best,record = smallest,pos[winner].detach().clone()
        if step in (0,steps//2,steps):
            print("step",step,"best",best,"invalid cumulative",invalid,flush=True)
        optim.param_groups[0]["lr"] = .02*(1-step/(steps+1))**2
        optim.zero_grad()
        torch.where(good,slack,0.).sum().backward()
        optim.step()
    print("lowest",best,"vectors",record.tolist(),flush=True)
    compare_quadrature(record[None,:,:],vis,400000)
    print("nonfinite",badfinite,"worst closure",worst,"above 1e-6",high,flush=True)
    print("outlier",outlier.tolist(),flush=True)
    compare_quadrature(outlier[None,:,:],vis,400000,strict=False)
    if len(samples) != invalid:
        raise ValueError("lost exceptional cases")
    hp_recheck(samples,base,record)
    return vis


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--test",action="store_true")
    args = parser.parse_args()
    torch.set_default_dtype(torch.float64)
    torch.manual_seed(51043)
    print(torch.__version__,torch.cuda.get_device_name(),"seed",51043,flush=True)
    controls()
    if not args.test:
        start = time.monotonic()
        for count in (3,4):
            inner = search(count,.6888,8192,160)
            search(count,inner,8192,160)
        print("seconds",time.monotonic()-start,"discovery only")


if __name__ == "__main__":
    main()

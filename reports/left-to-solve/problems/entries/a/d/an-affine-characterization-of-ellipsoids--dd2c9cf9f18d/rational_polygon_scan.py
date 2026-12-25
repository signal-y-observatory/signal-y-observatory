#!/usr/bin/env python3
"""Exact finite scan for MO-286244, Question 1a.

No floating point, no random sampling in the exhaustive grid lane.
The Lean theorem ReflectedPolygonConstancy.whole_boundary_constancy
justifies the finite event criterion, but this standalone Python
enumeration is not a Lean kernel replay of each finite computation.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations
import argparse, json

def cross(a,b):
    return a[0]*b[1]-a[1]*b[0]
def sub(a,b):
    return (a[0]-b[0],a[1]-b[1])
def orient(a,b,c):
    return cross(sub(b,a),sub(c,a))
def hull(points):
    """Strict counterclockwise convex hull; collinear edge sites removed."""
    p=sorted(set(points))
    if len(p)<3: return tuple(p)
    low=[]; high=[]
    for a in p:
        while len(low)>1 and orient(low[-2],low[-1],a)<=0: low.pop()
        low.append(a)
    for a in reversed(p):
        while len(high)>1 and orient(high[-2],high[-1],a)<=0: high.pop()
        high.append(a)
    return tuple(low[:-1]+high[:-1])
def area2(p):
    return abs(sum(cross(a,b) for a,b in zip(p,p[1:]+p[:1])))
def central(p):
    n=len(p)
    if n%2: return False
    h=n//2
    s=(p[0][0]+p[h][0],p[0][1]+p[h][1])
    return all((p[i][0]+p[i+h][0],p[i][1]+p[i+h][1])==s for i in range(h))
def affine_key(p):
    """Canonical exact chart: first three consecutive extreme vertices
    map to (0,0),(1,0),(0,1). Include all cyclic positions and both
    orientations. Equal keys iff an invertible affine map matches the hulls."""
    n=len(p); keys=[]
    for sign in (1,-1):
        for i in range(n):
            seq=tuple(p[(i+sign*j)%n] for j in range(n))
            a=seq[0]; u=sub(seq[1],a); v=sub(seq[2],a)
            D=cross(u,v)
            assert D
            keys.append(tuple((Q(cross(sub(z,a),v),D),Q(cross(u,sub(z,a)),D)) for z in seq))
    return min(keys)
def reflected_area2(p,twox):
    return area2(hull(p+tuple((twox[0]-a[0],twox[1]-a[1]) for a in p)))
def supporting_area2(points):
    """Independent exact area calculation, via the directed maximal
    supporting pairs of the finite point set rather than sorting a hull."""
    P=tuple(set(points)); total=0
    for a in P:
        for b in P:
            if a==b: continue
            dx,dy=sub(b,a); length2=dx*dx+dy*dy
            good=True
            for z in P:
                ux,uy=sub(z,a); side=dx*uy-dy*ux
                if side<0 or (side==0 and not 0<=dx*ux+dy*uy<=length2):
                    good=False;break
            if good: total+=cross(a,b)
    return total

def independent_read(p,twox):
    pts=p+tuple((twox[0]-a[0],twox[1]-a[1]) for a in p)
    return supporting_area2(pts)

def events(p,a,b):
    """All orientation and pair-coordinate roots in [0,1].
    Label trajectories are original stationary sites and reflected
    sites translating by twice the common edge displacement."""
    dx,dy=2*(b[0]-a[0]),2*(b[1]-a[1])
    p0=p+tuple((2*a[0]-u,2*a[1]-v) for u,v in p)
    p1=p+tuple((u+dx,v+dy) for u,v in p0[len(p):])
    roots={Q(0),Q(1)}
    def root(f0,f1):
        if f1==f0: return
        r=Q(-f0,f1-f0)
        if 0<r<1: roots.add(r)
    for i,j,k in combinations(range(len(p0)),3):
        root(orient(p0[i],p0[j],p0[k]),orient(p1[i],p1[j],p1[k]))
    for i,j in combinations(range(len(p0)),2):
        for k in (0,1):
            root(p0[j][k]-p0[i][k],p1[j][k]-p1[i][k])
    return sorted(roots)
def test(p, read=reflected_area2):
    """Check cheap exact witnesses first, then the complete event test
    (events and two trisections per consecutive gap)."""
    n=len(p); denom=area2(p); a=p[0]; ref=read(p,(2*a[0],2*a[1]))
    reads=1
    def witness(kind,edge,t,val):
        return {"stage":kind,"edge":edge,"parameter":str(t),
                "anchor_0":list(p[0]),"base_ratio":str(Q(ref,denom)),
                "different_ratio":str(Q(val,denom)),"readings":reads}
    for i,a in enumerate(p[1:],1):
        val=read(p,(2*a[0],2*a[1])); reads+=1
        if val!=ref: return witness("vertex",i,Q(0),val)
    for i,a in enumerate(p):
        b=p[(i+1)%n];val=read(p,(a[0]+b[0],a[1]+b[1]));reads+=1
        if val!=ref: return witness("midpoint",i,Q(1,2),val)
    event_count=0
    for i,a in enumerate(p):
        b=p[(i+1)%n]; roots=events(p,a,b);event_count+=len(roots)
        ts=set(roots)
        for l,r in zip(roots,roots[1:]):
            ts.update(((2*l+r)/3,(l+2*r)/3))
        for t in sorted(ts):
            val=read(p,(2*(a[0]+t*(b[0]-a[0])),2*(a[1]+t*(b[1]-a[1]))));reads+=1
            if val!=ref: return witness("event",i,t,val)
    return {"stage":"constant","ratio":str(Q(ref,denom)),"readings":reads,"events":event_count}
def scan(width,height,verify=False,incremental=False):
    pts=[(x,y) for x in range(width) for y in range(height)]
    # A hull is determined by its extreme vertices, which are themselves
    # a subset of the grid. Distinct interior-site choices cannot add a
    # different hull. Enumerate every subset and retain strict hulls.
    if incremental:
        # Exact closure identity conv(conv(S) ∪ {q}) = conv(S ∪ {q}).
        # Merge identical extreme-vertex states after every input site.
        # Retain degenerate states until the grid has been processed.
        states={()}
        for q in pts:
            states |= {hull(p+(q,)) for p in states}
        hulls={p for p in states if len(p)>=3}
    else:
        hulls=set()
        for mask in range(1<<len(pts)):
            if mask.bit_count()<3: continue
            p=hull(pts[i] for i in range(len(pts)) if mask>>i&1)
            if len(p)>=3: hulls.add(p)
    print(f"grid {width}x{height}: {len(hulls)} distinct nondegenerate hulls",flush=True)
    classes={}
    for p in sorted(hulls):
        k=affine_key(p)
        if k in classes:
            classes[k][1]+=1
            assert central(p)==central(classes[k][0])
        else: classes[k]=[p,1]
    counts=Counter(); weighted=Counter(); by_n=Counter(); results=[]
    for k,(p,multiplicity) in sorted(classes.items()):
        symmetry="central" if central(p) else "noncentral"
        out=test(p);
        if verify: assert test(p,independent_read)==out, p
        stage=out["stage"]; counts[symmetry,stage]+=1
        weighted[symmetry,stage]+=multiplicity;by_n[symmetry,len(p),stage]+=1
        results.append({"vertices":p,"affine_class_size":multiplicity,
          "central":central(p),"canonical_chart":[[str(u),str(v)] for u,v in k],**out})
    if verify:
        direct=Counter()
        for p in sorted(hulls):
            outcome=test(p,independent_read)
            direct["central" if central(p) else "noncentral",outcome["stage"]]+=1
        assert direct==weighted,(direct,weighted)
    result={"incremental_hull_enumeration":incremental,"independent_support_replay":verify,"width":width,"height":height,"subsets":2**len(pts),
       "nondegenerate_hulls":len(hulls),"affine_classes":len(classes),
       "counts_by_class":{"|".join(k):v for k,v in sorted(counts.items())},
       "counts_by_hull":{"|".join(k):v for k,v in sorted(weighted.items())},
       "counts_by_vertex_count":{"|".join(map(str,k)):v for k,v in sorted(by_n.items())},
       "results":results}
    print(json.dumps({k:v for k,v in result.items() if k!="results"},indent=2),flush=True)
    return result
def main():
    ap=argparse.ArgumentParser();ap.add_argument("--width",type=int,default=5);ap.add_argument("--height",type=int,default=4);ap.add_argument("--output",default="rational_polygon_scan.json");ap.add_argument("--verify",action="store_true");ap.add_argument("--incremental",action="store_true")
    a=ap.parse_args(); r=scan(a.width,a.height,a.verify,a.incremental)
    with open(a.output,"w") as f: json.dump(r,f,separators=(",",":"),sort_keys=True)
    print("wrote",a.output,flush=True)
if __name__=="__main__": main()

"""Recover tight-height chord directions through determinant-one complements.

The interval is exact for the height gate, not sufficient for factor two.
The small neighborhood of a width minimizer is a tested selection rule only.
"""
from itertools import combinations
from math import gcd
from random import Random
from lattice_search import hull, twice_area, det, sub, check
from primitive_strip_search import complement
from chord_section_search import vertex_pair_only, try_chord

def canonical(v):
    return v if v>(0,0) else (-v[0],-v[1])

def directions(P):
    out=set()
    for p,q in combinations(P,2):
        x,y=sub(p,q); g=gcd(x,y)
        out.add(canonical((x//g,y//g)))
    return sorted(out)

def shift(d,w,t):
    return (w[0]+t*d[0],w[1]+t*d[1])

def width(P,d):
    vals=[det(d,p) for p in P]
    return max(vals)-min(vals)

def height_interval(P,K,d,w):
    """Intersect |A+tB|<=K from every original displacement."""
    lo=hi=None
    for p,q in combinations(P,2):
        delta=sub(p,q)
        A=det(w,delta); B=det(d,delta)
        if B<0:
            A,B=-A,-B
        if B==0:
            if abs(A)>K:return None
            continue
        l=-((K+A)//B)  # ceil((-K-A)/B)
        h=(K-A)//B
        lo=l if lo is None else max(lo,l)
        hi=h if hi is None else min(hi,h)
    assert lo is not None and hi is not None
    return (lo,hi) if lo<=hi else None

def minimizing_parameter(P,d,w,interval):
    """Discrete-convex bisection: first minimum of the lattice width."""
    lo,hi=interval
    while lo<hi:
        t=(lo+hi)//2
        if width(P,shift(d,w,t+1))>=width(P,shift(d,w,t)):
            hi=t
        else:
            lo=t+1
    return lo

def recover(P):
    K=twice_area(P)
    passes=[]; corridor_count=0; tested_count=0
    for d in directions(P):
        w=complement(d)
        interval=height_interval(P,K,d,w)
        if interval is None:continue
        lo,hi=interval
        corridor_count+=hi-lo+1
        m=minimizing_parameter(P,d,w,interval)
        for t in range(max(lo,m-2),min(hi,m+2)+1):
            v=shift(d,w,t)
            assert det(d,v)==1 and width(P,v)<=K
            tested_count+=1
            r=try_chord(P,K,canonical(v))
            if r is not None:
                assert check(P,r[-1],K)
                passes.append((abs(t-m),d,w,interval,m,t,r))
    return corridor_count,tested_count,min(passes) if passes else None

def main():
    rng=Random(2330); polys=set()
    for _ in range(1000):
        h=hull([(rng.randrange(-9,10),rng.randrange(-9,10)) for _ in range(rng.randrange(5,18))])
        if len(h)>=5:polys.add(h)
    fail=[P for P in sorted(polys) if vertex_pair_only(P) is None]
    assert len(fail)==5
    offsets=[]
    for P in fail:
        count,tested,result=recover(P)
        assert result is not None
        offsets.append(result[0])
        print('polygon',P,'budget',twice_area(P),'corridor',count,'tested',tested,'recovery',result)
    assert offsets==[2,0,0,0,1]

if __name__=='__main__':main()

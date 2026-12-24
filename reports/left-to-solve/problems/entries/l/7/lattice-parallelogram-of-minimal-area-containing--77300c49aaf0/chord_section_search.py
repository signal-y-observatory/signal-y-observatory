"""Exact tight-height chord construction: tests the sufficient residue gate."""
from itertools import combinations, product
from math import gcd
from collections import Counter
import random
from lattice_search import det, sub, hull, twice_area, check
from primitive_strip_search import complement

def try_chord(P, K, d):
    w=complement(d)
    Q=[(det(p,w),det(d,p)) for p in P]
    lo=min(y for x,y in Q); hi=max(y for x,y in Q); H=hi-lo
    if H>K:return None
    for a,b in Q:
        if b!=lo:continue
        for x,y in Q:
            if y!=hi:continue
            k=x-a
            vals=[H*r-k*(s-b) for r,s in Q]
            L,U=min(vals),max(vals)
            lower=L//H; upper=-((-U)//H)
            m=max(1,upper-lower)
            loss=L-H*lower+H*upper-U
            assert U>L and m*H==U-L+loss and 0<=loss<=2*(H-1)
            assert U-L<=K
            if m*H>K:continue
            def unchart(x,y):
                return (x*d[0]+y*w[0],x*d[1]+y*w[1])
            witness=(unchart(lower,b),unchart(m,0),unchart(k,H))
            assert check(P,witness,K)
            return (d,H,m,loss,witness)
    return None

def first(P):
    K=twice_area(P)
    # Every possible first primitive direction fits the already proved box.
    a,b,c=max(combinations(P,3),key=lambda z:abs(det(sub(z[1],z[0]),sub(z[2],z[0]))))
    e,f=sub(b,a),sub(c,a); delta=abs(det(e,f))
    bounds=[K*(abs(e[i])+abs(f[i]))//delta for i in range(2)]
    dirs=[(x,y) for x,y in product(range(-bounds[0],bounds[0]+1),range(-bounds[1],bounds[1]+1))
          if (x,y)>(0,0) and gcd(x,y)==1]
    dirs.sort(key=lambda d:(abs(d[0])+abs(d[1]),d))
    for d in dirs:
        r=try_chord(P,K,d)
        if r is not None:return r
    return None

def vertex_pair_only(P):
    K=twice_area(P)
    dirs=set()
    for p,q in combinations(P,2):
        x,y=sub(p,q); g=gcd(x,y)
        d=x//g,y//g
        dirs.add(d if d>(0,0) else (-d[0],-d[1]))
    return next((r for d in sorted(dirs) if (r:=try_chord(P,K,d)) is not None),None)

def main():
    tests={'hexagon':[(-5,5),(-2,-3),(-1,-4),(1,-3),(5,2),(2,3)],
           'pentagon':[(-9,-7),(-6,-7),(1,-6),(4,5),(5,9)]}
    for name,pts in tests.items():
        P=hull(pts)
        print(name,twice_area(P),first(P),flush=True)
    rng=random.Random(2330)
    extra=set()
    for _ in range(1000):
        h=hull([(rng.randrange(-9,10),rng.randrange(-9,10)) for _ in range(rng.randrange(5,18))])
        if len(h)>=5:extra.add(h)
    pts=list(product(range(4),repeat=2));polys=set()
    for mask in range(1<<len(pts)):
        if mask.bit_count()<5:continue
        h=hull([p for j,p in enumerate(pts) if mask>>j&1])
        if len(h)>=5:polys.add(h)
    counts=Counter();pair_counts=Counter();fail=[];pair_fail=[]
    for group,ps in [('grid',polys),('random',extra-polys)]:
        for P in sorted(ps):
            r=first(P)
            counts[(group,bool(r))]+=1
            if r is None:fail.append(P)
            pair=vertex_pair_only(P)
            pair_counts[(group,bool(pair))]+=1
            if pair is None:pair_fail.append(P)
    print(counts,flush=True)
    print('first failures',fail[:3],flush=True)
    print('vertex-pair-only',pair_counts,'first failures',pair_fail[:3],flush=True)
    assert counts==Counter({('grid',True):1165,('random',True):866})
    assert pair_counts==Counter({('grid',True):1165,('random',True):861,('random',False):5})
if __name__=='__main__':main()

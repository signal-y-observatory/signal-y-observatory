"""Exact fixed-height free-shear test. Enumerate only lower-row origins;
intersect linear integer intervals for the upper-row displacement."""
from itertools import product, combinations
from math import gcd
from collections import Counter
from random import Random
from lattice_search import hull,twice_area,det,sub,check
from primitive_strip_search import complement
from basis_direction_search import directions
from tight_chord_counterexample import P as stress_polygon
SHORT_PENTAGON=((-3,0),(4,1),(5,3),(5,5),(3,4))

def fixed_height(P,K,d):
    w=complement(d)
    Q=[(det(p,w),det(d,p)) for p in P]
    b=min(y for x,y in Q);H=max(y for x,y in Q)-b
    assert H>0
    m=K//H
    if m<1:return None
    bot=[x for x,y in Q if y==b]
    # No origin outside this exact lower-row interval can fit.
    for a in range(max(bot)-m,min(bot)+1):
        low=high=None
        for x,y in Q:
            z=y-b
            if z==0:continue
            l=-((-H*(x-a-m))//z)
            h=H*(x-a)//z
            low=l if low is None else max(low,l)
            high=h if high is None else min(high,h)
            if low>high:break
        if low<=high:
            k=low
            def rec(x,y):return x*d[0]+y*w[0],x*d[1]+y*w[1]
            witness=rec(a,b),rec(m,0),rec(k,H)
            assert check(P,witness,K)
            return d,H,m,a,b,low,high,witness
    return None

def vertex_pair_shears(P):
    K=twice_area(P)
    return next((r for d in directions(P) if (r:=fixed_height(P,K,d)) is not None),None)

def main():
    r=vertex_pair_shears(stress_polygon)
    assert r==((1,-2),14,4,-8,-11,7,7,((-8,5),(4,-8),(7,0)))
    print("stress witness",r)
    pts=list(product(range(4),repeat=2));polys=set()
    for mask in range(1<<len(pts)):
        if mask.bit_count()<5:continue
        h=hull([p for j,p in enumerate(pts) if mask>>j&1])
        if len(h)>=5:polys.add(h)
    rng=Random(2330);extra=set()
    for _ in range(1000):
        h=hull([(rng.randrange(-9,10),rng.randrange(-9,10)) for _ in range(rng.randrange(5,18))])
        if len(h)>=5:extra.add(h)
    C=Counter()
    for group,ps in [('grid',polys),('random',extra-polys)]:
        for P in sorted(ps):
            r=vertex_pair_shears(P)
            C[group,bool(r)]+=1
    assert C==Counter({('grid',True):1165,('random',True):866})
    print(C)
    assert vertex_pair_shears(SHORT_PENTAGON) is None
    K=twice_area(SHORT_PENTAGON)
    assert K==31
    witness=fixed_height(SHORT_PENTAGON,K,(6,5))
    assert witness[-1]==((4,1),(6,5),(-7,-1))
    print("new pentagon vertex-pair failure; unrestricted tight-height witness",witness)

def stress():
    state=20261224
    def rnd(n):
        nonlocal state
        state=(1664525*state+1013904223)&0xffffffff
        return state%n
    seen=0
    for _ in range(10000):
        scale=(3,5,9,16,40,100)[rnd(6)]
        N=5+rnd(8)
        P=hull([(rnd(2*scale+1)-scale,rnd(2*scale+1)-scale) for _ in range(N)])
        if len(P)<3:continue
        seen+=1
        if vertex_pair_shears(P) is None:
            print("vertex-pair tight free-shear failure",seen,P,twice_area(P),flush=True)
            assert seen==1243 and P==SHORT_PENTAGON
            return
    print("stress trials",seen,"failures 0",flush=True)

def unrestricted_tight(P):
    K=twice_area(P)
    a,b,c=max(combinations(P,3),key=lambda z:abs(det(sub(z[1],z[0]),sub(z[2],z[0]))))
    e,f=sub(b,a),sub(c,a); D=abs(det(e,f))
    bounds=[K*(abs(e[i])+abs(f[i]))//D for i in range(2)]
    return next((r for d in product(*(range(-n,n+1) for n in bounds))
                 if d>(0,0) and gcd(*d)==1 and (r:=fixed_height(P,K,d))),None)

def full_stress():
    state=20261224
    def rnd(n):
        nonlocal state
        state=(1664525*state+1013904223)&0xffffffff
        return state%n
    seen=miss=0
    for _ in range(10000):
        scale=(3,5,9,16,40,100)[rnd(6)];N=5+rnd(8)
        P=hull([(rnd(2*scale+1)-scale,rnd(2*scale+1)-scale) for _ in range(N)])
        if len(P)<3:continue
        seen+=1
        if vertex_pair_shears(P) is not None:continue
        miss+=1
        assert unrestricted_tight(P) is not None
    print("stress trials",seen,"vertex-pair misses",miss,"unrestricted tight-height misses",0)
    assert (seen,miss)==(10000,26)

if __name__=='__main__':
    import sys
    main()
    if '--stress' in sys.argv:stress()
    if '--full-stress' in sys.argv:full_stress()

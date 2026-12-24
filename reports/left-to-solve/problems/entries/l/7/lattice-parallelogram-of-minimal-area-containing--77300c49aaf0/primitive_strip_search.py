"""Complete bounded primitive-direction chart search for the two test polygons."""
from itertools import combinations, product
from math import gcd
from lattice_search import det, sub, twice_area, check, hull

def complement(d):
    # Extended Euclid on signed coordinates: a*d_x+b*d_y=1.
    x,y=d
    r,s=abs(x),abs(y)
    a,c,b,e=1,0,0,1
    while s:
        q=r//s
        r,s=s,r-q*s
        a,c=c,a-q*c
        b,e=e,b-q*e
    assert r==1
    a*=1 if x>=0 else -1
    b*=1 if y>=0 else -1
    w=(-b,a)
    assert det(d,w)==1
    return w

def scan(P,K):
    P=hull(P)
    a,b,c=max(combinations(P,3),key=lambda z:abs(det(sub(z[1],z[0]),sub(z[2],z[0]))))
    e,f=sub(b,a),sub(c,a); delta=abs(det(e,f))
    limits=[K*(abs(e[i])+abs(f[i]))//delta for i in range(2)]
    box=list(product(*(range(-n,n+1) for n in limits)))
    best_by_dir={}
    for d in box:
        if gcd(*d)!=1 or d<(0,0):continue
        # Every nonzero original side is a positive integer multiple of a
        # primitive direction; reversing both sides preserves the enclosure.
        w=complement(d)
        Q=[(det(p,w),det(d,p)) for p in P]
        low=min(y for x,y in Q); high=max(y for x,y in Q)
        if high-low>K:continue
        def recover(x,y):
            return (x*d[0]+y*w[0],x*d[1]+y*w[1])
        best=None
        for v in box:
            H=det(d,v)
            if not high-low<=H<=K:continue
            k=det(v,w)
            for b0 in range(high-H,low+1):
                residual=[H*x-k*(y-b0) for x,y in Q]
                L,U=min(residual),max(residual)
                a0=L//H
                m=max(1,-(-U//H)-a0)
                D=m*H
                if D>K or (best is not None and D>=best[0]):continue
                witness=(recover(a0,b0),recover(m,0),v)
                assert check(P,witness,K)
                best=(D,witness)
        if best is not None:best_by_dir[d]=best
    return limits,best_by_dir

def main():
    examples={
        'hexagon':[(-5,5),(-2,-3),(-1,-4),(1,-3),(5,2),(2,3)],
        'pentagon':[(-9,-7),(-6,-7),(1,-6),(4,5),(5,9)],
    }
    for name,P in examples.items():
        P=hull(P); K=twice_area(P)
        limits,result=scan(P,K)
        best=min(result.values())
        edges=[sub(q,p) for p,q in zip(P,P[1:]+P[:1])]
        edge_dirs=[d for d in result if any(det(d,e)==0 for e in edges)]
        assert (K,len(result),len(edge_dirs),best[0]) == {'hexagon':(90,20,0,81),'pentagon':(150,6,1,146)}[name]
        print(name, 'budget',K,'bounds',limits,'feasible primitive directions',len(result),
              'edge directions',len(edge_dirs),'minimum',best)

if __name__=='__main__':main()

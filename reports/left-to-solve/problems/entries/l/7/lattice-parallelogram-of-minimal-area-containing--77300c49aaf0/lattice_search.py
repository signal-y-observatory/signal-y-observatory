"""Integer-only witness search for lattice polygons. No numerical tolerance."""
from itertools import combinations, product
from collections import Counter
import json, random, hashlib, pathlib
def det(a,b): return a[0]*b[1]-a[1]*b[0]
def sub(a,b):return (a[0]-b[0],a[1]-b[1])
def hull(points):
    pts=sorted(set(points))
    def half(points):
        h=[]
        for p in points:
            while len(h)>=2 and det(sub(h[-1],h[-2]),sub(p,h[-1]))<=0:h.pop()
            h.append(p)
        return h
    return tuple(half(pts)[:-1]+half(reversed(pts))[:-1]) if len(pts)>1 else tuple(pts)
def twice_area(p):return abs(sum(det(a,b) for a,b in zip(p,p[1:]+p[:1])))
def check(p, witness,K):
    o,u,v=witness;D=det(u,v)
    return bool(0<D<=K and all(0<=det(sub(x,o),v)<=D and 0<=det(u,sub(x,o))<=D for x in p))
def find(p):
    K=twice_area(p)
    # Any witness passes the same exact determinant membership check.
    xmin=min(x[0] for x in p); xmax=max(x[0] for x in p)
    ymin=min(x[1] for x in p); ymax=max(x[1] for x in p)
    box=((xmin,ymin),(xmax-xmin,0),(0,ymax-ymin))
    if check(p,box,K):return box,'box'
    a,b,c=max(combinations(p,3),key=lambda z:abs(det(sub(z[1],z[0]),sub(z[2],z[0]))))
    e,f=sub(b,a),sub(c,a);delta=abs(det(e,f)); assert delta>0
    bounds=tuple(K*(abs(e[i])+abs(f[i]))//delta for i in range(2))
    sides=[]
    for w in product(*(range(-b,b+1) for b in bounds)):
        if w==(0,0) or abs(det(e,w))>K or abs(det(f,w))>K:continue
        # Changing a side sign is just a different origin for the same parallelogram.
        if w[0]<0 or (w[0]==0 and w[1]<0):continue
        vals=[det(w,x) for x in p]
        lo,hi=min(vals),max(vals)
        if hi-lo<=K:sides.append((w,lo,hi))
    sides.sort(key=lambda z:(abs(z[0][0])+abs(z[0][1]),z[0]))
    for (u,ul,uh),(v,vl,vh) in combinations(sides,2):
        D=det(u,v)
        if not D:continue
        if D<0:u,v=v,u;ul,uh,vl,vh=vl,vh,ul,uh;D=-D
        if D>K or uh-ul>D or vh-vl>D:continue
        # det(o,v) and det(u,o) are integers in these exact intervals.
        for q in range(-vl-D,-vh+1):
            for r in range(uh-D,ul+1):
                x=q*u[0]+r*v[0];y=q*u[1]+r*v[1]
                if x%D or y%D:continue
                w=((x//D,y//D),u,v)
                assert check(p,w,K)
                return w,'search'
    return None,'none'
def main():
    pts=list(product(range(4),repeat=2));polys=set()
    for mask in range(1<<len(pts)):
        if mask.bit_count()<5:continue
        h=hull([p for j,p in enumerate(pts) if mask>>j&1])
        if len(h)>=5:polys.add(h)
    rng=random.Random(2330);extra=set()
    for _ in range(1000):
        h=hull([(rng.randrange(-9,10),rng.randrange(-9,10)) for _ in range(rng.randrange(5,18))])
        if len(h)>=5:extra.add(h)
    receipt=[];counts=Counter();failed=[]
    for group,ps in [('all_4x4_grid_hulls',sorted(polys)),('seeded_random_hulls',sorted(extra-polys))]:
        for p in ps:
            w,method=find(p);counts[(group,method)]+=1
            if w is None:failed.append((p,twice_area(p)))
            else:assert check(p,w,twice_area(p))
            receipt.append(dict(group=group,vertices=p,twice_area=twice_area(p),witness=w,method=method))
    path=pathlib.Path('lattice-search-results.json')
    path.write_text(json.dumps(receipt,separators=(',',':'))+'\n')
    print({str(k):v for k,v in counts.items()})
    print('failed',failed[:10],len(failed))
    print('sha256',hashlib.sha256(path.read_bytes()).hexdigest())
    print('max_select',max((len(x['vertices']) for x in receipt),default=0))
if __name__=='__main__':main()

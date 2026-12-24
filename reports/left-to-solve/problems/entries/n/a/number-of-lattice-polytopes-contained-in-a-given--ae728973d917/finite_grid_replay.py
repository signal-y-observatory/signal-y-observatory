"""Exact integer-grid reverse search; exhaustive comparison only for validation."""
from collections import Counter
from itertools import combinations

points = [(x, y) for y in range(3) for x in range(3)]
N = len(points)
S = frozenset(range(N))

def det(a, b, c):
    return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])

def on_segment(a, b, p):
    return det(a,b,p) == 0 and sum((p[i]-a[i])*(p[i]-b[i]) for i in range(2)) <= 0

def in_triangle(a, b, c, p):
    sign = det(a,b,c)
    if not sign:
        return any(on_segment(u,v,p) for u,v in [(a,b),(b,c),(c,a)])
    return all(sign*det(u,v,p) >= 0 for u,v in [(a,b),(b,c),(c,a)])

admission_calls = 0

def admitted(B):
    global admission_calls
    admission_calls += 1
    # Carathéodory in the plane: a witness has at most three sites.
    triples = [tuple(points[i] for i in t) for t in combinations(sorted(B),3)]
    if not any(det(*t) for t in triples):
        return False
    return not any(in_triangle(*t,points[i]) for i in S-B for t in triples)

def parent(B):
    if B == S:
        return S
    return next(B|{i} for i in sorted(S-B) if admitted(B|{i}))

seen = set()
checks = 0
def walk(B):
    global checks
    assert B not in seen
    seen.add(B)
    for i in sorted(B):
        checks += 1
        C = B-{i}
        if admitted(C) and parent(C) == B:
            walk(C)

if __name__ == '__main__':
    walk(S)
    calls = admission_calls
    charge = sum(len(B)*(N-len(B)+2) for B in seen)
    assert calls <= charge
    exhaustive = {frozenset(i for i in S if (mask >> i)&1)
                  for mask in range(1<<N)}
    assert seen == {B for B in exhaustive if admitted(B)}
    print('Outputs:', len(seen), 'edges:', len(seen)-1, 'candidate deletions:', checks)
    print('Admission tests:', calls, 'full scan budget:', charge)
    print('Depths:', dict(sorted(Counter(N-len(B) for B in seen).items())))

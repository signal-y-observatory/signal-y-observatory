"""Exact finite test of the edge-direction restriction, not a universal proof."""
from itertools import product

P = [(-5, 5), (-2, -3), (-1, -4), (1, -3), (5, 2), (2, 3)]

def det(a, b):
    return a[0]*b[1] - a[1]*b[0]

def sub(a, b):
    return a[0]-b[0], a[1]-b[1]

def intervals(u, v):
    D = det(u, v)
    q = [det(p, v) for p in P]
    r = [det(u, p) for p in P]
    return D, max(q)-D, min(q), max(r)-D, min(r)

def origins(u, v):
    D, q0, q1, r0, r1 = intervals(u, v)
    for q in range(q0, q1+1):
        for r in range(r0, r1+1):
            x, y = q*u[0]+r*v[0], q*u[1]+r*v[1]
            if x % D == y % D == 0:
                yield x//D, y//D

edges = [sub(b, a) for a, b in zip(P, P[1:]+P[:1])]
K = sum(det(a, b) for a, b in zip(P, P[1:]+P[:1]))
assert K == 90
# The general Lean side bound uses the original triangle P[0],P[2],P[4].
a, e, f = P[0], sub(P[2], P[0]), sub(P[4], P[0])
M = [K*(abs(e[i])+abs(f[i]))//abs(det(e,f)) for i in range(2)]
assert M == [16, 13]
box = list(product(range(-M[0], M[0]+1), range(-M[1], M[1]+1)))
survivors = []
for u in box:
    if u == (0, 0) or all(det(u, d) for d in edges):
        continue
    for v in box:
        D, q0, q1, r0, r1 = intervals(u, v)
        if 0 < D <= K and q0 <= q1 and r0 <= r1:
            survivors.append((u, v))
            assert not list(origins(u, v))
expected = [((7,-7),(6,6)),((-7,7),(-6,-6)),((8,4),(-6,8)),
            ((-8,-4),(6,-8)),((8,4),(-4,9)),((-8,-4),(4,-9))]
assert sorted(survivors) == sorted(expected)
assert (6,-6) in list(origins((0,8),(-11,3)))
assert det((0,8),(-11,3)) == 88
print("Doubled polygon area:", K)
print("Six oriented side pairs survive the interval test; none has integer corners.")
print("Unrestricted lattice enclosure: (6,-6), (0,8), (-11,3), determinant 88.")

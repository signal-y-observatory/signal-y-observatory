"""Counterexample to selecting an original-vertex extreme-row chord.

Not a counterexample to a factor-two lattice parallelogram.
The deterministic discovery run is optional; the fixed witness has a
separate Lean proof of both the obstruction and the unrestricted enclosure.
"""
from itertools import combinations
from lattice_search import hull, twice_area, det, sub, find, check
from chord_section_search import first, vertex_pair_only
from basis_direction_search import recover
from primitive_strip_search import scan

P = ((-5,-1),(-2,-2),(3,-3),(0,2),(-2,5),(-4,2))

def discover():
    state=20261224
    def rnd(n):
        nonlocal state
        state=(1664525*state+1013904223)&0xffffffff
        return state%n
    seen=pair_fail=0
    for _ in range(50000):
        scale=(3,5,9,16,40,100)[rnd(6)]
        N=5+rnd(8)
        Q=hull([(rnd(2*scale+1)-scale,rnd(2*scale+1)-scale) for _ in range(N)])
        if len(Q)<3:continue
        seen+=1
        if vertex_pair_only(Q) is not None:continue
        pair_fail+=1
        if recover(Q)[2] is None:
            print("first two-step failure",seen,"pair failures",pair_fail,Q)
            assert Q==P and seen==2961 and pair_fail==19
            return
    raise AssertionError("expected counterexample not found")

def main():
    assert hull(P)==P
    K=twice_area(P)
    assert K==60
    assert vertex_pair_only(P) is None
    corridor,tested,result=recover(P)
    assert (corridor,tested,result)==(82,56,None)
    assert first(P) is None
    w,_=find(P)
    assert w==((-8,5),(4,-8),(7,0)) and check(P,w,K)
    assert det(w[1],w[2])==56
    limits,feasible=scan(P,K)
    assert min(x[0] for x in feasible.values())==56
    print("doubled area",K,"no two-step rule, no unrestricted original-chord chart",
          "unrestricted enclosure",w,"area",det(w[1],w[2]))
    print("bounded scan",limits,"minimum",min(x[0] for x in feasible.values()))

if __name__=='__main__':
    import sys
    main()
    if '--discover' in sys.argv:discover()

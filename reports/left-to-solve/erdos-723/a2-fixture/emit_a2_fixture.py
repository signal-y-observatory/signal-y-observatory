
"""Emit and replay one synthetic, addressed A2 DIMACS fixture. Standard library only."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import gzip
import hashlib
import json
import sys

LIMIT = 12160
R, C, PRE = 37, 19, 5

def fixture():
    pairs = [p for p in combinations(range(6), 2) if p not in
             {(0, 1), (1, 2), (2, 3), (3, 4)}]
    masks = [sum(1 << (5-i) for i in p) for p in pairs]
    masks += [1 << (5-i) for i in range(6) for _ in range(5-sum(i in p for p in pairs))]
    A = [[int(bool(m & (1 << (5-i)))) for m in sorted(masks, reverse=True)] for i in range(6)]
    column_totals = [9-2*sum(row[j] for row in A) for j in range(C)]
    P = [[int(j == k) for j in range(PRE)]
         for k in range(PRE) for _ in range(column_totals[k])]
    P += [[0]*PRE for _ in range(R-len(P))]
    return {"scope": "synthetic local A2 fixture, not a catalog SAT case", "A1": A, "prefix": P}

def number(addr):
    kind, *parts = addr
    if kind == "input":
        i, j = parts
        assert 0 <= i < R and 0 <= j < 14
        return 1 + 14*i + j
    a, p, q = parts
    if kind == "row":
        assert 0 <= a < R and 0 <= p < 20 and 0 <= q < 5
        return 519 + 100*a + 5*p + q
    assert kind == "column" and 0 <= a < C and 0 <= p < 38 and 0 <= q < 11
    return 4219 + 418*a + 11*p + q

def address(v):
    assert 1 <= v <= LIMIT
    if v <= 518:
        return ("input", *divmod(v-1, 14))
    if v <= 4218:
        r, rem = divmod(v-519, 100)
        return ("row", r, *divmod(rem, 5))
    c, rem = divmod(v-4219, 418)
    return ("column", c, *divmod(rem, 11))

def emit(data):
    A, P = data["A1"], data["prefix"]
    def cell(i,j):
        return bool(P[i][j]) if j < PRE else number(("input",i,j-PRE))
    def neg(x):
        return not x if type(x) is bool else -x
    def keep(xs):
        return None if any(x is True for x in xs) else tuple(x for x in xs if x is not False)
    clauses = []
    def add(*xs):
        v = keep(xs)
        if v is not None:
            clauses.append(v)
    def exact(kind, ix, bits, k):
        def w(i,q): return number((kind,ix,i,q))
        n = len(bits)
        for i in range(n+1):
            add(w(i,0))
        for q in range(1,k+2):
            add(-w(n,q))
        for i,b in enumerate(bits):
            for q in range(k+1):
                l,r,o = w(i+1,q),w(i+1,q+1),w(i,q+1)
                add(neg(b),-l,o)
                add(neg(b),l,-o)
                add(b,-r,o)
                add(b,r,-o)
        add(w(0,k))
        add(-w(0,k+1))
    for i in range(R):
        exact("row",i,[cell(i,j) for j in range(C)],3)
    for j in range(C):
        exact("column",j,[cell(i,j) for i in range(R)],9-2*sum(a[j] for a in A))
    for j,k in combinations(range(C),2):
        for i,m in combinations(range(R),2):
            add(neg(cell(i,j)),neg(cell(m,j)),neg(cell(i,k)),neg(cell(m,k)))
        for a in A:
            for m in range(R):
                add(not a[j],neg(cell(m,j)),not a[k],neg(cell(m,k)))
    return clauses

def replay(data, dimacs):
    A,P = data["A1"],data["prefix"]
    assert len(A)==6 and all(len(a)==C and set(a)<={0,1} and sum(a)==5 for a in A)
    assert all(sum(x*y for x,y in zip(a,b))<=1 for a,b in combinations(A,2))
    assert A[0] == [1]*PRE+[0]*(C-PRE)
    assert all(tuple(a)>=tuple(b) for a,b in zip(zip(*A),list(zip(*A))[1:]))
    targets = [9-2*sum(a[j] for a in A) for j in range(C)]
    assert len(P)==R and all(len(p)==PRE and set(p)<={0,1} and sum(p)<=1 for p in P)
    assert [sum(p[j] for p in P) for j in range(PRE)] == targets[:PRE]
    assert all(number(address(v)) == v for v in range(1,LIMIT+1))
    lines = dimacs.splitlines()
    kind, mode, bound, expected_n = lines[0].split()
    assert (kind,mode,int(bound)) == ("p","cnf",LIMIT)
    got = Counter()
    for line in lines[1:]:
        v = list(map(int,line.split()))
        assert v and v[-1]==0 and all(0<abs(x)<=LIMIT for x in v[:-1])
        got[tuple(sorted((address(abs(x)), x>0) for x in v[:-1]))] += 1
    assert sum(got.values()) == int(expected_n)

    # Independent symbolic replay. A forbidden assignment contributes one
    # disjunction of the opposite literals, dropping fixed-satisfied clauses.
    want = Counter()
    def forbid(*assignment):
        if any(type(a) is bool and a != value for a,value in assignment):
            return
        want[tuple(sorted((a,not value) for a,value in assignment if type(a) is not bool))] += 1
    def cell(i,j):
        return bool(P[i][j]) if j<PRE else ("input",i,j-PRE)
    def units_and_gates(group, ix, bits, k):
        n=len(bits)
        for i in range(n+1):
            forbid(((group,ix,i,0),False))
        for q in range(1,k+2):
            forbid(((group,ix,n,q),True))
        forbid(((group,ix,0,k),False))
        forbid(((group,ix,0,k+1),True))
        for i,b in enumerate(bits):
            for q in range(1,k+2):
                o=(group,ix,i,q)
                for switch in (False,True):
                    selected=(group,ix,i+1,q-int(switch))
                    for value in (False,True):
                        forbid((b,switch),(selected,value),(o,not value))
    for i in range(R):
        units_and_gates("row",i,[cell(i,j) for j in range(C)],3)
    for j,k in enumerate(targets):
        units_and_gates("column",j,[cell(i,j) for i in range(R)],k)
    for i,m in combinations(range(R),2):
        common=[(cell(i,j),cell(m,j)) for j in range(C)]
        for (u,v),(w,x) in combinations(common,2):
            forbid((u,True),(v,True),(w,True),(x,True))
    for a in A:
        marked=[j for j,x in enumerate(a) if x]
        for m in range(R):
            for j,k in combinations(marked,2):
                forbid((cell(m,j),True),(cell(m,k),True))
    assert got == want, (sum((got-want).values()),sum((want-got).values()))
    return {"reserved_ids": LIMIT, "clauses": int(expected_n),
            "literal_occurrences": sum(len(c)*n for c,n in got.items()),
            "empty_clauses": got[()],
            "suffix_column_targets": targets[PRE:],
            "sha256_uncompressed": hashlib.sha256(dimacs.encode("ascii")).hexdigest()}

def main(out):
    out.mkdir(parents=True,exist_ok=True)
    data=fixture()
    clauses=emit(data)
    dimacs=f"p cnf {LIMIT} {len(clauses)}\n" + "".join(
        " ".join(map(str,(*clause,0)))+"\n" for clause in clauses)
    (out/"A2Fixture.json").write_text(json.dumps(data,indent=2)+"\n",encoding="utf8")
    (out/"A2Fixture.cnf.gz").write_bytes(gzip.compress(dimacs.encode("ascii"),mtime=0))
    rendered=gzip.decompress((out/"A2Fixture.cnf.gz").read_bytes()).decode("ascii")
    result=replay(json.loads((out/"A2Fixture.json").read_text(encoding="utf8")),rendered)
    (out/"A2FixtureReplay.json").write_text(json.dumps(result,indent=2)+"\n",encoding="utf8")
    print(json.dumps(result,indent=2))

if __name__ == "__main__":
    main(Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).resolve().parent)

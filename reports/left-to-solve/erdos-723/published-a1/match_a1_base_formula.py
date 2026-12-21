
"""Map the archived A1 CNF to rectangle, threshold-count, and lex clauses."""
from collections import Counter
from hashlib import sha256
from itertools import combinations
from pathlib import Path
import json,sys
CNF_SHA="21182fb700286772e91770b75eaa4c3ead36f6b8c0f34deae3395499e14a1ada"
def cell(i,j): return 100*(i+1)+(j+1)
def threshold(i,j,k): return 721+112*i+6*j+k-1
def lex_column(j,k): return 1393+5*j+k
def lex_row(i,k): return 1483+18*i+k
def rectangles():
    for i,m in combinations(range(6),2):
        for j,k in combinations(range(19),2):
            yield [-cell(i,j),-cell(i,k),-cell(m,j),-cell(m,k)]
def row_totals():
    for i in range(6):
        x=cell(i,0)
        for k in range(1,7):
            s=threshold(i,0,k)
            yield [-s,x]
            yield [-x,s] if k==1 else [-s]
        for j in range(1,19):
            x=cell(i,j)
            for k in range(1,7):
                t=threshold(i,j-1,k)
                s=threshold(i,j,k)
                u=threshold(i,j-1,k-1)
                if j==18 and k==5:
                    yield [t,x]
                    yield [t,u]
                elif j==18 and k==6:
                    yield [-t]
                    yield [-u,-x]
                elif k==1:
                    yield [-t,s]
                    yield [-x,s]
                    yield [-s,t,x]
                else:
                    yield [-t,s]
                    yield [-u,-x,s]
                    yield [-s,t,x]
                    yield [-s,t,u]
def lex(left,right,signal):
    for k,(a,b) in enumerate(zip(left,right)):
        guard=[] if k==0 else [-signal(k-1)]
        yield [-b,a,*guard]
        if k+1<len(left):
            yield [-b,signal(k),*guard]
            yield [a,signal(k),*guard]
def lex_columns():
    for j in range(18):
        yield from lex([cell(i,j) for i in range(6)],
                       [cell(i,j+1) for i in range(6)],lambda k:lex_column(j,k))
def lex_rows():
    for i in range(5):
        yield from lex([cell(i,j) for j in range(19)],
                       [cell(i+1,j) for j in range(19)],lambda k:lex_row(i,k))
def assignment(A):
    assert len(A)==6 and all(len(r)==19 and set(r)<={0,1} and sum(r)==5 for r in A)
    assert all(u>=v for u,v in zip(A,A[1:]))
    cols=list(zip(*A))
    assert all(u>=v for u,v in zip(cols,cols[1:]))
    assert all(sum(a*b for a,b in zip(u,v))<=1 for u,v in combinations(A,2))
    z={cell(i,j):bool(A[i][j]) for i in range(6) for j in range(19)}
    for i in range(6):
        for j in range(19):
            for k in range(1,(5 if j==18 else 7)):
                z[threshold(i,j,k)]=sum(A[i][:j+1])>=k
    for j in range(18):
        for k in range(5):
            z[lex_column(j,k)]=cols[j][:k+1]==cols[j+1][:k+1]
    for i in range(5):
        for k in range(18):
            z[lex_row(i,k)]=A[i][:k+1]==A[i+1][:k+1]
    return z
def main(src,out,audit):
    data=src.read_bytes()
    assert sha256(data).hexdigest()==CNF_SHA
    head,*lines=data.decode("ascii").splitlines()
    assert head=="p cnf 1572 5660"
    clauses=[]
    for line in lines:
        c=list(map(int,line.split()))
        assert c[-1]==0
        clauses.append(c[:-1])
    families={func.__name__:list(func()) for func in
              (rectangles,row_totals,lex_columns,lex_rows)}
    compare=lambda cs:Counter(tuple(sorted(c)) for c in cs)
    expected=[c for family in families.values() for c in family]
    assert compare(clauses)==compare(expected),(compare(clauses)-compare(expected),compare(expected)-compare(clauses))
    A=json.loads(audit.read_text(encoding="utf8"))["matrix_rows_in_archive_order"]
    z=assignment(A)
    assert all(any(z[abs(x)]==(x>0) for x in c) for c in clauses)
    tested=[]
    for name in ("a1.recorded","a1.rejected"):
        for line in (src.parent/name).read_text(encoding="ascii").splitlines():
            tag,*marks,last=line.split()
            assert tag=="a" and last=="0"
            A=[[0]*19 for _ in range(6)]
            for v in map(int,marks):
                row,col=divmod(v,100)
                assert 1<=row<=6 and 1<=col<=19
                A[row-1][col-1]=1
            z=assignment(A)
            assert all(any(z[abs(x)]==(x>0) for x in c) for c in clauses)
            tested.append(name)
    assert len(tested)==3366
    receipt={"scope":"archived A1 base formula only","cnf_sha256":CNF_SHA,
             "matched_clauses":len(clauses),"family_counts":{k:len(v) for k,v in families.items()},
             "first_recorded_A1_extension_checked":True,
             "all_archived_A1_extensions_checked":len(tested),
             "universal_geometry_to_CNF_lean_proof":False}
    out.write_text(json.dumps(receipt,indent=2)+"\n",encoding="utf8")
    print(json.dumps(receipt,indent=2))
if __name__=="__main__":
    main(*(Path(x) for x in sys.argv[1:]))

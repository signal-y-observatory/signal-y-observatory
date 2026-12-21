
"""Check every archive A1 blocker, label map, and distinct representative."""
from collections import Counter
from hashlib import sha256
from itertools import combinations, permutations
from pathlib import Path
import json
import sys

def digest(path):
    return sha256(path.read_bytes()).hexdigest()

def cnf(path):
    head,*lines=path.read_text(encoding="ascii").splitlines()
    a,b,n,m=head.split()
    assert (a,b)==("p","cnf") and len(lines)==int(m)
    out=[]
    for line in lines:
        lits=list(map(int,line.split()))
        assert lits and lits[-1]==0 and all(0<abs(x)<=int(n) for x in lits[:-1])
        out.append(tuple(lits[:-1]))
    return int(n),out

def matrices(path):
    output=[]
    for line in path.read_text(encoding="ascii").splitlines():
        start,*vals,end=line.split()
        assert start=="a" and end=="0"
        marks=tuple(map(int,vals))
        assert len(set(marks))==len(marks)==30
        a=[[0]*19 for _ in range(6)]
        for v in marks:
            i,j=divmod(v,100)
            assert 1<=i<=6 and 1<=j<=19
            a[i-1][j-1]=1
        assert all(sum(row)==5 for row in a)
        assert all(sum(x*y for x,y in zip(u,v))<=1 for u,v in combinations(a,2))
        output.append((marks,tuple(map(tuple,a))))
    return output

def labels(path):
    for line in path.read_text(encoding="ascii").splitlines():
        p=list(map(int,line.split()))
        assert len(p)==25 and sorted(p[:6])==list(range(6)) and sorted(p[6:])==list(range(6,25))
        yield p[:6],[j-6 for j in p[6:]]

def carry(a,label):
    rows,cols=label
    value=tuple(tuple(a[i][j] for j in cols) for i in rows)
    invr=[rows.index(i) for i in range(6)]
    invc=[cols.index(j) for j in range(19)]
    assert tuple(tuple(value[i][j] for j in invc) for i in invr)==a
    return value

def row_maps():
    for p in permutations(range(6)):
        yield [sum(((mask>>old)&1)<<new for new,old in enumerate(p)) for mask in range(64)]

def exact_key(a,maps):
    cols=[sum(a[i][j]<<i for i in range(6)) for j in range(19)]
    # Comparing column multisets handles every column permutation at once.
    # The minimum over all 6! row permutations is exact, not a hash.
    return min(tuple(sorted(table[mask] for mask in cols)) for table in maps)

def main(source,out):
    names=("a1.cnf","a1.check.cnf","a1.proof","a1.recorded","a1.recorded.lab","a1.rejected","a1.rejected.lab")
    hashes={name:digest(source/name) for name in names}
    assert hashes["a1.check.cnf"]=="0757f2db449a61f1693f1ff656bed7a0f5671d4c39c1c4c8426d339d268d9d36"
    assert hashes["a1.proof"]=="7a6e4327bb015cea792941b19187cc05b71d7c3c707e525d0672a5223f3da9e6"
    groups=[matrices(source/name) for name in ("a1.recorded","a1.rejected")]
    lamps=[list(labels(source/name)) for name in ("a1.recorded.lab","a1.rejected.lab")]
    accepted,rejected=groups
    assert list(map(len,groups))==list(map(len,lamps))==[66,3300]
    base_n,base=cnf(source/"a1.cnf")
    all_n,checked=cnf(source/"a1.check.cnf")
    assert base_n==all_n==1572 and len(base)==5660 and len(checked)==9026
    assert checked[:len(base)]==base
    want=[tuple(sorted(-v for v in marks)) for marks,_ in accepted+rejected]
    got=[tuple(sorted(cl)) for cl in checked[len(base):]]
    assert len(set(want))==3366 and Counter(got)==Counter(want)
    normalized={carry(a,l):i+1 for i,((_,a),l) in enumerate(zip(accepted,lamps[0]))}
    assert len(normalized)==66
    witnesses=[]
    for ((_,a),lab) in zip(rejected,lamps[1]):
        witnesses.append(normalized[carry(a,lab)])
    counts=Counter(witnesses)
    maps=list(row_maps())
    assert len(maps)==720 and len({exact_key(a,maps) for _,a in accepted})==66
    receipt={"scope":"archived A1 enumeration only","archive":"https://zenodo.org/records/4310317",
             "member_sha256":hashes,"original_model_clauses":len(base),
             "matched_blockers":len(got),"same_blocker_order_as_recorded_then_rejected":got==want,
             "recorded_representatives":66,"verified_rejected_label_maps":len(witnesses),
             "exact_distinct_representatives":66,"row_permutations_per_exact_key":len(maps),
             "rejected_counts_by_representative_1_based":[counts[i] for i in range(1,67)]}
    out.write_text(json.dumps(receipt,indent=2)+"\n",encoding="utf8")
    print(json.dumps({k:v for k,v in receipt.items() if k not in
                      ("member_sha256","rejected_counts_by_representative_1_based")},indent=2))

if __name__=="__main__":
    main(Path(sys.argv[1]),Path(sys.argv[2]))

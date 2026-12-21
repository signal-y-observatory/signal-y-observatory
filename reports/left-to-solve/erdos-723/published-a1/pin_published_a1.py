
"""Check the first recorded A1, retaining its archived one-based addresses."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import hashlib
import json
import sys

RECORD = "https://zenodo.org/records/4310317"
ARCHIVE_SHA256 = "06a0e2ecea511282d0d2f1064e00b500bb1b7e880cea3edefcaaa169747b4bda"

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def read_cnf(path):
    head, *body = path.read_text(encoding="ascii").splitlines()
    p, cnf, size, count = head.split()
    assert (p,cnf)==("p","cnf")
    out=[]
    for line in body:
        row=list(map(int,line.split()))
        assert row and row[-1]==0 and all(0<abs(x)<=int(size) for x in row[:-1])
        out.append(tuple(row[:-1]))
    assert len(out)==int(count)
    return int(size),out

def main(archive, source, out):
    assert sha(archive)==ARCHIVE_SHA256
    recorded=(source/"a1.recorded").read_text(encoding="ascii").splitlines()
    labels=(source/"a1.recorded.lab").read_text(encoding="ascii").splitlines()
    assert len(recorded)==len(labels)==66
    key,*raw,end=recorded[0].split()
    assert key=="a" and end=="0"
    positives=list(map(int,raw))
    assert len(set(positives))==len(positives)==30 and all(x>0 for x in positives)
    def decode(v):
        i,j=divmod(v,100)
        assert 1<=i<=6 and 1<=j<=19
        return i-1,j-1
    for i in range(6):
        for j in range(19):
            assert decode(100*(i+1)+(j+1))==(i,j)
    coords=set(map(decode,positives))
    A=[[int((i,j) in coords) for j in range(19)] for i in range(6)]
    assert [sum(a) for a in A]==[5]*6
    assert all(sum(x*y for x,y in zip(a,b))<=1 for a,b in combinations(A,2))
    assert all(tuple(a)>=tuple(b) for a,b in zip(zip(*A),list(zip(*A))[1:]))
    addr=list(map(int,labels[0].split()))
    row,col=addr[:6],[x-6 for x in addr[6:]]
    assert sorted(row)==list(range(6)) and sorted(col)==list(range(19))
    canonical=[[A[r][c] for c in col] for r in row]
    row_inverse=[row.index(i) for i in range(6)]
    col_inverse=[col.index(j) for j in range(19)]
    assert [[canonical[r][c] for c in col_inverse] for r in row_inverse]==A
    baseN,base=read_cnf(source/"a1.cnf")
    checkN,check=read_cnf(source/"a1.check.cnf")
    assert baseN==checkN and check[:len(base)]==base
    blocked=tuple(sorted(-v for v in positives))
    matches=[i+1 for i,c in enumerate(check) if tuple(sorted(c))==blocked]
    assert len(matches)==1 and matches[0]>len(base)
    files={n:sha(source/n) for n in ("a1.recorded","a1.recorded.lab","a1.cnf","a1.check.cnf","a1.proof")}
    receipt={"scope":"first recorded A1, not an A2 or main-search case","record":RECORD,
             "archive":"w19-a1.7z","archive_sha256":ARCHIVE_SHA256,"member_sha256":files,
             "record_line_1_based":1,"positive_variables":positives,
             "matrix_rows_in_archive_order":A,
             "canonical_rows_new_to_old_0_based":row,"canonical_columns_new_to_old_0_based":col,
             "blocking_clause_1_based_in_check_cnf":matches[0],
             "base_clause_count":len(base),"check_clause_count":len(check),
             "archived_proof_replayed":False}
    out.write_text(json.dumps(receipt,indent=2)+"\n",encoding="utf8")
    print(json.dumps({k:receipt[k] for k in ("record_line_1_based","blocking_clause_1_based_in_check_cnf",
          "base_clause_count","check_clause_count","member_sha256")},indent=2))

if __name__=="__main__":
    main(*(Path(a) for a in sys.argv[1:]))

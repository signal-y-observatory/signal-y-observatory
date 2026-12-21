
"""Compact sparse proof clause IDs for the Lean LRAT checker; keep literal numbers unchanged."""
from pathlib import Path
import gzip
import hashlib
import sys

ORIGINAL_SHA = "a0cbca7b745ca6a2ce4696594b21a939f115973bd17ba404b71860ac8134d9de"
def main(raw_path, dest):
    raw = raw_path.read_bytes()
    assert hashlib.sha256(raw).hexdigest() == ORIGINAL_SHA
    ids = {i:i for i in range(1,9027)}
    active = set(ids)
    newest = 9026
    out = []
    for line in raw.decode("ascii").splitlines():
        parts = line.split()
        if not parts:
            continue
        old = int(parts[0])
        if parts[1] == "d":
            tail = list(map(int, parts[2:]))
            assert tail[-1] == 0
            dead = tail[:-1]
            assert all(i in ids for i in dead)
            active.difference_update(dead)
            out.append(" ".join(map(str, [newest,"d",*[ids[i] for i in dead],0])))
        else:
            assert old not in ids
            tail = list(map(int, parts[1:]))
            cut = tail.index(0)
            lits,hints = tail[:cut],tail[cut+1:-1]
            assert tail[-1] == 0 and all(1<=abs(v)<=1572 for v in lits)
            assert all(h>0 and h in active for h in hints)
            newest += 1
            ids[old] = newest
            active.add(old)
            out.append(" ".join(map(str, [newest,*lits,0,*[ids[h] for h in hints],0])))
    assert newest-9026==4008 and len(out)==7484
    trace=("\n".join(out)+"\n").encode("ascii")
    dest.write_bytes(trace)
    (dest.with_suffix(dest.suffix+".gz")).write_bytes(gzip.compress(trace,mtime=0))
    print("NORMALIZED_LRAT_SHA256="+hashlib.sha256(trace).hexdigest())
    print("NORMALIZED_ACTIONS="+str(len(out)))
if __name__=="__main__":
    main(*(Path(a) for a in sys.argv[1:]))

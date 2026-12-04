#!/usr/bin/env python3
"""Append CP87 to the exact published R14; usage: python build_r15.py R14.pdf R15.pdf."""
import hashlib, shutil, sys
from pathlib import Path
import pymupdf as fitz
source, output = map(Path, sys.argv[1:])
assert hashlib.sha256(source.read_bytes()).hexdigest() == "cc4e2a8e0947d3d361b38330ccd2983d3979bfccfc7fb9463a0bdae7cc2ed59b"
assert source.resolve()!=output.resolve() and not output.exists()
shutil.copyfile(source,output)
d=fitz.open(output)
assert len(d)==383
R=fitz.Rect
navy,muted,gold,light=(.09,.16,.26),(.25,.31,.39),(.60,.43,.20),(.94,.96,.98)
url="https://github.com/signal-y-observatory/signal-y-observatory/blob/c3f1ee288d4ac98fa11200c5093bc781d541511b/"
def box(p,r,t,pt=11,b=False,c=navy):
    remain=p.insert_textbox(R(r),t,fontsize=pt,fontname="hebo" if b else "helv",color=c,lineheight=1.23)
    assert remain>=0,(p.number+1,t,remain)
def section(p,y,title,body,h):
    box(p,(54,y,558,y+22),title,13,True)
    box(p,(54,y+24,558,y+24+h),body)
def link(p,y,label,path):
    box(p,(54,y,558,y+18),label,10,True)
    p.insert_link({"kind":fitz.LINK_URI,"from":R(54,y-2,558,y+18),"uri":url+path})
p=d[0]
for r in [(50,337,561,418),(50,433,561,581),(60,590,552,631)]:
    p.add_redact_annot(R(r),fill=(1,1,1),cross_out=False)
p.apply_redactions(images=0,graphics=0)
box(p,(62,342,550,382),"Cumulative Recovery 406-R15",23,True)
box(p,(62,386,550,418),"Working draft | 384 physical pages | Ordered occurrence recovery",12,c=muted)
section(p,436,"What Lean now checks","R14 center proofs remain in force. Independent binary occurrence IDs, historical nonreuse and automatic receipts now establish exact backward recovery for every successful finite replay.",66)
section(p,524,"Verification boundary","Generalized occurrence arity, minimal receipts, formal Lean-Rust refinement and full manuscript certification remain open. The earlier corrections and Setspace results are retained.",55)
p.draw_rect(R(62,596,550,620),color=None,fill=light)
box(p,(69,600,545,618),"Read the ordered occurrence recovery supplement (p. 384)",10,True)
p=d.new_page(width=612,height=792)
box(p,(54,42,558,64),"SIGNAL Y / 406-R15 VERIFICATION SUPPLEMENT",10,True,gold)
p.draw_line((54,66),(558,66),color=gold,width=.8)
box(p,(54,84,558,130),"Ordered occurrence recovery",26,True)
box(p,(54,137,558,175),"CP-SY-AUD-004.87 | Source c3f1ee2 | Binary integer endpoints",11,c=muted)
section(p,180,"Affine, exact and residue layers","An event e has an independent natural ID and integer endpoints A, B. Its retained shape is (ID, A, B - A), with exact inverse. Modulo 3 projection preserves ID, not the original endpoints. Exact admission removes only the selected ID and appends fresh occurrences in order.",75)
section(p,282,"Historical admission and witnesses","Valid states retain unique live IDs and an ordered, duplicate-free history of used IDs. A replacement must consume a live ID and introduce distinct IDs absent from that history. The generated receipt retains the ordered prefix and suffix, consumed shape, created events and prior used IDs.",85)
p.draw_rect(R(54,393,558,449),color=None,fill=light)
box(p,(65,402,547,422),"For every successful finite replay from S to T with receipts Rs:",11,True)
box(p,(65,426,547,447),"undoReplay T Rs = some S    (replay_roundtrip)",11)
section(p,464,"Verification evidence","35 Lean declarations in eight registered modules, standard axioms only. Integrated build: 611 jobs, exit 0, 75.14 s. Rust library: 158 passed, zero failed or ignored; 41.39 s test execution. Targeted cases include 4096 replacements and 256 consecutive steps.",73)
section(p,567,"Scope","Receipts retain full witnesses, not minimal storage. Rust uses u64 IDs, i64 endpoints and i128 differences. Formal Rust refinement, generalized arity, separate integration tests and the full analytical rerun remain open.",62)
link(p,658,"Lean: finite replay and validity","AuditOccurrenceIdentityReplay.lean")
link(p,680,"Rust implementation and regression","rust/src/occurrence_identity.rs")
link(p,702,"Verification ledger and scope","VERIFICATION.md")
p.draw_line((54,726),(558,726),color=gold,width=.7)
box(p,(54,737,558,762),"Cumulative Recovery 406-R15                         R15-S1 / Physical page 384",9,c=muted)
p=d[0]
p.insert_link({"kind":fitz.LINK_GOTO,"from":R(62,596,550,620),"page":383,"to":fitz.Point(0,0)})
toc=d.get_toc(simple=False)
d.set_toc(toc+[[1,"R15 Ordered Occurrence Recovery",384]])
meta=d.metadata
meta["title"]="Signal Y - Cumulative Recovery 406-R15"
meta["subject"]="R14 retained; CP87 ordered occurrence identity and historical replay"
d.set_metadata(meta)
d.saveIncr()
d.close()
a,b=fitz.open(source),fitz.open(output)
assert len(b)==384 and b.get_toc()[:-1]==a.get_toc()
def links(p):
    return [{k:v for k,v in x.items() if k not in ("xref","id")} for x in p.get_links()]
for i in range(1,len(a)):
    assert a[i].get_pixmap(matrix=fitz.Matrix(.75,.75)).samples==b[i].get_pixmap(matrix=fitz.Matrix(.75,.75)).samples,i+1
    assert links(a[i])==links(b[i]),i+1
assert len(b[0].get_links())==len(a[0].get_links())+1
assert len(b[383].get_links())==3
print("PASS: 382 non-cover pages render-identical at 54 dpi; links and 507 bookmarks retained.")
print("SHA256:",hashlib.sha256(output.read_bytes()).hexdigest())
for i in (0,383):
    b[i].get_pixmap(matrix=fitz.Matrix(1.2,1.2)).save(str(output.parent/f"sy_r15_preview_{i+1}.png"))
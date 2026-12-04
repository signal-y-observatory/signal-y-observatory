#!/usr/bin/env python3
"""Append the checked finite dictionary binding to the exact R12 publication.
Usage: python build_r13.py archived-R12.pdf output-R13.pdf
"""
import hashlib
import sys
from pathlib import Path
import shutil
import fitz

source, output = map(Path, sys.argv[1:])
assert source.resolve() != output.resolve()
assert hashlib.sha256(source.read_bytes()).hexdigest() == "bf1b486f00fff377ea8347b7a9e3775776c37bc848aa2eef3ae9610885835675"
assert not output.exists(), "Refusing to overwrite existing output"
shutil.copyfile(source, output)
doc = fitz.open(output)
assert len(doc) == 382
navy = (.09,.16,.26)
muted = (.25,.31,.39)
gold = (.60,.43,.20)
light = (.94,.96,.98)
R = fitz.Rect
def box(p, rect, text, size=11, bold=False, color=navy):
    remain = p.insert_textbox(R(rect), text, fontsize=size, fontname="hebo" if bold else "helv", color=color, lineheight=1.23)
    assert remain >= 0, (p.number+1, text, remain)
def section(p,y,title,body,height):
    box(p,(54,y,558,y+22),title,13,True)
    box(p,(54,y+24,558,y+24+height),body)
p = doc.new_page(width=612,height=792)
box(p,(54,42,558,64),"SIGNAL Y / 406-R13 VERIFICATION SUPPLEMENT",10,True,gold)
p.draw_line((54,66),(558,66),color=gold,width=.8)
box(p,(54,84,558,130),"Finite dictionary recovery",27,True)
box(p,(54,138,558,177),"CP-SY-AUD-004.85 | Source baseline 4621f3c | Continues R12, p. 382.",11,color=muted)
section(p,187,"Exact carrier and arithmetic hypotheses",
    "Let S be the exact finite originating subset represented by a list xs, with every a in xs below 2^64. Let K(S) be its least separating ternary resolution. The checked machine reference finds K(S) with fuel 41, and the dictionary index recovers each admitted a from a mod 3^K(S).",81)
section(p,301,"Analytical binding",
    "For xs.toFinset = divisors(n), replacing each divisor index in the centered character weight by its dictionary recovery leaves the character unchanged. For xs.toFinset = depths(n+1), the same replacement leaves the ordered analytical master term unchanged.",80)
p.draw_rect(R(54,405,558,465),color=None,fill=light)
box(p,(65,415,547,445),"For every finite truncation N with exact u64 depth carriers:",11,True)
box(p,(65,440,547,462),"Sum of dictionaryTerm(n), n < N = Sum of term(n), n < N.",11)
section(p,485,"Verification receipt",
    "SetspaceResidueDictionaryMaster.lean: five theorems, exit 0, 25.77 s. All five use only standard Lean axioms. CP81-85 contains 59 checked residue theorems; 82 analytical modules are registered. Full analytical rerun is outstanding.",72)
section(p,595,"Scope of the result",
    "The unrestricted natural-number master identity is mathematical, not an unrestricted u64 computation. The analytical weights are noncomputable; the dictionary reference is not a proof of Rust BTreeMap refinement or storage optimality.",74)
box(p,(54,699,558,717),"Source: dictionary master Lean proof and verification ledger",10,True)
p.insert_link({"kind":fitz.LINK_URI,"from":R(54,697,558,718),"uri":"https://github.com/signal-y-observatory/signal-y-observatory/blob/4621f3c64cb8538c50953dda4aa0b65b48986096/verification/mathlib/SetspaceResidueDictionaryMaster.lean"})
p.draw_line((54,726),(558,726),color=gold,width=.7)
box(p,(54,737,558,762),"Cumulative Recovery 406-R13                         R13-S1 / Physical page 383",9,color=muted)
p=doc[0]
p.add_redact_annot(R(60,340,552,418),fill=(1,1,1),cross_out=False)
p.apply_redactions(images=0,graphics=0)
box(p,(62,342,550,385),"Cumulative Recovery 406-R13",23,True)
box(p,(62,386,550,418),"Working draft | 383 physical pages | Finite dictionary supplement",12,color=muted)
p.draw_rect(R(62,730,550,752),color=None,fill=light)
box(p,(69,733,545,751),"Read the finite dictionary recovery supplement (p. 383)",10,True)
p.insert_link({"kind":fitz.LINK_GOTO,"from":R(62,730,550,752),"page":382,"to":fitz.Point(0,0)})
toc=doc.get_toc(simple=False)
doc.set_toc(toc+[[1,"R13 Finite Dictionary Recovery",383]])
meta=doc.metadata
meta["title"]="Signal Y - Cumulative Recovery 406-R13"
meta["subject"]="R12 corrections retained; CP85 finite analytical dictionary recovery"
doc.set_metadata(meta)
doc.saveIncr()
doc.close()
a,b=fitz.open(source),fitz.open(output)
assert len(b)==383
assert b.get_toc()[:-1]==a.get_toc()
for i in range(1,len(a)):
    assert a[i].get_pixmap(matrix=fitz.Matrix(.75,.75)).samples == b[i].get_pixmap(matrix=fitz.Matrix(.75,.75)).samples, i+1
    def links(p):
        return [{k:v for k,v in x.items() if k not in ("xref","id")} for x in p.get_links()]
    assert links(a[i])==links(b[i]), i+1
assert len(b[0].get_links())==len(a[0].get_links())+1
assert len(b[382].get_links())==1
print("PASS: 381 retained non-cover pages render-identical at 54 dpi; non-cover links and 506 bookmarks preserved.")
print("Output SHA256:",hashlib.sha256(output.read_bytes()).hexdigest())
for i in (0,382):
    b[i].get_pixmap(matrix=fitz.Matrix(1.2,1.2)).save(str(output.parent/f"sy_r13_preview_{i+1}.png"))
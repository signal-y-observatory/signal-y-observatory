#!/usr/bin/env python3
"""Refresh the proof status in the exact archived R13 PDF (requires PyMuPDF).

Usage: python build_r14.py archived-R13.pdf output-R14.pdf
The source is publications/SignalY.pdf at 2eb5db0b1cb0265787d0e4d25a058d1d00aa6caf.
"""
import hashlib
from pathlib import Path
import shutil
import sys
import fitz

R13_SHA = "11d86f85e6e95ea7d438f62acb05886f531aed62f1588e069840acbcd5f44345"
PROOF = "e096ca65c73b4651a6e958f9fca16cac2e9c16e7"
URL = "https://github.com/signal-y-observatory/signal-y-observatory/blob/" + PROOF
source, output = map(Path, sys.argv[1:])
assert source.resolve() != output.resolve()
assert hashlib.sha256(source.read_bytes()).hexdigest() == R13_SHA
assert not output.exists(), "Refusing to overwrite existing output"
shutil.copyfile(source, output)
d = fitz.open(output)
assert len(d) == 383
navy, muted, gold = (.09,.16,.26), (.25,.31,.39), (.60,.43,.20)
tint, light = (.96,.94,.89), (.94,.96,.98)
R = fitz.Rect

def box(p, rect, text, pt=11, bold=False, color=navy):
    left = p.insert_textbox(R(rect),text,fontsize=pt,fontname="hebo" if bold else "helv",
                            color=color,lineheight=1.23)
    if left < 0:
        raise ValueError(f"Page {p.number+1} spill: {text[:80]} ({left})")

def redact(p, *rects):
    for r in rects:
        p.add_redact_annot(R(r),fill=(1,1,1),cross_out=False)
    p.apply_redactions(images=0,graphics=0)

def goto(p, r, n):
    p.insert_link({"kind":fitz.LINK_GOTO,"from":R(r),"page":n-1,"to":fitz.Point(0,0)})

def source_link(p, r, f):
    p.insert_link({"kind":fitz.LINK_URI,"from":R(r),"uri":f"{URL}/{f}"})

def sec(p,y,title,text,height):
    box(p,(54,y,558,y+23),title,13,True)
    box(p,(54,y+23,558,y+23+height),text)

p=d[0]
redact(p,(50,337,561,418),(50,433,561,581))
box(p,(62,342,550,382),"Cumulative Recovery 406-R14",23,True)
box(p,(62,386,550,418),"Working draft | 383 physical pages | Center proofs integrated",12,color=muted)
sec(p,436,"What Lean now checks",
    "For every prime, the group and Lie second-center tests coincide on the concrete row-residue carrier. The proof retains both ordered products and checks the two-sided annihilator criterion of §7.333.",66)
sec(p,524,"What remains open",
    "General higher-center reconstruction, formal Lean-Rust refinement, and full manuscript certification remain open. The §3402 correction and finite Setspace supplement remain in force.",55)

for pn, text in (
    (322,"R14: §7.333 checked in Lean on the row-residue carrier. L2 and K2 are distinct definitions. See p. 381."),
    (323,"R14: both directions checked. §7.333.4 starts from L2, then proves L2 = K2. See p. 381."),
    (328,"Historical receipt below. For the integrated §7.333 proof and current scope, see p. 381."),
):
    p=d[pn-1]
    r=(59,40,553,57)
    redact(p,r)
    p.draw_rect(R(r),color=None,fill=tint)
    box(p,(65,42,548,56),text,8.3,True)
    goto(p,r,381)

p=d[323]
r=(58,184,555,242)
redact(p,r)
box(p,(59,187,553,239),
    "Verification boundary (R14). Lean checks both containments of the concrete second-center theorem on the row-residue carrier, including the scalar-plus-annihilator dependency. See p. 381 for the exact scope. Formal Rust implementation equivalence and the general higher-center claims remain separate obligations.",
    10.1)
goto(p,r,381)

p=d[372]
r=(314,286,553,344)
p.draw_rect(R(r),color=None,fill=tint)
box(p,(322,292,548,308),"Before reading the historical extract",9,True)
box(p,(322,308,548,341),"The §3402 arrow on p. 378 requires an off-diagonal test. Read the correction on p. 380.",8.7)
goto(p,r,380)

p=d[380]
redact(p,(50,36,563,709),(50,734,565,766))
box(p,(54,42,558,64),"SIGNAL Y / 406-R14 CENTER PROOF STATUS",10,True,gold)
p.draw_line((54,66),(558,66),color=gold,width=.8)
box(p,(54,84,558,135),"The second-center proof",27,True)
box(p,(54,138,558,180),"Verification update for §7.325 and §7.333 (physical pp. 311 and 322-324). N denotes the invisible ring, G the one-plus group.",11,color=muted)
sec(p,184,"Keep the two definitions separate",
    "Let K = Ann(N), and L1 be the Lie center. Define L2 by testing whether [A,X] lies in L1 for every admitted X. Define K2 by testing whether [A,X] lies in K. Lean proves Z2(G) = I + L2 = I + K2 on the finite row-residue matrix carrier, for every prime including 2.",91)
sec(p,298,"Recover the ordered products",
    "The first-center proof obtains a scalar from a maximal-exponent diagonal coefficient and retains the remaining matrix. This supplies equation (9) from centrality. Diagonal tests isolate reverse coefficients; paired returns then force the scalar to vanish at the required precision. In the converse, the proof cancels the ordered inverse and recovers the group and Lie returns modulo each original row.",99)
sec(p,430,"Verified integration",
    "The integrated source build passed 595 Lean jobs (incremental). The new center-theorem axiom receipts contain only standard axioms, with no admitted proof or native computation dependency. Rust regression passed 164 tests with one previously ignored. Rust tests are executable evidence, not a proof of implementation equivalence.",93)
sec(p,550,"Scope",
    "The checked group laws are the concrete finite matrix laws modulo the row powers. An independent equivalence to an abstract endomorphism-group formalization, higher-center reconstruction, and full manuscript certification are not asserted here.",75)
box(p,(54,656,558,674),"Lean source: group_second_iff_lie_second and both annihilator tests",10,True)
source_link(p,(54,653,558,680),"SignalY/SecondCenterCorrespondence.lean")
box(p,(54,683,558,709),"Source: first-center decomposition and equation (9)",10,True)
source_link(p,(54,680,558,709),"SignalY/SecondCenterDecomposition.lean")
p.draw_line((54,726),(558,726),color=gold,width=.7)
box(p,(54,736,558,765),"Cumulative Recovery 406-R14                                         Proof status / Physical page 381",9,color=muted)

p=d[381]
box(p,(54,609,558,633),"Page 383 continues this manifest with the finite dictionary supplement.",9.8,True)
goto(p,(54,605,558,635),383)
meta=d.metadata
meta["title"]="Signal Y - Cumulative Recovery 406-R14"
meta["subject"]="Integrated first- and second-center proofs for the concrete row-residue carrier"
meta["modDate"]="D:20261204021500Z"
d.set_metadata(meta)
d.save(str(output),incremental=True,encryption=fitz.PDF_ENCRYPT_KEEP,no_new_id=True)
d.close()

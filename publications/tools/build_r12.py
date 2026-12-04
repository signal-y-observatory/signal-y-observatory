#!/usr/bin/env python3
"""Build the R12 publication from the exact archived R11 PDF (requires PyMuPDF).

python3 publications/tools/build_r12.py /path/to/archived-R11.pdf /path/to/SignalY.pdf
The original R11 is publications/SignalY.pdf at commit 36d2c731a6ada4da17ad6948e7a6eee7f85af512.
"""
from pathlib import Path
import hashlib
import shutil
import sys
import fitz

SOURCE_SHA = "41a2b211908f298b180612133e445d54a231f93d13fd266b7638d7b756947f80"
source, output = map(Path, sys.argv[1:])
assert hashlib.sha256(source.read_bytes()).hexdigest() == SOURCE_SHA, "Wrong R11 source PDF"
assert source.resolve() != output.resolve()
shutil.copyfile(source, output)
doc = fitz.open(output)
assert len(doc) == 379
navy = (.09, .16, .26)
muted = (.25, .31, .39)
gold = (.60, .43, .20)
tint = (.96, .94, .89)
light = (.94, .96, .98)
W = 612
Rect = fitz.Rect

def box(p, rect, s, size=11, bold=False, color=navy, align=0):
    spare = p.insert_textbox(Rect(rect), s, fontsize=size, fontname="hebo" if bold else "helv",
                              color=color, align=align, lineheight=1.23)
    if spare < 0:
        raise ValueError(f'Text overflow p. {p.number + 1}: {s[:70]} ({spare})')

def link(p, rect, i):
    p.insert_link(dict(kind=fitz.LINK_GOTO, **{"from": Rect(rect)}, page=i - 1, to=fitz.Point(0, 0)))

def url(p, rect, u):
    p.insert_link(dict(kind=fitz.LINK_URI, **{"from": Rect(rect)}, uri=u))

def bar(pn, y, message, target):
    p = doc[pn-1]
    rect = (59,y,553,y+17)
    p.draw_rect(Rect(rect), color=None, fill=tint)
    box(p, (65,y+2,548,y+16), message, 8.3, True)
    link(p, rect, target)

def title(p, n, name, sub):
    box(p,(54,42,558,64),"SIGNAL Y / 406-R12 ERRATA AND VERIFICATION",10,True,gold)
    p.draw_line(fitz.Point(54,66),fitz.Point(558,66),color=gold,width=.8)
    box(p,(54,84,558,135),name,27,True)
    box(p,(54,138,558,178),sub,11,color=muted)
    p.draw_line(fitz.Point(54,726),fitz.Point(558,726),color=gold,width=.7)
    box(p,(54,736,558,765),f"Cumulative Recovery 406-R12                                         R12-S{n}  /  Physical page {379+n}",9,color=muted)

def section(p,y,heading,body,n=76):
    box(p,(54,y,558,y+24),heading,13,True)
    box(p,(54,y+23,558,y+23+n),body,11)

for _ in range(3): doc.new_page(width=612,height=792)

p=doc[0]
for r in [(0,335,612,792),(230,241,382,264)]:
    p.add_redact_annot(Rect(r),fill=(1,1,1),cross_out=False)
p.apply_redactions(images=0,graphics=0)
box(p,(62,242,550,264),"4 December 2026",11,color=muted,align=1)
box(p,(62,342,550,385),"Cumulative Recovery 406-R12",23,True)
box(p,(62,386,550,420),"Working draft  |  382 physical pages  |  Corrected publication",12,color=muted)
p.draw_line(fitz.Point(62,419),fitz.Point(550,419),color=gold,width=.8)
section(p,437,"What changed","The §3402 diagram applies only to an elementary off-diagonal direction. The second-center statement now separates the Lie central series from the annihilator test. Setspace status includes the current residue decoder and machine arithmetic results.",66)
section(p,524,"What remains open","The complete all-primes second-center statement, the general higher-center reconstruction, and formal Lean-Rust implementation equivalence are not yet certified.",55)
box(p,(62,595,550,628),"Archival highlights: Chapter 7 continuation pp. 300-329; original Draft 406 extract pp. 374-379 (unchanged); R12 supplement pp. 380-382.",10,color=muted)
for y,t,i in [(650,"Read the §3402 correction and counterexample",380),(676,"Read the formal status of §7.333",381),(702,"Read the Setspace update and page manifest",382)]:
    rect=(62,y,550,y+22)
    p.draw_rect(Rect(rect),color=None,fill=light)
    box(p,(69,y+3,545,y+21),t,10,True)
    link(p,rect,i)

bar(322,40,"R12 notation: L2 is the Lie series term; K2 is the annihilator test. See p. 381.",381)
bar(323,40,"R12 clarification: §7.333.4 starts from L2, then proves L2 = K2. See p. 381.",381)
bar(325,40,"R12 erratum: the off-diagonal hypothesis here is mandatory for §3402. See p. 380.",380)
bar(328,40,"Historical receipt below. For the current partial Lean and Rust status, see p. 381.",381)
p=doc[337]
rect=(54,492,558,582)
p.draw_rect(Rect(rect),color=None,fill=light)
box(p,(65,503,547,526),"R12 update: checked residue decoding and arithmetic",12,True)
box(p,(65,529,547,574),"Current Lean results add minimum separating ternary resolution, exact admissible decoding, and the decoded master identity in the same convergence domain. The computable reference and u64/u128 bounds are checked; Rust implementation refinement remains open. See p. 382.",9.9)
link(p,rect,382)

p=doc[379]
title(p,1,"The §3402 correction","Applies to the diagram on physical p. 378. The six-page historical extract is preserved as evidence; this notice supersedes that arrow.")
section(p,188,"Corrected scope","Let N be the invisible endomorphism ring and J_k its ascending two-sided annihilator ideals. For a single elementary off-diagonal endomorphism X = x E_ij with i not equal to j, under the coefficientwise separation used in §7.334.4, the following are equivalent:",84)
rect=(54,281,558,328);p.draw_rect(Rect(rect),color=None,fill=tint)
box(p,(64,291,548,322),"[X,N] is contained in J_k    iff    X is in J_(k+1).",14,True,align=1)
section(p,349,"Why the restriction matters","For an arbitrary X, annihilator membership implies commutation modulo J_k, but commutation need not imply annihilator membership. In Z/8, multiplication by 2 kills the 2-torsion and is central. Its square is multiplication by 4, so it does not belong to J_1 when J_0 = 0. A standalone Lean check verifies this finite counterexample.",95)
section(p,475,"Keep the two routes separate","For an off-diagonal elementary test, the surviving ordered products can be recovered separately from their coefficient positions. Diagonal contributions instead impose residue congruences. Reconstructing a common scalar at all higher stages requires a separate proof.",83)
section(p,593,"The correction is not a refutation of §7.333","The counterexample refutes the unrestricted diagram. It does not refute the second-center equality, which concerns whether all commutators of a candidate lie in the annihilator.",64)

p=doc[380]
title(p,2,"The second-center statement","Corrected notation and verification status for §7.333 (physical pp. 322-324), with N the invisible endomorphism ring and G = I + N.")
section(p,190,"Distinguish the two definitions","Let K = Ann(N), and L1 be the Lie center of N. Define L2 by the condition [A,X] is in L1 for every X in N. Define K2 by the stronger-looking condition [A,X] is in K for every X in N. Both are subsets of N. The manuscript's result is Z2(G) = I + L2 = I + K2.",84)
section(p,302,"Read §7.333.4 with the Lie-series premise","Starting with A in L2 gives [A,X] in L1 by definition, not in K. The diagonal and paired-return argument is what yields [A,X] in K. The converse uses K contained in L1. This distinction avoids taking the annihilator test as a premise for its own proof.",81)
section(p,413,"What Lean checks now","The proof checkpoint checks invisibility thresholds, the elementary annihilator test, paired returns, the finite inverse and the ordered group discrepancy modulo the destination rows. The equation (9) lemma assumes the central discrepancy is congruent to a scalar plus an annihilator term. Deriving that premise on this carrier and assembling both containments remain open in Lean.",94)
section(p,542,"Executable checks are separate evidence","On the pinned proof branch, the incremental Lean build completed 591 jobs. A separate combined Rust run on the audited library and checkpoint tests passed 162 tests, with one previously ignored. These are distinct receipts, not an all-primes proof, a fresh Mathlib rerun, or a Lean-Rust refinement theorem.",83)
box(p,(54,658,558,686),"Source: Lean and Rust checkpoint b3fc63d (separate branch)",10,True)
url(p,(54,657,550,683),"https://github.com/signal-y-observatory/signal-y-observatory/commit/b3fc63d0ce9291fd88b945f9cfd1377dade59370")

p=doc[381]
title(p,3,"Setspace and page manifest","Current source baseline 92d3353. This supplement updates the status of physical p. 338 without changing the analytical convergence domain.")
section(p,184,"Minimum separating resolution and decoding","On 0 through n, reduction modulo 3^k is injective exactly when n < 3^k. A fixed finite subset has its own minimum separating width. The retained residue-to-origin dictionary recovers admitted indices and rejects absent residues. Lean proves the decoded master identity for -1 <= u <= 1 and Re(w) > 1 + |Re(z)|.",98)
section(p,300,"Computable reference and machine bounds","Lean checks the reference decoder against the specification, bounded ascending search with enough fuel, and fuel 41 for u64 carriers. It bounds modulus and residue widths. A checked association-list model preserves lookup and rejects nonmembers even on residue collision. Rust BTreeMap refinement and a full 81-module rerun remain open.",99)
section(p,423,"Scope","These results establish compatibility with nested ternary residue representation, not that residue arithmetic is indispensable, storage minimality, analytic continuation, zero locations, or formal Rust equivalence.",66)
section(p,514,"Page manifest (physical pages)","1-2: R12 cover and retained blank. 3-299: retained front matter and pre-continuation manuscript, including R11 additions at pp. 64-65 and 223. 300-329: Chapter 7 continuation. 330-338: R11 Setspace leaves. 339-373: retained body and back matter. 374-379: original Draft 406 extract. 380-382: R12 correction and verification supplement.",110)
box(p,(54,652,558,680),"Source: verification ledger (CP-SY-AUD-004.80 to .84)",10,True)
url(p,(54,651,550,677),"https://github.com/signal-y-observatory/signal-y-observatory/blob/92d3353d9788083a462048822e9faa722386d129/VERIFICATION.md")

toc = doc.get_toc(simple=False)
doc.set_toc(toc+[[1,"R12 Errata and Verification",380],[2,"§3402: Off-diagonal scope",380],
                 [2,"§7.333: Second-center definitions and status",381],[2,"Setspace update and page manifest",382]])
meta=doc.metadata
meta["title"]="Signal Y - Cumulative Recovery 406-R12"
meta["subject"]="Corrected working draft: §3402 erratum, second-center proof status, and Setspace residue verification"
meta["modDate"]="D:20261204010000Z"
doc.set_metadata(meta)
doc.saveIncr()
doc.close()

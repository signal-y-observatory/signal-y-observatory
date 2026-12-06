#!/usr/bin/env python3
"""Render and verify the Signal Y proof progress card using only Python and Git."""
import argparse
import base64
import hashlib
import json
import re
import subprocess
import sys
from pathlib import Path
from xml.sax.saxutils import escape

ROOT = Path(__file__).resolve().parents[2]
MANIFEST = "publications/proof-progress.json"
CARD = "publications/proof-progress.svg"
SCOPE = {"lean-toolchain", "lakefile.toml", "lake-manifest.json",
         "publications/SignalY.pdf"}

def git(*args):
    return subprocess.run(["git", "-C", str(ROOT), *args], capture_output=True,
                          check=True).stdout

def commit(ref):
    return git("rev-parse", "--verify", "--end-of-options", ref+"^{commit}").decode().strip()

def fingerprint(tree):
    # Hash tracked Git tree entries (path, mode, blob ID), not platform-specific
    # working-tree bytes. No regenerated caches or unrelated PDFs enter the lock.
    records = []
    for record in git("ls-tree", "-rz", tree).split(b"\0"):
        if not record:
            continue
        head, name = record.split(b"\t", 1)
        path = name.decode("utf-8", errors="surrogateescape")
        if (path in SCOPE or path.endswith(".lean") or
            (path.startswith("rust/") and
             (path.endswith(".rs") or path.endswith(("/Cargo.toml", "/Cargo.lock"))))):
            records.append(record)
    return hashlib.sha256(b"\0".join(records)).hexdigest()

def read_at(ref, path, optional=False):
    if optional and not git("ls-tree", ref, "--", path):
        return None
    return git("show", f"{ref}:{path}")

def validated(x):
    if not isinstance(x, dict) or set(x) != {
        "checkpoint", "revision", "state", "title", "checked", "receipt", "next", "proof_tree_sha256"
    }:
        raise ValueError("Progress manifest fields are missing or unknown")
    for key, cap in {"checkpoint":45, "revision":18, "title":53, "receipt":65, "next":73}.items():
        a = x[key]
        if not isinstance(a,str) or not 1 <= len(a) <= cap or a != a.strip() or not a.isprintable():
            raise ValueError(f"Invalid or overlong {key}")
    if not re.fullmatch(r"[A-Za-z0-9][A-Za-z0-9._-]*",x["checkpoint"]):
        raise ValueError("Checkpoint must be a unique short identifier")
    if x["state"] not in ("WORKING DRAFT","WORKING CANDIDATE"):
        raise ValueError("Invalid publication state")
    if not re.fullmatch(r"[0-9a-f]{64}",str(x["proof_tree_sha256"])):
        raise ValueError("Invalid proof tree fingerprint")
    if not isinstance(x["checked"],list) or len(x["checked"]) != 2:
        raise ValueError("Card requires exactly two lines describing what was checked")
    for s in x["checked"]:
        if not isinstance(s,str) or not 1 <= len(s) <= 73 or s != s.strip() or not s.isprintable():
            raise ValueError("Checked lines must be printable and fit the card")
    return x

DASHBOARD_SHA256 = "e6a053c3b2c41fa52f508180da6fd3fa1a995ddefbe317d77a65d7124d24c23f"
PNG_URI = b'data:image/png;base64,'
MAX_DASHBOARD_BYTES = 3_000_000

def checked_art(data):
    if (len(data) > MAX_DASHBOARD_BYTES or
        hashlib.sha256(data).hexdigest() != DASHBOARD_SHA256 or
        not data.startswith(b"\x89PNG\r\n\x1a\n") or
        data[16:24] != (1500).to_bytes(4,"big")+(500).to_bytes(4,"big")):
        raise ValueError("Use the approved original 1500 x 500 system overview PNG.")
    return data

def embedded_art(svg):
    marker = svg.find(PNG_URI)
    if marker < 0:
        raise ValueError("Dashboard art missing; pass the original PNG with --template.")
    rest = svg[marker+len(PNG_URI):]
    end = rest.find(b'"')
    if not 0 < end < MAX_DASHBOARD_BYTES*2:
        raise ValueError("Invalid embedded dashboard artwork.")
    return checked_art(base64.b64decode(rest[:end],validate=True))

def load_art(path, svg_path):
    return checked_art(path.read_bytes()) if path else embedded_art(svg_path.read_bytes())

def render(x, original):
    validated(x)
    art = base64.b64encode(checked_art(original)).decode("ascii")
    gold = "#ffe05e"
    ivory = "#fff7df"
    pale = "#d7e0e4"
    green = "#9bea92"
    def text(s, xx, yy, size, color, limit, bold=False, anchor="start"):
        # Conservatively bound the line to its original panel width.
        size = min(size, int(limit/max(1,0.65*len(s))))
        return (f'<text x="{xx}" y="{yy}" fill="{color}" font-family="Georgia,DejaVu Serif,serif" '
                f'font-size="{size}" font-weight="{700 if bold else 400}" '
                f'text-anchor="{anchor}">{escape(s)}</text>')
    parts=[
        '<svg xmlns="http://www.w3.org/2000/svg" xmlns:xlink="http://www.w3.org/1999/xlink" width="1500" height="500" viewBox="0 0 1500 500" role="img" aria-labelledby="title desc">',
        '<title id="title">Signal Y system overview | '+escape(x["revision"])+'</title>',
        '<desc id="desc">'+escape(x["title"]+". "+" ".join(x["checked"])+" "+x["receipt"]+". Next: "+x["next"])+'</desc>',
        '<metadata>Signal Y proof tree SHA-256: '+x["proof_tree_sha256"]+'; original artwork SHA-256: '+DASHBOARD_SHA256+'</metadata>',
        '<image id="original-system-overview" x="0" y="0" width="1500" height="500" xlink:href="data:image/png;base64,'+art+'"/>',
        '<g id="revision-label">',
        '<rect x="1198" y="45" width="242" height="21" fill="#080602" rx="2"/>',
        text(x["revision"]+" · "+x["state"],1319,61,17,gold,229,False,"middle"),
        '</g>',
        '<g id="verified-research-status">',
        '<rect x="449" y="335" width="343" height="68" rx="2" fill="#080807"/>',
        '<path d="M462 345 l3 3 l5 -6 M462 360 l3 3 l5 -6" fill="none" stroke="#9bea92" stroke-width="1.5"/>',
        text(x["checked"][0],480,350,14,ivory,302),
        text(x["checked"][1],480,365,14,ivory,302),
        text(x["receipt"],480,380,13,pale,302),
        '<rect id="next-unchecked" x="462" y="387" width="11" height="11" fill="none" stroke="#ffe05e" stroke-width="1.2"/>',
        text("Next: "+x["next"],480,397,14,ivory,302),
        '</g>',
        '</svg>'
    ]
    return ("\n".join(parts)+"\n").encode("utf-8")

def load(path):
    return json.loads(path.read_text(encoding="utf-8"))

def stamp(args):
    src=ROOT/MANIFEST
    card=ROOT/CARD
    d=load(src)
    d["proof_tree_sha256"]=fingerprint(git("write-tree").decode().strip())
    rendered=render(d,load_art(args.template,card))
    src.write_bytes((json.dumps(d,indent=2,ensure_ascii=False)+"\n").encode())
    card.write_bytes(rendered)
    print("Stamped the staged proof tree. Stage the dashboard and its manifest before committing.")

def preview(args):
    d=load(args.manifest)
    args.output.write_bytes(render(d,load_art(args.template,ROOT/CARD)))
    print(args.output)


def check(args):
    head=commit(args.after)
    before=(commit(args.before) if args.before and
            args.before != "0"*40 else None)
    f=fingerprint(head)
    proof_changed=(before is None or fingerprint(before)!=f)
    old_raw=read_at(before,MANIFEST,True) if before else None
    new_raw=read_at(head,MANIFEST,True)
    old_svg=read_at(before,CARD,True) if before else None
    new_svg=read_at(head,CARD,True)
    if not proof_changed and old_raw==new_raw and old_svg==new_svg:
        print("No proof or checkpoint change; checking the existing dashboard.")
    if new_raw is None or new_svg is None:
        raise ValueError("Proof changes need both proof-progress.json and proof-progress.svg.")
    d=validated(json.loads(new_raw))
    if d["proof_tree_sha256"]!=f:
        raise ValueError("Stale proof fingerprint. Stage the proofs, then run stamp again.")
    if proof_changed and old_raw and d["checkpoint"]==validated(json.loads(old_raw))["checkpoint"]:
        raise ValueError("Set a new checkpoint and describe the new proof pass.")
    if new_svg!=render(d,embedded_art(new_svg)):
        raise ValueError("Stale or altered progress image. Regenerate and stage the SVG.")
    print(f"Verified progress image for {d['checkpoint']} ({d['revision']}).")

def main():
    p=argparse.ArgumentParser(description=__doc__)
    subs=p.add_subparsers(required=True)
    q=subs.add_parser("stamp",help="Bind the manifest and dashboard to the staged proof tree")
    q.add_argument("--template",type=Path,help="The approved original PNG, when bootstrapping")
    q.set_defaults(run=stamp)
    q=subs.add_parser("check", help="Check a committed proof update before pushing or in CI")
    q.add_argument("--before",default="origin/main")
    q.add_argument("--after",default="HEAD")
    q.set_defaults(run=check)
    q=subs.add_parser("preview",help="Render an unpublished candidate card from its own manifest")
    q.add_argument("manifest",type=Path)
    q.add_argument("output",type=Path)
    q.add_argument("--template",type=Path)
    q.set_defaults(run=preview)
    args=p.parse_args()
    try:
        args.run(args)
    except (ValueError,OSError,subprocess.CalledProcessError) as e:
        sys.exit(f"Proof progress: {e}")

if __name__=="__main__":
    main()

#!/usr/bin/env python3
"""Render and verify the Signal Y proof progress card using only Python and Git."""
import argparse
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

def render(x):
    validated(x)
    def text(s,xx,y,size,color="#F6F2E8",w=400,serif=False):
        font="Georgia,DejaVu Serif,serif" if serif else "DejaVu Sans,Arial,sans-serif"
        # Bound longest permissible content to the space reserved for the label.
        width=890 if xx <= 55 else 846
        size=min(size,int(width/max(1,0.83*len(s))))
        return (f'<text x="{xx}" y="{y}" fill="{color}" font-family="{font}" '
                f'font-size="{size}" font-weight="{w}">{escape(s)}</text>')
    gold="#E3BA75"
    parts=[
        '<svg xmlns="http://www.w3.org/2000/svg" width="1500" height="500" viewBox="0 0 1500 500" role="img" aria-labelledby="title desc">',
        '<title id="title">'+escape(x["title"])+'</title>',
        '<desc id="desc">'+escape("Signal Y "+x["revision"]+". "+" ".join(x["checked"])+" Next: "+x["next"])+'</desc>',
        '<metadata>Signal Y proof tree SHA-256: '+x["proof_tree_sha256"]+'</metadata>',
        '<rect width="1500" height="500" fill="#0C1425"/>',
        '<path d="M55 76 H930 M55 430 H1445" stroke="#B98E4E" stroke-width="1"/>',
        '<g fill="none" transform="translate(1190 247)">',
        '<circle r="172" stroke="#4A3A31"/><circle r="140" stroke="#735636"/>',
        '<circle r="109" stroke="#443829" stroke-dasharray="2 7"/>',
        '<path d="M-130 -74 L130 -74 L0 152 Z" stroke="#D6A64E" stroke-width="2"/>',
        '<path d="M-130 -74 L0 0 L130 -74 M0 0 V152" stroke="#F2C46D" stroke-width="4"/>',
        '<circle r="20" stroke="#F3CA77" stroke-width="2"/><circle r="6" fill="#F3CA77"/>',
        '<circle cx="-130" cy="-74" r="4" fill="#F3CA77"/><circle cx="130" cy="-74" r="4" fill="#F3CA77"/>',
        '<circle cy="152" r="4" fill="#F3CA77"/></g>',
        text("SIGNAL Y  /  "+x["revision"]+"  /  "+x["state"],55,55,18,gold,700),
        text(x["title"],55,152,51,w=700,serif=True),
        text("B − A = r",55,202,28,gold,400,True),
        text("CHECKED IN LEAN",55,260,17,gold,700),
        text(x["checked"][0],55,295,24),
        text(x["checked"][1],55,329,24),
        '<rect x="56" y="374" width="21" height="21" fill="none" stroke="#E3BA75" stroke-width="2"/>',
        text("Next: "+x["next"],94,392,22),
        text(x["receipt"],55,463,17,gold,700),
        '</svg>'
    ]
    return ("\n".join(parts)+"\n").encode("utf-8")

def load(path):
    return json.loads(path.read_text(encoding="utf-8"))

def generate_data(data, output):
    output.write_bytes(render(data))

def stamp(args):
    src=ROOT/MANIFEST
    d=load(src)
    d["proof_tree_sha256"]=fingerprint(git("write-tree").decode().strip())
    rendered=render(d)
    src.write_bytes((json.dumps(d,indent=2,ensure_ascii=False)+"\n").encode())
    (ROOT/CARD).write_bytes(rendered)
    print("Stamped the staged proof tree. Stage both progress files before committing.")

def preview(args):
    d=load(args.manifest)
    generate_data(d,args.output)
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
        print("No proof or progress change.")
        return
    if new_raw is None or new_svg is None:
        raise ValueError("Proof changes need both proof-progress.json and proof-progress.svg.")
    d=validated(json.loads(new_raw))
    if d["proof_tree_sha256"]!=f:
        raise ValueError("Stale proof fingerprint. Stage the proofs, then run stamp again.")
    if proof_changed and old_raw and d["checkpoint"]==validated(json.loads(old_raw))["checkpoint"]:
        raise ValueError("Set a new checkpoint and describe the new proof pass.")
    if new_svg!=render(d):
        raise ValueError("Stale or altered progress image. Regenerate and stage the SVG.")
    print(f"Verified progress image for {d['checkpoint']} ({d['revision']}).")

def main():
    p=argparse.ArgumentParser(description=__doc__)
    subs=p.add_subparsers(required=True)
    q=subs.add_parser("stamp",help="Bind the manifest and SVG to the staged proof tree")
    q.set_defaults(run=stamp)
    q=subs.add_parser("check", help="Check a committed proof update before pushing or in CI")
    q.add_argument("--before",default="origin/main")
    q.add_argument("--after",default="HEAD")
    q.set_defaults(run=check)
    q=subs.add_parser("preview",help="Render an unpublished candidate card from its own manifest")
    q.add_argument("manifest",type=Path)
    q.add_argument("output",type=Path)
    q.set_defaults(run=preview)
    args=p.parse_args()
    try:
        args.run(args)
    except (ValueError,OSError,subprocess.CalledProcessError) as e:
        sys.exit(f"Proof progress: {e}")

if __name__=="__main__":
    main()

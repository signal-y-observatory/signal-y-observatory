"""Audit the 406-R130 proof-link PDF against its index and pinned Lean sources."""
import argparse
import hashlib
import re
import subprocess
from pathlib import Path

import pymupdf

ROOT = Path(__file__).resolve().parents[2]
PUB = ROOT / "publications"
PDF = PUB / "SignalY.pdf"
INDEX = PUB / "READING-EDITION-EVIDENCE.md"
README = PUB / "README.md"
BASE = "6e8a97c493778cee6757c35e710ab6726f62f858"
BASE_SHA = "a7424b1875c9a87aa724efe4d491e8dd1a4f46712d6cc7a1a49326eab6140b6b"
READING_SHA = "2c406cc4936bdd5b595d7d5abd06e50479c57afd9724645dd534785a46650e53"
PIN = "2adb1081dd8caa84802fc35c2f1c1cc8473a8f1b"
LINK = re.compile(r"https://github\.com/signal-y-observatory/signal-y-observatory/blob/([0-9a-f]{40})/([^#]+)#L(\d+)(?:-L(\d+))?")
FIXES = {
    (510, "AuditBoundedTreeWitness.lean", 20, 86): 83,
    (512, "AuditOccurrenceCardinality.lean", 55, 90): 80,
}

def need(condition, detail):
    if not condition:
        raise SystemExit(f"FAIL: {detail}")

def digest(data):
    return hashlib.sha256(data).hexdigest()

def git_blob(spec):
    p = subprocess.run(["git", "show", spec], cwd=ROOT, capture_output=True)
    need(p.returncode == 0, f"missing pinned file {spec}; fetch the source revision before auditing")
    return p.stdout

def link_key(link):
    return (
        int(link["kind"]), tuple(link["from"]), link.get("page"),
        tuple(link["to"]) if isinstance(link.get("to"), pymupdf.Point) else link.get("to"),
        link.get("uri"), link.get("zoom"),
    )

def verify_pdf(doc):
    need(len(doc) == 519, "unexpected page count")
    names = {p.name for p in (PUB / "r130-lean").glob("ManuscriptR130*.lean")}
    need(len(names) == 10, "unexpected proof-source inventory")
    for name in names:
        need(name in doc.embfile_names(), f"missing attachment: {name}")
        need(doc.embfile_get(name) == git_blob(f"{BASE}:publications/r130-lean/{name}"),
             f"embedded copy differs from pinned source: {name}")

    external = set()
    incoming = set()
    for page in doc:
        for info in page.get_links():
            if info["kind"] == pymupdf.LINK_GOTO:
                target = info.get("page", -1)
                need(0 <= target < len(doc), f"out-of-bounds local link on {page.number + 1}")
                if page.number < 509 <= target:
                    incoming.add(target)
            uri = info.get("uri", "")
            if page.number >= 509 and uri:
                m = LINK.fullmatch(uri)
                need(m is not None, f"unexpected source link on {page.number + 1}: {uri}")
                external.add(m.groups())
    # Page 513 reaches page 514; the original body also links directly to 514.
    need(incoming == set(range(509,519)), f"missing incoming proof links: {incoming}")
    need(len(external) == 26, "unexpected distinct source-link count")
    cache = {}
    for rev, name, lo, hi in external:
        need(rev == PIN, f"unexpected source pin for {name}")
        if name not in cache:
            cache[name] = len(git_blob(f"{rev}:{name}").splitlines())
        need(1 <= int(lo) <= int(hi or lo) <= cache[name], f"invalid range for {name}: {lo}-{hi}")
    return len(names), len(external)

def repair_links():
    original = git_blob(f"{BASE}:publications/SignalY.pdf")
    need(digest(original) == BASE_SHA, "original PDF identity differs")
    need(PDF.read_bytes() == original, "repair only runs on the unmodified 519-page base")
    temp = PDF.with_suffix(".link-repair.pdf")
    need(not temp.exists(), "temporary repair file already exists")
    temp.write_bytes(original)
    try:
        found = set()
        with pymupdf.open(temp) as pdf:
            for number in sorted({key[0] for key in FIXES}):
                for item in pdf[number-1].get_links():
                    m = LINK.fullmatch(item.get("uri",""))
                    if not m:
                        continue
                    rev, name, lo, hi = m.groups()
                    if hi is None:
                        continue
                    key = number, name, int(lo), int(hi)
                    if key in FIXES:
                        need(rev == PIN and key not in found, "repair encountered wrong source or duplicate")
                        corrected = item["uri"].rsplit("-L",1)[0] + f"-L{FIXES[key]}"
                        pdf.xref_set_key(item["xref"], "A/URI", pymupdf.get_pdf_str(corrected))
                        found.add(key)
            need(found == set(FIXES), f"did not find exactly the two known anchors: {found}")
            pdf.saveIncr()
        need(temp.read_bytes().startswith(original), "repair rewrote original PDF bytes")
        with pymupdf.open(stream=original, filetype="pdf") as before, pymupdf.open(temp) as after:
            verify_pdf(after)
            need(before.get_toc() == after.get_toc(), "outline changed")
            need(before.embfile_names() == after.embfile_names(), "attachment inventory changed")
            for name in before.embfile_names():
                need(before.embfile_get(name) == after.embfile_get(name), f"attachment changed: {name}")
            changes = []
            for i in range(len(before)):
                x,y = before[i],after[i]
                need(x.get_contents() == y.get_contents(), f"page contents changed: {i+1}")
                lx,ly = x.get_links(),y.get_links()
                need(len(lx) == len(ly), f"link count changed: {i+1}")
                for a,b in zip(lx,ly):
                    if link_key(a) == link_key(b):
                        continue
                    need(link_key(a)[:-2] == link_key(b)[:-2] and a.get("zoom") == b.get("zoom"), f"link geometry changed: {i+1}")
                    m = LINK.fullmatch(a.get("uri",""))
                    need(m is not None, f"unexpected link changed: {i+1}")
                    _, name, lo, hi = m.groups()
                    key = i+1,name,int(lo),int(hi)
                    need(key in FIXES and b["uri"] == a["uri"].rsplit("-L",1)[0]+f"-L{FIXES[key]}", f"unexpected URI change: {key}")
                    changes.append(key)
            need(len(changes) == len(FIXES) and set(changes) == set(FIXES), "unexpected change count")
        temp.replace(PDF)
        print(f"Repaired exactly {len(found)} source anchors; SHA-256 {digest(PDF.read_bytes())}")
    finally:
        if temp.exists():
            temp.unlink()

def main():
    args = argparse.ArgumentParser()
    args.add_argument("--repair-known-anchors", action="store_true")
    ns = args.parse_args()
    need(digest((PUB / "SignalY-Reading-Edition.pdf").read_bytes()) == READING_SHA,
         "stable reading edition changed")
    if ns.repair_known_anchors:
        repair_links()
        return
    with pymupdf.open(PDF) as pdf:
        count, links = verify_pdf(pdf)
        sha = digest(PDF.read_bytes())
        need(f"{len(pdf)} physical pages" in README.read_text(encoding="utf-8"), "publication README page count is stale")
        index = INDEX.read_text(encoding="utf-8")
        need(f"{len(pdf)} physical pages" in index and sha in index, f"index identity is stale; actual hash is {sha}")
        source_index = (PUB / "r130-lean/README.md").read_text(encoding="utf-8")
        need(f"{len(pdf)} physical pages" in source_index and sha in source_index,
             "standalone proof-source index identity is stale")
        for path in (PUB / "r130-lean").glob("ManuscriptR130*.lean"):
            need(digest(git_blob(f"{BASE}:publications/r130-lean/{path.name}")) in source_index,
                 f"standalone source hash not recorded: {path.name}")
        print(f"Verified {len(pdf)} physical pages, {count} exact Lean attachments, {links} pinned source ranges, stable reading PDF.")

if __name__ == "__main__":
    main()

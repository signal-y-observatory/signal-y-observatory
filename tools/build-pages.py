from pathlib import Path
import argparse, hashlib, html, re, shutil, subprocess, sys
from urllib.parse import quote, urlsplit
import markdown

TITLE = "Proof-first architecture for recoverable observation"
REPO = "https://github.com/signal-y-observatory/signal-y-observatory"
AUDIO = "assets/How_Lean_4_Stops_AI_Hallucinations_compressed.mp3"
parser=argparse.ArgumentParser()
parser.add_argument("--audio", type=Path)
parser.add_argument("--preview", type=Path)
args=parser.parse_args()
root=Path(__file__).resolve().parents[1] if Path(__file__).resolve().parent.name=="tools" else Path.cwd()
source=root/"README.md"
readme=source.read_text(encoding="utf-8")
assert readme.startswith("# "+TITLE+"\n"), "Review changed opening before generating"
head=subprocess.check_output(["git","rev-parse","HEAD"],cwd=root,text=True).strip()
paths=set(subprocess.check_output(["git","ls-tree","-r","--name-only","HEAD"],cwd=root,text=True,encoding="utf-8").splitlines())
# Repo-local documentation remains hosted by GitHub. Preserve any fragment.
def rewrite_link(m):
    label,target=m.group(1),m.group(2)
    parts=urlsplit(target)
    if parts.scheme or target.startswith("#"): return m.group(0)
    path=parts.path
    assert path in paths or any(p.startswith(path.rstrip("/")+"/") for p in paths), "Missing repository link: "+path
    dest=REPO+"/blob/main/"+quote(path,safe="/")
    if parts.fragment: dest+="#"+parts.fragment
    return "["+label+"]("+dest+")"
body=re.sub(r"\[([^\]\n]+)\]\(([^)\s]+)\)",rewrite_link,readme)
body=body.replace("<details>","<details markdown=\"1\">")
def math(m):
    raw=m.group(1).replace("\\to","→").replace("-","−")
    return '<span class="math">'+html.escape(raw)+'</span>'
body=re.sub(r"\$([^$\n]+)\$",math,body)
player = """
<section class="listening" aria-labelledby="listen-heading">
 <div class="listen-intro"><span class="eyebrow">Audio discussion · 43 min</span>
 <h2 id="listen-heading">How Lean 4 Stops AI Hallucinations</h2>
 <p>Listen to the discussion alongside the architecture below.</p></div>
 <audio controls preload="metadata" id="discussion" aria-label="How Lean 4 Stops AI Hallucinations">
  <source src="assets/How_Lean_4_Stops_AI_Hallucinations_compressed.mp3" type="audio/mpeg">
  Your browser does not support audio playback.
 </audio>
 <div class="listen-tools"><label for="speed">Playback speed</label>
 <select id="speed" aria-label="Playback speed"><option value="0.75">0.75×</option><option value="1" selected>1×</option><option value="1.25">1.25×</option><option value="1.5">1.5×</option><option value="2">2×</option></select>
 <a href="assets/How_Lean_4_Stops_AI_Hallucinations_compressed.mp3" download>Download MP3</a></div>
</section>
"""
assert body.count("\n## Example\n")==1
body=body.replace("\n## Example\n","\n"+player+"\n## Example\n")
rendered=markdown.markdown(body, extensions=["tables","fenced_code","toc","md_in_html"], output_format="html5")
assert "<audio controls" in rendered and "Controlling an AI conversation through language" in rendered
assert "http" in rendered
style="""
:root{color-scheme:light dark;--bg:#faf9f5;--paper:#fff;--ink:#1c2832;--muted:#51626e;--line:#d9ddd9;--accent:#155e59;--soft:#eaf5f2;--code:#f1f3f1}
@media(prefers-color-scheme:dark){:root{--bg:#11191e;--paper:#182229;--ink:#e7ecec;--muted:#afbec4;--line:#34444b;--accent:#87ded0;--soft:#1d3638;--code:#1c2b31}}
*{box-sizing:border-box}html{scroll-behavior:smooth}body{margin:0;background:var(--bg);color:var(--ink);font:17px/1.7 system-ui,-apple-system,BlinkMacSystemFont,"Segoe UI",sans-serif}
a{color:var(--accent);text-underline-offset:.19em;text-decoration-thickness:1px}a:hover{text-decoration-thickness:2px}
header{border-bottom:1px solid var(--line);background:var(--paper)}.nav{max-width:1060px;margin:auto;padding:16px 24px;display:flex;align-items:center;gap:18px;flex-wrap:wrap}.brand{font-size:.94rem;font-weight:700;letter-spacing:.045em;color:var(--ink);text-decoration:none}.navlinks{display:flex;gap:16px;flex-wrap:wrap;margin-left:auto;font-size:.85rem}
main{width:min(100% - 40px,900px);margin:0 auto;padding:45px 0 32px}h1,h2,h3{line-height:1.2;scroll-margin-top:18px}h1{font-size:clamp(2.1rem,5vw,3.4rem);font-weight:680;letter-spacing:-.04em;max-width:850px;margin:0 0 25px}h2{font-size:1.6rem;letter-spacing:-.025em;margin:45px 0 15px}h3{font-size:1.2rem}p{margin:0 0 16px}strong{font-weight:650}ul{padding-left:1.4em}li{margin:.45em 0}
.math{font-family:Georgia,"Times New Roman",serif;font-size:1.07em;white-space:nowrap}.listening{margin:30px 0 35px;padding:22px 24px;background:var(--soft);border:1px solid var(--line);border-radius:14px}
.eyebrow{display:block;font-size:.75rem;letter-spacing:.08em;text-transform:uppercase;font-weight:650;color:var(--muted)}.listening h2{margin:8px 0 9px;font-size:1.48rem}.listening p{font-size:.95rem}.listening audio{display:block;width:100%;margin:16px 0 8px}.listen-tools{display:flex;align-items:center;gap:10px;flex-wrap:wrap;font-size:.84rem}.listen-tools a{margin-left:auto}.listen-tools select{font:inherit;padding:4px 7px;border:1px solid var(--line);border-radius:6px;background:var(--paper);color:var(--ink)}
details{border:1px solid var(--line);padding:13px 17px;border-radius:9px;background:var(--paper);margin:16px 0}summary{cursor:pointer;font-weight:650}details[open] summary{margin-bottom:12px}details p:last-child{margin-bottom:4px}
table{border-collapse:collapse;width:100%;background:var(--paper);font-size:.93rem;margin:18px 0}th,td{padding:12px 14px;border:1px solid var(--line);text-align:left;vertical-align:top}th{background:var(--soft)}
code,pre{font-family:ui-monospace,SFMono-Regular,Consolas,monospace;font-size:.89em}code{background:var(--code);border-radius:4px;padding:2px 4px}pre{overflow:auto;background:var(--code);padding:16px;border-radius:6px;line-height:1.5}pre code{padding:0}
footer{max-width:900px;margin:0 auto;border-top:1px solid var(--line);color:var(--muted);font-size:.82rem;padding:22px 0 36px;width:calc(100% - 40px)}
a:focus-visible,summary:focus-visible,select:focus-visible{outline:2px solid var(--accent);outline-offset:3px}
@media(max-width:620px){main{padding-top:28px;width:calc(100% - 32px)}.nav{padding:12px 16px;gap:8px}.navlinks{margin-left:0;gap:12px}.listening{padding:17px}th,td{padding:8px;font-size:.87rem}h2{font-size:1.4rem}.listen-tools a{margin-left:0}}
@media(prefers-reduced-motion:reduce){html{scroll-behavior:auto}}
"""
page="""<!doctype html>
<html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1">
<title>Proof-first architecture for recoverable observation | Signal Y</title>
<meta name="description" content="Proof-first architecture for recoverable observation and mathematical reasoning, with the discussion audio and verified proof routes.">
<style>"""+style+"""</style></head><body>
<header><nav class="nav" aria-label="Page navigation"><a class="brand" href="./">SIGNAL Y</a><div class="navlinks"><a href="#listen-heading">Listen</a><a href="#working-language">Working language</a><a href="#proofs-and-examples-by-affine-shape">Proofs</a><a href="#left-to-solve">Left to Solve</a><a href="https://github.com/signal-y-observatory/signal-y-observatory">Repository ↗</a></div></nav></header>
<main>"""+rendered+"""</main>
<footer>Front page from the <a href="https://github.com/signal-y-observatory/signal-y-observatory/blob/main/README.md">repository README</a>. Source revision: <code>"""+head[:12]+"""</code>.</footer>
<script>const audio=document.getElementById('discussion');document.getElementById('speed').addEventListener('change',e=>{audio.playbackRate=Number(e.target.value)});</script>
</body></html>"""
from html.parser import HTMLParser
class Check(HTMLParser):
    def __init__(self):super().__init__();self.ids=set();self.fragments=[];self.audio=0
    def handle_starttag(self,tag,attrs):
        a=dict(attrs)
        if "id" in a:self.ids.add(a["id"])
        if "name" in a:self.ids.add(a["name"])
        if tag=="a" and a.get("href","").startswith("#"):self.fragments.append(a["href"][1:])
        if tag=="source" and a.get("src")==AUDIO:self.audio+=1
check=Check();check.feed(page)
assert all(f in check.ids for f in check.fragments), set(check.fragments)-check.ids
assert check.audio==1
out=args.preview or root/"docs"
out.mkdir(parents=True,exist_ok=True)
(out/"index.html").write_text(page,encoding="utf-8",newline="\n")
(out/".nojekyll").touch()
if args.audio:
    dest=out/AUDIO
    dest.parent.mkdir(parents=True,exist_ok=True)
    shutil.copy2(args.audio,dest)
    assert hashlib.sha256(dest.read_bytes()).digest()==hashlib.sha256(args.audio.read_bytes()).digest()
assert (out/AUDIO).is_file()
print("PAGE VERIFIED:",out/"index.html")
print("AUDIO:",(out/AUDIO).stat().st_size,"bytes; all local nav anchors resolve")

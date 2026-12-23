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
hero = """
<section class="affine-demo" aria-label="Interactive affine displacement example">
 <div class="panel-top"><span class="panel-label"><span class="dot"></span> affine / 01</span><span class="locked">[ relation locked ]</span></div>
 <div class="demo-heading"><span>translate the carrier.</span><span class="equation">B − A = r</span></div>
 <svg id="affine-plot" viewBox="0 0 640 176" role="img" aria-labelledby="plot-title plot-desc">
 <title id="plot-title">Translation preserves signed displacement</title><desc id="plot-desc">A and B move together along a number line. The distance between them remains two.</desc>
 <defs><pattern id="dot-grid" width="25" height="25" patternUnits="userSpaceOnUse"><circle cx="1" cy="1" r="0.7" fill="#584b71" opacity=".6"/></pattern><marker id="arr" markerWidth="6" markerHeight="6" refX="5" refY="3" orient="auto-start-reverse"><path d="M0 0 L6 3 L0 6" fill="none" stroke="#8ce6a1" stroke-width="1.3"/></marker></defs>
 <rect width="640" height="176" rx="5" fill="url(#dot-grid)"/>
 <path d="M60 100 H580" class="axis"/>
 <g class="ticks"><path d="M60 95v10 M112 95v10 M164 95v10 M216 95v10 M268 95v10 M320 93v14 M372 95v10 M424 95v10 M476 95v10 M528 95v10 M580 95v10"/><text x="60" y="137">−5</text><text x="112" y="137">−4</text><text x="164" y="137">−3</text><text x="216" y="137">−2</text><text x="268" y="137">−1</text><text x="320" y="137">0</text><text x="372" y="137">1</text><text x="424" y="137">2</text><text x="476" y="137">3</text><text x="528" y="137">4</text><text x="580" y="137">5</text></g>
 <path id="displacement" d="M268 62 H372" class="displacement" marker-end="url(#arr)"/>
 <text id="r-label" x="320" y="47" class="r-label">r = 2</text>
 <g id="point-a" transform="translate(268 100)" class="point-a"><circle r="10"/><circle r="4"/><text y="-18">A</text></g>
 <g id="point-b" transform="translate(372 100)" class="point-b"><circle r="10"/><circle r="4"/><text y="-18">B</text></g>
 </svg>
 <div class="demo-controls"><label for="shift">shift <code>s = <output id="shift-value">0</output></code></label><input id="shift" type="range" min="-4" max="4" step="1" value="0"><button id="reset-shift" type="button">reset ↺</button></div>
 <div class="demo-readout" aria-live="polite"><span>A = <output id="a-value">−1</output></span><span>B = <output id="b-value">1</output></span><span class="locked">B − A = <output id="diff-value">2</output></span></div>
 <p class="demo-caption">move both points. the directed displacement stays fixed.</p>
</section>
"""
body=body.replace("# "+TITLE+"\n","# "+TITLE+"\n\n"+hero+"\n",1)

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
assert "affine-plot" in rendered
assert "<audio controls" in rendered and "Controlling an AI conversation through language" in rendered
assert "http" in rendered
style="""
:root{color-scheme:dark;--bg:#0c0b10;--paper:#14111e;--ink:#d9d4e4;--muted:#a9a0ba;--line:#3d354b;--accent:#bc9ef0;--green:#97e3a7;--soft:#1a1525;--code:#1b1724;--mono:"Cascadia Code","JetBrains Mono","IBM Plex Mono",Consolas,"Liberation Mono",monospace}
*{box-sizing:border-box}html{scroll-behavior:smooth}body{margin:0;color:var(--ink);font:15px/1.78 var(--mono);background:radial-gradient(ellipse at 50% 0%,#21192e 0%,transparent 45%),radial-gradient(#32283d66 0.7px,transparent 0.7px),var(--bg);background-size:auto,22px 22px,auto}
a{color:var(--accent);text-underline-offset:.22em;text-decoration-thickness:1px}a:hover{color:var(--green)}
header{position:sticky;top:0;z-index:5;background:#0c0b10ef;backdrop-filter:blur(12px);border-bottom:1px dotted var(--line)}.nav{max-width:900px;margin:auto;padding:15px 25px;display:flex;align-items:center;gap:18px;flex-wrap:wrap;border-inline:1px dotted var(--line)}.brand{font-size:.9rem;font-weight:700;letter-spacing:.09em;color:var(--accent);text-decoration:none}.brand:before{content:"> ";color:var(--green)}.navlinks{display:flex;gap:16px;flex-wrap:wrap;margin-left:auto;font-size:.79rem}.navlinks a{text-decoration:none;color:var(--muted)}.navlinks a:hover{color:var(--green)}
main{max-width:900px;margin:0 auto;padding:42px 26px;border-inline:1px dotted var(--line);background:linear-gradient(#0e0c14ee,#0c0b10fa)}h1,h2,h3{line-height:1.26;scroll-margin-top:100px}h1{font-size:clamp(1.85rem,4.8vw,3.05rem);font-weight:650;letter-spacing:-.06em;color:#f1eaf8;margin:0 0 24px;max-width:835px}main>h2{font-size:1.42rem;letter-spacing:-.025em;color:var(--accent);margin:42px -26px 20px;padding:18px 26px;border-block:1px dotted var(--line);background:#15101d}main>h2:before{content:"// ";color:var(--green)}h3{color:var(--accent);font-size:1.12rem}p{margin:0 0 16px}strong{font-weight:700;color:#ede4ff}ul{padding-left:1.5em}li{margin:.45em 0}li::marker{color:var(--accent)}
.math{font:600 1em var(--mono);white-space:nowrap;color:var(--green)}.listening,.affine-demo{background:linear-gradient(135deg,#1c1629,#13121b);border:1px solid #4f416a;box-shadow:inset 0 0 0 3px #0d0c12,0 0 24px #8f6ec20b;border-radius:5px}
.affine-demo{margin:0 0 30px;padding:16px 19px 14px}.panel-top,.demo-heading,.demo-readout{display:flex;align-items:center;justify-content:space-between;gap:10px;flex-wrap:wrap}.panel-top{font-size:.72rem;color:var(--muted);letter-spacing:.08em;text-transform:uppercase}.panel-label{display:flex;align-items:center;gap:7px}.dot{width:7px;height:7px;background:var(--green);border-radius:50%;display:inline-block;box-shadow:0 0 8px #97e3a788}.locked{color:var(--green)}.demo-heading{margin:15px 0 4px;font-size:1.06rem;font-weight:650;color:var(--ink)}.equation{color:var(--accent);font-size:1.2rem;letter-spacing:-.06em}
#affine-plot{display:block;width:100%;max-height:200px;background:#100d17;border:1px solid #30283d;border-radius:3px;margin:5px 0 14px}#affine-plot text{font:14px var(--mono);text-anchor:middle}.axis,.ticks path{stroke:#827692;fill:none;stroke-width:1.15}.ticks text{fill:#a69cb7}.displacement{stroke:var(--green);stroke-width:1.7;fill:none}.r-label{fill:var(--green)}.point-a{fill:#b89aea;stroke:#b89aea}.point-b{fill:#94dfa5;stroke:#94dfa5}.point-a circle:first-child,.point-b circle:first-child{fill:#171120;stroke-width:1.5}.point-a text,.point-b text{stroke:none}
.demo-controls{display:flex;gap:12px;align-items:center;flex-wrap:wrap;font-size:.82rem}.demo-controls label{white-space:nowrap}.demo-controls input{accent-color:var(--green);min-width:100px;flex:1}.demo-controls button,.listen-tools select{background:#1d1729;border:1px solid #524367;border-radius:3px;color:var(--accent);font:inherit;padding:5px 10px;cursor:pointer}.demo-controls button:hover{color:var(--green);border-color:var(--green)}.demo-readout{border-top:1px dotted var(--line);margin-top:13px;padding-top:10px;font-size:.84rem}.demo-caption{color:var(--muted);font-size:.73rem;margin:8px 0 0}
.listening{margin:30px 0 35px;padding:20px 23px;position:relative}.listening:before{content:"";position:absolute;left:0;top:0;bottom:0;width:3px;background:var(--accent);box-shadow:0 0 8px #b99aff55}.eyebrow{display:block;font-size:.72rem;letter-spacing:.10em;text-transform:uppercase;font-weight:600;color:var(--green)}.listening h2{margin:8px 0 9px;font-size:1.35rem;color:var(--ink)}.listening p{font-size:.88rem;color:var(--muted)}.listening audio{display:block;width:100%;margin:16px 0 10px;color-scheme:dark}.listen-tools{display:flex;align-items:center;gap:10px;flex-wrap:wrap;font-size:.8rem}.listen-tools a{margin-left:auto}
details{border:1px dotted #625373;padding:14px 16px;border-radius:3px;background:#15111d;margin:16px 0}summary{cursor:pointer;font-weight:650;color:var(--accent)}summary::marker{color:var(--green)}details[open] summary{margin-bottom:12px}details p:last-child{margin-bottom:4px}
table{border-collapse:collapse;width:100%;background:var(--paper);font-size:.89rem;margin:18px 0;table-layout:fixed}th,td{padding:12px 14px;border:1px dotted #51445e;text-align:left;vertical-align:top;overflow-wrap:anywhere}th{color:var(--green);background:#20182e}th:first-child{width:43%}
code,pre{font-family:var(--mono);font-size:.9em}code{background:var(--code);border-radius:3px;padding:2px 4px;color:var(--accent)}pre{overflow:auto;background:var(--code);padding:16px;border-radius:3px;line-height:1.5;border:1px solid #322a40}pre code{padding:0;color:var(--green)}
footer{max-width:900px;margin:0 auto;border-top:1px dotted var(--line);border-inline:1px dotted var(--line);color:var(--muted);font-size:.76rem;padding:22px 26px 36px;background:#0c0b10}
a:focus-visible,summary:focus-visible,select:focus-visible,button:focus-visible,input:focus-visible{outline:2px solid var(--green);outline-offset:3px}
@media(max-width:620px){body{font-size:14px}main{padding:27px 16px;border:none}.nav{padding:12px 16px;gap:8px;border:none}.navlinks{margin-left:0;gap:9px 13px;font-size:.74rem}.affine-demo{padding:12px}.listening{padding:17px}th,td{padding:8px;font-size:.82rem}main>h2{font-size:1.24rem;margin-inline:-16px;padding-inline:16px;scroll-margin-top:110px}.listen-tools a{margin-left:0}.demo-controls{gap:7px}.demo-readout{font-size:.78rem}.demo-caption{line-height:1.5}.panel-top{font-size:.62rem}footer{border-inline:none;padding:18px 16px}}
@media(prefers-reduced-motion:reduce){html{scroll-behavior:auto}}
"""
page="""<!doctype html>
<html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1">
<title>Proof-first architecture for recoverable observation | Signal Y</title>
<meta name="description" content="Proof-first architecture for recoverable observation and mathematical reasoning, with the discussion audio and verified proof routes.">
<style>"""+style+"""</style></head><body>
<header><nav class="nav" aria-label="Page navigation"><a class="brand" href="./">signal y / observatory</a><div class="navlinks"><a href="#listen-heading">Listen</a><a href="#working-language">Working language</a><a href="#proofs-and-examples-by-affine-shape">Proofs</a><a href="#left-to-solve">Left to Solve</a><a href="https://github.com/signal-y-observatory/signal-y-observatory">Repository ↗</a></div></nav></header>
<main>"""+rendered+"""</main>
<footer>Front page from the <a href="https://github.com/signal-y-observatory/signal-y-observatory/blob/main/README.md">repository README</a>. Source revision: <code>"""+head[:12]+"""</code>.</footer>
<script>const audio=document.getElementById('discussion');document.getElementById('speed').addEventListener('change',e=>{audio.playbackRate=Number(e.target.value)});
const slider=document.getElementById('shift'),f=n=>String(n).replace('-', '−'),x=n=>320+52*n;
function translate(){const s=Number(slider.value),a=-1+s,b=1+s;document.getElementById('shift-value').value=f(s);document.getElementById('a-value').value=f(a);document.getElementById('b-value').value=f(b);document.getElementById('diff-value').value=f(b-a);document.getElementById('point-a').setAttribute('transform','translate('+x(a)+' 100)');document.getElementById('point-b').setAttribute('transform','translate('+x(b)+' 100)');document.getElementById('displacement').setAttribute('d','M'+x(a)+' 62 H'+x(b));document.getElementById('r-label').setAttribute('x',String((x(a)+x(b))/2));}
slider.addEventListener('input',translate);document.getElementById('reset-shift').addEventListener('click',()=>{slider.value=0;translate();});translate();</script>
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

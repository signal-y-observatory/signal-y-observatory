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
head=subprocess.check_output(["git","log","-1","--format=%H","--","README.md"],cwd=root,text=True).strip()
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
 </div>
 <audio controls preload="metadata" id="discussion" aria-label="How Lean 4 Stops AI Hallucinations">
  <source src="assets/How_Lean_4_Stops_AI_Hallucinations_compressed.mp3" type="audio/mpeg">
  Your browser does not support audio playback.
 </audio>
 <div class="listen-tools"><label for="speed">Playback speed</label>
 <select id="speed" aria-label="Playback speed"><option value="0.75">0.75×</option><option value="1" selected>1×</option><option value="1.25">1.25×</option><option value="1.5">1.5×</option><option value="2">2×</option></select>
 <a href="assets/How_Lean_4_Stops_AI_Hallucinations_compressed.mp3" download>Download MP3</a></div>
</section>
"""
assert body.count("# "+TITLE+"\n")==1
body=body.replace("# "+TITLE+"\n","# "+TITLE+"\n\n"+player+"\n",1)
rendered=markdown.markdown(body, extensions=["tables","fenced_code","toc","md_in_html"], output_format="html5")
example_heading='<h2 id="example">Example</h2>'
assert rendered.count(example_heading)==1
rendered=rendered.replace(example_heading,example_heading+'''
<figure class="affine"><svg viewBox="0 0 780 236" role="img" aria-labelledby="affine-title affine-desc" xmlns="http://www.w3.org/2000/svg"><title id="affine-title">Common translation on a number line</title><desc id="affine-desc">A and B at negative one and one translate left four units to negative five and negative three. Their directed displacement remains two units.</desc><defs><pattern id="dotgrid" width="26" height="26" patternUnits="userSpaceOnUse"><circle cx="1" cy="1" r=".7" fill="#494b50"/></pattern><marker id="arrow" orient="auto" markerWidth="7" markerHeight="7" refX="6" refY="3.5"><path d="M0 0L7 3.5L0 7Z" fill="#a1a3a6"/></marker><marker id="whitearrow" orient="auto" markerWidth="7" markerHeight="7" refX="6" refY="3.5"><path d="M0 0L7 3.5L0 7Z" fill="#f3f2ef"/></marker></defs><rect width="780" height="236" fill="url(#dotgrid)"/><g fill="none" stroke="#55585c" stroke-width="1"><path d="M105 72H745M105 168H745"/><path d="M150 67v10m80-10v10m80-10v10m80-10v10m80-10v10m80-10v10m80-10v10m80-10v10M150 163v10m80-10v10m80-10v10m80-10v10m80-10v10m80-10v10m80-10v10m80-10v10"/></g><g fill="#96999d" font-size="12" font-family="monospace"><text x="6" y="76">BEFORE</text><text x="6" y="172">AFTER</text><text x="150" y="213" text-anchor="middle">−5</text><text x="230" y="213" text-anchor="middle">−4</text><text x="310" y="213" text-anchor="middle">−3</text><text x="390" y="213" text-anchor="middle">−2</text><text x="470" y="213" text-anchor="middle">−1</text><text x="550" y="213" text-anchor="middle">0</text><text x="630" y="213" text-anchor="middle">1</text><text x="710" y="213" text-anchor="middle">2</text></g><g stroke="#a1a3a6" stroke-width="1.4" fill="none" stroke-dasharray="5 5"><path d="M470 80L150 160" marker-end="url(#arrow)"/><path d="M630 80L310 160" marker-end="url(#arrow)"/></g><g fill="#f3f2ef" font-family="monospace" font-size="14"><text x="470" y="51" text-anchor="middle">A</text><text x="630" y="51" text-anchor="middle">B</text><text x="150" y="151" text-anchor="middle">A′</text><text x="310" y="151" text-anchor="middle">B′</text><text x="550" y="29" text-anchor="middle">r = 2</text><text x="230" y="126" text-anchor="middle">r = 2</text><text x="665" y="124" font-size="12" fill="#96999d">shift −4</text></g><g stroke="#f3f2ef" stroke-width="2.2" fill="none"><path d="M470 72H624" marker-end="url(#whitearrow)"/><path d="M150 168H304" marker-end="url(#whitearrow)"/></g><g fill="#f3f2ef"><circle cx="470" cy="72" r="4"/><circle cx="630" cy="72" r="4"/><circle cx="150" cy="168" r="4"/><circle cx="310" cy="168" r="4"/></g></svg><figcaption><span>Fig 01 / Common translation</span><span>B − A = B′ − A′ = 2</span></figcaption></figure>
''',1)
assert "<audio controls" in rendered and "Controlling an AI conversation through language" in rendered
assert "http" in rendered
style="""
:root{color-scheme:dark;--bg:#101010;--paper:#181818;--ink:#d3d3d3;--muted:#a6a6a6;--line:#3d3d3d;--accent:#ededeb;--soft:#202020;--code:#191919;--mono:"Cascadia Code","JetBrains Mono","IBM Plex Mono",Consolas,"Liberation Mono",monospace}
*{box-sizing:border-box}html{scroll-behavior:smooth}body{margin:0;color:var(--ink);font:15px/1.78 var(--mono);background:var(--bg)}
a{color:var(--accent);text-underline-offset:.22em;text-decoration-thickness:1px}a:hover{color:#fff}
header{position:sticky;top:0;z-index:5;background:var(--bg);border-bottom:1px dotted var(--line)}.nav{max-width:900px;margin:auto;padding:15px 25px;display:flex;align-items:center;gap:18px;flex-wrap:wrap;border-inline:1px dotted var(--line)}.brand{font-size:.9rem;font-weight:700;letter-spacing:.09em;color:var(--accent);text-decoration:none}.brand:before{content:"> ";color:var(--muted)}.navlinks{display:flex;gap:16px;flex-wrap:wrap;margin-left:auto;font-size:.79rem}.navlinks a{text-decoration:none;color:var(--muted)}.navlinks a:hover{color:var(--accent)}
main{max-width:900px;margin:0 auto;padding:42px 26px;border-inline:1px dotted var(--line);background:var(--bg)}h1,h2,h3{line-height:1.26;scroll-margin-top:100px}h1{font-size:clamp(1.85rem,4.8vw,3.05rem);font-weight:650;letter-spacing:-.06em;color:#f0f0ed;margin:0 0 24px;max-width:835px}main>h2{font-size:1.42rem;letter-spacing:-.025em;color:var(--accent);margin:42px -26px 20px;padding:18px 26px;border-block:1px dotted var(--line);background:var(--paper)}main>h2:before{content:"// ";color:var(--muted)}h3{color:var(--accent);font-size:1.12rem}p{margin:0 0 16px}strong{font-weight:700;color:#ededeb}ul{padding-left:1.5em}li{margin:.45em 0}li::marker{color:var(--muted)}
.math{font:600 1em var(--mono);white-space:nowrap;color:var(--accent)}
.listening{margin:0 0 30px;padding:17px 22px;background:var(--paper);border:1px solid var(--line);border-radius:4px}.eyebrow{display:block;font-size:.72rem;letter-spacing:.09em;text-transform:uppercase;font-weight:600;color:var(--muted)}.listening h2{margin:7px 0 8px;font-size:1.26rem;color:var(--accent)}.listening audio{display:block;width:100%;margin:13px 0 8px;color-scheme:dark}.listen-tools{display:flex;align-items:center;gap:10px;flex-wrap:wrap;font-size:.8rem}.listen-tools a{margin-left:auto}.listen-tools select{background:var(--soft);border:1px solid var(--line);border-radius:3px;color:var(--accent);font:inherit;padding:5px 10px;cursor:pointer}
details{border:1px dotted #555;padding:14px 16px;border-radius:3px;background:var(--paper);margin:16px 0}summary{cursor:pointer;font-weight:650;color:var(--accent)}summary::marker{color:var(--muted)}details[open] summary{margin-bottom:12px}details p:last-child{margin-bottom:4px}
table{border-collapse:collapse;width:100%;background:var(--paper);font-size:.89rem;margin:18px 0;table-layout:fixed}th,td{padding:12px 14px;border:1px dotted #555;text-align:left;vertical-align:top;overflow-wrap:anywhere}th{color:var(--accent);background:var(--soft)}th:first-child{width:43%}
code,pre{font-family:var(--mono);font-size:.9em}code{background:var(--code);border-radius:3px;padding:2px 4px;color:var(--accent)}pre{overflow:auto;background:var(--code);padding:16px;border-radius:3px;line-height:1.5;border:1px solid #373737}pre code{padding:0;color:var(--accent)}
footer{max-width:900px;margin:0 auto;border-top:1px dotted var(--line);border-inline:1px dotted var(--line);color:var(--muted);font-size:.76rem;padding:22px 26px 36px;background:var(--bg)}
a:focus-visible,summary:focus-visible,select:focus-visible{outline:2px solid var(--accent);outline-offset:3px}
@media(max-width:620px){body{font-size:14px}main{padding:27px 16px;border:none}.nav{padding:12px 16px;gap:8px;border:none}.navlinks{margin-left:0;gap:9px 13px;font-size:.74rem}.listening{padding:15px}th,td{padding:8px;font-size:.82rem}main>h2{font-size:1.24rem;margin-inline:-16px;padding-inline:16px;scroll-margin-top:110px}.listen-tools a{margin-left:0}footer{border-inline:none;padding:18px 16px}}
@media(prefers-reduced-motion:reduce){html{scroll-behavior:auto}}

:root{--bg:#121315;--paper:#191a1c;--ink:#c7c8c9;--muted:#95979a;--line:#323438;--accent:#f3f2ef;--soft:#222427;--code:#18191c;--mono:"Cascadia Code","JetBrains Mono","IBM Plex Mono",Consolas,"Liberation Mono",monospace}
html{scroll-behavior:auto}
body{font-size:15px;line-height:1.8;letter-spacing:-.025em;background:var(--bg)}
header{position:relative;border-bottom:1px solid var(--line)}.nav{max-width:1110px;border:0;padding:24px 30px;gap:24px}.brand{font-size:12px;letter-spacing:.12em;text-transform:uppercase}.brand:before{content:"⊕ ";color:var(--accent);font-size:17px}.navlinks{font-size:12px;gap:22px}
main{max-width:1110px;padding:64px 30px 90px;border:0;background:none;counter-reset:section}
h1{font-size:clamp(2.5rem,5.4vw,5.1rem);line-height:1.07;font-weight:600;letter-spacing:-.08em;max-width:1050px;margin:0 0 38px;color:var(--accent);text-wrap:balance}
main>p,main>ul{max-width:850px}main>p{margin-bottom:21px}
.listening{display:grid;grid-template-columns:1fr minmax(300px,1.1fr);gap:12px 32px;align-items:center;margin:0 0 38px;padding:24px 0;background:none;border:0;border-top:1px solid var(--line);border-bottom:1px solid var(--line);border-radius:0}.listening h2{font-size:1.25rem;line-height:1.25;margin:8px 0 0;letter-spacing:-.045em}.listening audio{margin:0;max-width:540px;min-width:0}.listen-tools{grid-column:2;justify-content:space-between;font-size:11px;color:var(--muted)}.listen-tools select{border-radius:0;background:none}.eyebrow{font-size:10px;letter-spacing:.14em}
main>h2{counter-increment:section;margin:56px 0 25px;padding:21px 0 0;border:0;border-top:1px solid var(--line);background:none;font-size:1.85rem;letter-spacing:-.055em;display:flex;align-items:baseline;gap:15px;scroll-margin-top:20px}main>h2:before{content:"0" counter(section);font-size:11px;font-weight:400;letter-spacing:.08em;color:var(--muted)}
figure.affine{margin:25px 0 28px;padding:16px 20px 13px;border:1px solid var(--line);background:var(--paper);max-width:850px;border-radius:0}
figure.affine svg{display:block;width:100%;height:auto}figure.affine figcaption{display:flex;justify-content:space-between;gap:8px;font-size:10px;color:var(--muted);letter-spacing:.09em;text-transform:uppercase}
details{max-width:850px;border:1px solid var(--line);border-radius:0;padding:18px;margin:22px 0;background:transparent}summary{font-size:14px}table{max-width:950px;background:transparent;font-size:14px;border:0}th,td{border:0;border-bottom:1px solid var(--line);padding:17px 12px}th{font-size:11px;text-transform:uppercase;letter-spacing:.08em;color:var(--muted);background:none}th:first-child{width:42%}td:first-child a{text-decoration:none;color:var(--accent)}td:first-child a:after{content:" ↗";font-size:11px;color:var(--muted)}
pre{max-width:850px;border-radius:0;border:1px solid var(--line)}footer{max-width:1110px;border-inline:0;border-top:1px solid var(--line);padding:28px 30px;margin:auto}
@media(max-width:700px){.nav{padding:16px 19px;gap:8px}.navlinks{width:100%;margin-left:0;gap:8px 16px}.brand{font-size:11px}main{padding:39px 19px 56px}h1{font-size:clamp(2rem,8vw,3.25rem);margin-bottom:26px;letter-spacing:-.07em;text-wrap:wrap}.listening{grid-template-columns:1fr;padding:18px 0;margin-bottom:30px;gap:14px}.listen-tools{grid-column:1}.listening audio{max-width:none}.listen-tools a{margin-left:auto}main>h2{font-size:1.42rem;margin:40px 0 18px;padding:16px 0 0}.affine figcaption{flex-wrap:wrap}figure.affine{padding:10px 8px}table{font-size:12px}th,td{padding:12px 7px}footer{padding:20px 19px}}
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
</script>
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
assert page.count('<figure class="affine">')==1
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

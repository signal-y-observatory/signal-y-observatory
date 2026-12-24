from pathlib import Path
import argparse, hashlib, html, re, shutil, subprocess, sys
from urllib.parse import quote, urlsplit
import markdown

TITLE = "How to be faster than everyone"
PAGE_TITLE = TITLE
REPO = "https://github.com/signal-y-observatory/signal-y-observatory"
AUDIO = "assets/Fixing_AI_Hallucinations_With_Lean_4.mp3"
# Audio is intentionally absent from the published page until a replacement is ready.
SHOW_AUDIO = False
parser=argparse.ArgumentParser()
parser.add_argument("--audio", type=Path)
parser.add_argument("--preview", type=Path)
args=parser.parse_args()
root=Path(__file__).resolve().parents[1] if Path(__file__).resolve().parent.name=="tools" else Path.cwd()
source=root/"README.md"
readme=source.read_text(encoding="utf-8")
assert readme.startswith("# "+TITLE+"\n"), "Review changed opening before generating"
readme_blob=subprocess.check_output(["git","hash-object",str(source)],cwd=root,text=True).strip()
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
# The repository entry link points to this very page, so omit it here.
body=re.sub(r"(?m)^\[Enter\.\]\(https://signal-y-observatory\.github\.io/signal-y-observatory/\)\s*\n", "", body)
def math(m):
    raw=m.group(1).replace("\\to","→").replace("-","−")
    return '<span class="math">'+html.escape(raw)+'</span>'
body=re.sub(r"\$([^$\n]+)\$",math,body)

player = """
<section class="listening" aria-labelledby="listen-heading">
 <div class="listen-intro"><span class="eyebrow">Audio discussion · 39:05</span>
 <h2 id="listen-heading">Fixing AI Hallucinations with Lean 4</h2>
 </div>
 <audio controls preload="metadata" id="discussion" aria-label="Fixing AI Hallucinations with Lean 4">
  <source src="assets/Fixing_AI_Hallucinations_With_Lean_4.mp3" type="audio/mpeg">
  Your browser does not support audio playback.
 </audio>
 <div class="listen-tools"><label for="speed">Playback speed</label>
 <select id="speed" aria-label="Playback speed"><option value="0.75">0.75×</option><option value="1" selected>1×</option><option value="1.25">1.25×</option><option value="1.5">1.5×</option><option value="2">2×</option></select>
 <a href="assets/Fixing_AI_Hallucinations_With_Lean_4.mp3" download>Download MP3</a></div>
</section>
"""
rendered=markdown.markdown(body, extensions=["tables","fenced_code","toc","md_in_html"], output_format="html5")
# Keep repository-authored examples, working language and proof links live.
# The public page uses the README heading and opening; retain its teaching examples.
original_heading='<h1 id="how-to-be-faster-than-everyone">'+TITLE+'</h1>'
example_heading='<h2 id="example">Example</h2>'
workflow_heading='<h2 id="how-the-work-moves">How the work moves</h2>'
assert rendered.startswith(original_heading), "Review changed opening"
assert rendered.count(example_heading)==rendered.count(workflow_heading)==1
intro, remainder=rendered[len(original_heading):].split(example_heading,1)
example, remainder=remainder.split(workflow_heading,1)
hero = f"""
<section class="hero" aria-labelledby="page-title">
  <p class="eyebrow">Proof-first architecture · Recoverable observation</p>
  <h1 id="page-title">{html.escape(PAGE_TITLE)}</h1>
  <p class="lead">Map the entire space first.</p>
  <p class="hero-description">Model anything through affine relationships. For a translation-invariant question, 6,561 ordered pairs in four ternary dimensions reduce to 81 relative cases.</p>
</section>
"""
model = """
<h2 id="model">Model the relationship</h2>
<ol class="method">
  <li><div><strong>Establish the referent.</strong><p>State the original problem. Identify the starting state A, the observed or intended state B, and the relationship R connecting them. Name the carrier in which the comparison takes place.</p></div></li>
  <li><div><strong>Decide what is fixed.</strong><p>Name the eventuality. State what can change, what must already hold, and what counts as done. A change of wording, coordinates or approach must not silently change the problem.</p></div></li>
  <li><div><strong>Define the movement.</strong><p>Translate, combine, project, compose, intersect or count according to the actual structure. An affine map <span class="math">f(x) = Mx + t</span> carries the displacement to <span class="math">Mr</span>. A common translation preserves r.</p></div></li>
  <li><div><strong>Test and recover.</strong><p>Retain the exact evidence for the move. If a reduced observation has several possible sources, keep those possibilities distinct until the evidence identifies the original. Then continue from the last checked result.</p></div></li>
</ol>
<p class="note"><strong>Scope:</strong> Not everything is itself an affine space. Subtract points only in a shared affine carrier. For other objects, establish the relation and its representation first; state any extra metric, logical, probabilistic or empirical conditions explicitly.</p>
<h2 id="three-readings">Three readings of the same movement</h2>
<div class="readings">
  <article><span class="eyebrow">01 / Affine</span><h3>What stays fixed?</h3><p>Preserve or explicitly transport the relationship as the representation changes.</p></article>
  <article><span class="eyebrow">02 / Exact subset</span><h3>What connects the step?</h3><p>Establish exact membership and retain the witness for the particular movement, not merely a plausible endpoint.</p></article>
  <article><span class="eyebrow">03 / Residue cylinder</span><h3>What is left unresolved?</h3><p>Check residue compatibility after projection. Distinguish the original source from other sources that fit a reading.</p></article>
</div>
<p>All three must refer to the same construction. The <a href="https://github.com/signal-y-observatory/signal-y-observatory/blob/main/ARCHITECTURE.md#3-three-lattices">formal architecture</a> defines these lattices and their connections on the specified carriers.</p>
<h2 id="apply">Fields of application</h2>
<p>Start with the whole space. Then separate the problems by the relationships they actually contain, rather than by the names of the disciplines.</p>
<dl class="field-map">
  <div><dt>Mathematics</dt><dd>Affine and Euclidean geometry · Linear algebra · Convex geometry · Number theory · Combinatorics · Graph theory · Topology · Analysis · Probability · Statistics · Optimization</dd></div>
  <div><dt>Physical sciences</dt><dd>Classical mechanics · Electromagnetism · Optics · Acoustics · Thermodynamics · Quantum information · Astronomy · Geophysics</dd></div>
  <div><dt>Matter and life</dt><dd>Chemistry · Crystallography · Molecular geometry · Materials science · Biophysics · Bioinformatics · Ecology · Systems biology</dd></div>
  <div><dt>Engineering and space</dt><dd>Robotics · Control systems · Signal processing · Communications · Imaging · Computer vision · Computer graphics · CAD · Architecture · Surveying · Geographic information systems</dd></div>
  <div><dt>Computation and information</dt><dd>Algorithms · Data structures · Databases · Coding theory · Information theory · Formal verification · Software engineering · Machine learning · AI agents · Natural language processing</dd></div>
  <div><dt>Human and social systems</dt><dd>Linguistics · Education · Philosophy · History · Psychology · Social networks · Economics · Econometrics · Finance · Logistics · Decision science</dd></div>
  <div><dt>Creative work</dt><dd>Visual art · Design · Photography · Music analysis · Movement analysis · Animation · Game design</dd></div>
</dl>
<p class="note">This is an intake of possible applications, not a claim that every object in every field is affine. Identify the carrier, operation and preserved relationship in each problem. A shared mathematical shape permits transfer; additional assumptions stay with their original field.</p>
<h2 id="transfer">How the fields connect</h2>
<p>The following operations are the shared mathematics. The domain supplies the objects and evidence; the operation determines what can be transferred.</p>
<div class="transfer-map">
  <article><h3>Translation and coordinate change</h3><p>Geometry → physics → robotics → graphics → surveying</p><p class="transfer-invariant">Common coordinate changes carry the same directed displacement.</p></article>
  <article><h3>Affine combinations and new sites</h3><p>Convex geometry → optimization → statistical mixtures → molecular geometry → materials and CAD</p><p class="transfer-invariant">Coefficients summing to one determine the new point. Track new sites and their incidence separately.</p></article>
  <article><h3>Projection, fibers and residues</h3><p>Geometry → optics and sensing → communications → imaging → data and AI</p><p class="transfer-invariant">A reduced reading retains an image, not necessarily its original source. Recovery requires the missing witness.</p></article>
  <article><h3>Iterated and conditional transport</h3><p>Dynamical systems → control → algorithms → software tests → agent workflows</p><p class="transfer-invariant">Composition retains its intermediate states; a matching endpoint alone does not recover the path.</p></article>
  <article><h3>Incidence and intersection</h3><p>Combinatorics → graph theory → cage models → network analysis → spatial planning</p><p class="transfer-invariant">Preserve the connection or intersection witness when changing labels or coordinates.</p></article>
  <article><h3>Additive relations and spectral counts</h3><p>Number theory → combinatorics → Fourier analysis → coding theory → statistics</p><p class="transfer-invariant">Retain the original sums, differences, multiplicities and the conditions under which a count or spectral estimate transfers.</p></article>
</div>
<h3 class="transfer-title">One relationship carried through multiple fields</h3>
<p>Use the integer plane as a shared model. Two different sites A = (2, 1) and B = (1, 2) have displacement <span class="math">r = (−1, 1)</span>. A reading <span class="math">s = x + y</span> sends both sites to 3. The displacement has disappeared from that reading, but the original sites have not become the same.</p>
<p>Retain a second reading <span class="math">w = x − 2y</span>. It gives 0 at A and −3 at B. Together the readings recover the original coordinates:</p>
<div class="transfer-equation"><span class="math">x = (2s + w)/3</span><span class="math">y = (s − w)/3</span></div>
<p>In the integer carrier, the residue condition <span class="math">s ≡ w (mod 3)</span> is exactly what permits both recovered coordinates to be integers. The two actual records are (3, 0) and (3, −3); both satisfy it, and they recover different sources.</p>
<div class="transfer-table">
  <div><strong>Geometry &amp; linear algebra</strong><span>Two sites, two linear readings and an inverse coordinate map.</span></div>
  <div><strong>Physics &amp; engineering</strong><span>In an ideal linear sensor model, the first measurement is the sum; the second distinguishes the readings.</span></div>
  <div><strong>Chemistry &amp; materials</strong><span>If x and y are two nonnegative component amounts, a total alone loses composition; a calibrated second measurement recovers it under the same linear model.</span></div>
  <div><strong>Information theory &amp; imaging</strong><span>One channel gives the shared image. The second observation supplies the information required for exact recovery on this carrier.</span></div>
  <div><strong>Statistics &amp; databases</strong><span>A total merges different records. The preserved contrast and residue determine which original record is consistent.</span></div>
  <div><strong>Software &amp; verification</strong><span>Encode the readings, require the residue check, recover x and y, and test the original input rather than merely matching its sum.</span></div>
  <div><strong>Language &amp; AI</strong><span>The analogous observation is that two explanations can fit one answer. Retain the source, assumptions and evidence needed to distinguish them; do not assign numerical coordinates to words without a specified model.</span></div>
</div>
<p>The exact calculation is shared by the first six applications whenever their data really obey the stated integer linear model. Language uses the distinction as a reasoning test, not as an assertion that a word is an integer point. Other fields may adopt the same model or need a different carrier.</p>
<p><a href="https://github.com/signal-y-observatory/signal-y-observatory/blob/main/SignalY/ProjectionBoundary.lean">Projection boundary ↗</a> · <a href="https://github.com/signal-y-observatory/signal-y-observatory/blob/main/BROADCAST-PROJECTION.md">Broadcast projection ↗</a> · <a href="https://github.com/signal-y-observatory/signal-y-observatory/blob/main/CAGE-FAMILIES.md">Cage families ↗</a> · <a href="https://github.com/signal-y-observatory/signal-y-observatory/blob/main/guides/AI-WITH-LANGUAGE.md">Working with AI through language ↗</a> · <a href="https://github.com/signal-y-observatory/signal-y-observatory/blob/main/SIGNAL-Y.md#agent-instruction">Agent instruction ↗</a></p>
<p>Keep the mathematics with its witnesses as it moves between fields. A proof in one field only establishes a claim in another after the correspondence and its hypotheses have been exhibited.</p>
"""
# Preserve the original example anchor as well as the former page-title anchor.
opening=hero+(player if SHOW_AUDIO else "")
# Display the README introduction in the open, without repeating the hero lead.
lead_intro="<p><strong>Map the entire space first.</strong></p>"
assert intro.strip().startswith(lead_intro)
opening+=intro.strip()[len(lead_intro):]
opening+='<h2 id="example">What moves and what stays fixed</h2><p>On a shared affine carrier, write <span class="math">B − A = r</span>. The displacement r describes the relationship independently of the coordinate origin.</p>'+example
opening+=model+workflow_heading+remainder
rendered=opening
assert rendered.count("<audio controls")==int(SHOW_AUDIO) and "Controlling an AI conversation through language" in rendered
style="""
:root{color-scheme:dark;--bg:#121315;--paper:#191a1c;--ink:#c9c9c7;--muted:#a3a3a3;--line:#383a3d;--accent:#f2f1ed;--soft:#222427;--mono:"Cascadia Code","JetBrains Mono","IBM Plex Mono",Consolas,"Liberation Mono",monospace}
*{box-sizing:border-box}
body{margin:0;background:var(--bg);color:var(--ink);font:15px/1.8 var(--mono);letter-spacing:-.018em}
a{color:var(--accent);text-underline-offset:.22em;text-decoration-thickness:1px}a:hover{color:#fff}
a:focus-visible,summary:focus-visible,select:focus-visible{outline:2px solid var(--accent);outline-offset:4px}
header{border-bottom:1px solid var(--line)}.nav{max-width:1000px;margin:auto;display:flex;justify-content:space-between;align-items:center;gap:20px;flex-wrap:wrap;padding:22px 28px}
.brand{font-size:12px;font-weight:700;text-transform:uppercase;letter-spacing:.1em;text-decoration:none}.brand:before{content:"⊕ ";font-size:17px}
.navlinks{display:flex;flex-wrap:wrap;gap:8px 18px;font-size:12px}.navlinks a{color:var(--muted);text-decoration:none}.navlinks a:hover{color:var(--accent)}
main,footer{max-width:1000px;margin:auto;padding-inline:28px}main{padding-top:56px;padding-bottom:72px;counter-reset:section}
.hero{text-align:center;margin:0 auto 36px;max-width:850px}
.eyebrow{display:block;font-size:11px;letter-spacing:.11em;text-transform:uppercase;font-weight:600;color:var(--muted)}
.hero .eyebrow{margin:0 0 17px}h1,h2,h3{color:var(--accent);line-height:1.22}
h1{font-size:clamp(2rem,5vw,3.85rem);letter-spacing:-.075em;font-weight:600;text-wrap:balance;line-height:1.12;margin:0 0 25px}
.hero .lead{font-size:clamp(1rem,2.2vw,1.25rem);color:var(--accent);margin-bottom:7px;text-wrap:balance}
.hero-description{max-width:710px;margin:auto;color:var(--muted);text-wrap:pretty}
main>h2{counter-increment:section;margin:44px 0 19px;padding:22px 0 0;border-top:1px solid var(--line);font-size:clamp(1.4rem,3vw,1.86rem);letter-spacing:-.05em;display:flex;align-items:baseline;gap:15px;scroll-margin-top:20px}
main>h2:before{content:counter(section,decimal-leading-zero);font-size:11px;letter-spacing:.07em;color:var(--muted);font-weight:400}
h3{font-size:1.04rem;margin:0 0 10px;letter-spacing:-.035em}p{margin:0 0 17px}strong{font-weight:650;color:var(--accent)}
ul{padding-left:1.5em}li{margin:.45em 0}li::marker{color:var(--muted)}.math{font:600 1em var(--mono);color:var(--accent);white-space:nowrap}
.listening{display:grid;grid-template-columns:minmax(0,1fr) minmax(0,1.15fr);gap:12px 28px;align-items:center;margin:0 0 18px;padding:20px 0;border-block:1px solid var(--line)}
.listening h2{font-size:1.11rem;margin:7px 0 0;letter-spacing:-.04em}
.listening audio{display:block;width:100%;min-width:0;color-scheme:dark}
.listen-tools{grid-column:2;display:flex;align-items:center;gap:10px;flex-wrap:wrap;font-size:11px;color:var(--muted)}.listen-tools a{margin-left:auto}
.listen-tools select{font:inherit;color:var(--accent);background:var(--paper);border:1px solid var(--line);padding:5px 9px;border-radius:0}
.method{list-style:none;counter-reset:method;padding:0;margin:14px 0 20px}
.method li{counter-increment:method;display:grid;grid-template-columns:32px minmax(0,1fr);gap:12px;border-bottom:1px solid var(--line);padding:15px 0;margin:0}.method li:before{content:counter(method,decimal-leading-zero);font-size:11px;color:var(--muted);padding-top:3px}.method li p{margin:4px 0 0}
.note{border-left:2px solid var(--muted);padding:10px 0 10px 15px;color:var(--muted);font-size:13px}
.readings{display:grid;grid-template-columns:repeat(3,minmax(0,1fr));gap:0;border-block:1px solid var(--line);margin:18px 0}
.readings article{padding:20px 16px;border-right:1px solid var(--line)}.readings article:first-child{padding-left:0}.readings article:last-child{border-right:0;padding-right:0}
.readings h3{margin-top:12px}.readings p{font-size:13px;margin:0}
.field-map,.transfer-map,.transfer-table{margin:18px 0 24px}
.field-map div,.transfer-table div{display:grid;grid-template-columns:minmax(0,1fr) minmax(0,2.4fr);gap:16px;border-bottom:1px solid var(--line);padding:13px 0}
.field-map dt,.transfer-table strong{color:var(--accent);font-weight:650;font-size:13px}.field-map dd,.transfer-table span{margin:0;font-size:13px}
.transfer-map{display:grid;grid-template-columns:repeat(2,minmax(0,1fr));border-block:1px solid var(--line)}
.transfer-map article{padding:17px 18px;border-bottom:1px solid var(--line)}.transfer-map article:nth-child(odd){border-right:1px solid var(--line);padding-left:0}.transfer-map article:nth-child(even){padding-right:0}.transfer-map article:nth-last-child(-n+2){border-bottom:0}
.transfer-map article p{font-size:13px;margin:0 0 9px;color:var(--accent)}.transfer-map article .transfer-invariant{color:var(--muted);margin:0}
.transfer-title{margin:34px 0 12px;font-size:1.16rem}.transfer-equation{display:flex;gap:18px 36px;flex-wrap:wrap;border-block:1px solid var(--line);padding:13px 0;margin:13px 0 17px}.transfer-equation .math{font-size:14px}

details{border:1px solid var(--line);padding:17px;margin:18px 0;background:none}summary{cursor:pointer;font-weight:650;color:var(--accent)}details[open] summary{margin-bottom:13px}details p:last-child{margin-bottom:0}
table{width:100%;border-collapse:collapse;table-layout:fixed;margin:16px 0;font-size:14px}th,td{border-bottom:1px solid var(--line);padding:14px 11px;text-align:left;vertical-align:top;overflow-wrap:anywhere}th{font-size:11px;text-transform:uppercase;letter-spacing:.08em;color:var(--muted);font-weight:600}th:first-child{width:42%}td:first-child a{text-decoration:none}td:first-child a:after{content:" ↗";font-size:11px;color:var(--muted)}
pre{overflow:auto;background:var(--paper);border:1px solid var(--line);padding:16px;line-height:1.5}code,pre{font-family:var(--mono);font-size:.92em;color:var(--accent)}code{overflow-wrap:anywhere}pre code{overflow-wrap:normal}
footer{border-top:1px solid var(--line);padding-top:24px;padding-bottom:32px;font-size:12px;color:var(--muted);overflow-wrap:anywhere}
@media(max-width:720px){body{font-size:14px;line-height:1.7}.nav{padding:16px 18px;gap:8px}.navlinks{width:100%;gap:6px 15px}.brand{font-size:11px}main,footer{padding-inline:18px}main{padding-top:36px;padding-bottom:48px}.hero{margin-bottom:26px}.hero .eyebrow{font-size:10px}h1{font-size:clamp(2rem,8vw,3.15rem);letter-spacing:-.065em}.listening{grid-template-columns:1fr;padding:18px 0;gap:12px}.listen-tools{grid-column:1}main>h2{margin:34px 0 16px;padding-top:16px;gap:10px}.readings{grid-template-columns:1fr}.readings article,.readings article:first-child,.readings article:last-child{padding:16px 0;border:0;border-bottom:1px solid var(--line)}.readings article:last-child{border:0}.field-map div,.transfer-table div{grid-template-columns:1fr;gap:4px}.transfer-map{grid-template-columns:1fr}.transfer-map article,.transfer-map article:nth-child(odd),.transfer-map article:nth-child(even),.transfer-map article:nth-last-child(-n+2){padding:15px 0;border:0;border-bottom:1px solid var(--line)}.transfer-map article:last-child{border-bottom:0}th,td{font-size:12px;padding:10px 7px}.method li{grid-template-columns:25px minmax(0,1fr);gap:7px}.math{white-space:normal}}
@media(prefers-reduced-motion:reduce){*{scroll-behavior:auto}}
"""
page="""<!doctype html>
<html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1">
<title>"""+html.escape(PAGE_TITLE)+""" | Signal Y</title>
<meta name="description" content="Map the entire space first. Reuse affine relationships across problems, verify exact movements, and recover each original referent.">
<style>"""+style+"""</style></head><body>
<header><nav class="nav" aria-label="Page navigation"><a class="brand" href="./">signal y / observatory</a><div class="navlinks"><a href="#why-affine-work-is-faster">Why affine</a><a href="#model">Model</a><a href="#transfer">Fields</a>"""+('<a href="#listen-heading">Listen</a>' if SHOW_AUDIO else "")+"""<a href="#working-language">Working language</a><a href="#proofs-and-examples-by-affine-shape">Proofs</a><a href="#left-to-solve">Left to Solve</a><a href="https://github.com/signal-y-observatory/signal-y-observatory">Repository ↗</a></div></nav></header>
<main>"""+rendered+"""</main>
<footer>Companion to the <a href="https://github.com/signal-y-observatory/signal-y-observatory/blob/main/README.md">repository README</a>. README content: <code>"""+readme_blob[:12]+"""</code>.</footer>
"""+("<script>const audio=document.getElementById('discussion');document.getElementById('speed').addEventListener('change',e=>{audio.playbackRate=Number(e.target.value)});</script>" if SHOW_AUDIO else "")+"""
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
assert check.audio==int(SHOW_AUDIO)
assert "<h1 id=\"page-title\">"+PAGE_TITLE+"</h1>" in page
assert page.count("<h1")==1
assert '<figure class="affine">' not in page
out=args.preview or root/"docs"
out.mkdir(parents=True,exist_ok=True)
(out/"index.html").write_text(page,encoding="utf-8",newline="\n")
(out/".nojekyll").touch()
if args.audio:
    dest=out/AUDIO
    dest.parent.mkdir(parents=True,exist_ok=True)
    shutil.copy2(args.audio,dest)
    assert hashlib.sha256(dest.read_bytes()).digest()==hashlib.sha256(args.audio.read_bytes()).digest()
if SHOW_AUDIO:
    assert (out/AUDIO).is_file()
print("PAGE VERIFIED:",out/"index.html")
print("AUDIO:", (out/AUDIO).stat().st_size if SHOW_AUDIO else "not displayed", "; all local nav anchors resolve")

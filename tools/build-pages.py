from pathlib import Path
from html.parser import HTMLParser
from urllib.parse import quote, urlsplit
import argparse, html, re, subprocess
import markdown

# All prose and mathematical examples come from README.md.
# The generator supplies styling, navigation, resolvable links, and the Pages audio player.
REPO = "https://github.com/signal-y-observatory/signal-y-observatory"
AUDIO_SRC = "assets/How_Affine_Maps_Eliminate_Redundant_Work.mp3"
parser = argparse.ArgumentParser()
parser.add_argument("--preview", type=Path)
parser.add_argument("--check", action="store_true", help="Fail if the generated page differs from the committed HTML")
args = parser.parse_args()
root = Path(__file__).resolve().parents[1]
source = root / "README.md"
readme = source.read_text(encoding="utf-8")
title_match = re.match(r"^# ([^\n]+)", readme)
assert title_match, "README must begin with a title"
title = title_match.group(1)
# Use the affine explanation from the README for the search/link description.
description = next((p.replace("$", "") for p in readme.split("\n\n")
                    if p.startswith("An affine map has the form ")), title)
readme_blob = subprocess.check_output(["git", "hash-object", str(source)], cwd=root, text=True).strip()
paths = set(subprocess.check_output(["git", "ls-tree", "-r", "--name-only", "HEAD"], cwd=root, text=True, encoding="utf-8").splitlines())

def rewrite_link(m):
    label, target = m.group(1), m.group(2)
    parts = urlsplit(target)
    if parts.scheme or target.startswith("#"):
        return m.group(0)
    path = parts.path
    assert path in paths or any(p.startswith(path.rstrip("/") + "/") for p in paths), "Missing repository link: " + path
    dest = REPO + "/blob/main/" + quote(path, safe="/")
    if parts.fragment:
        dest += "#" + parts.fragment
    return "[" + label + "](" + dest + ")"

body = re.sub(r"\[([^\]\n]+)\]\(([^)\s]+)\)", rewrite_link, readme)
body = body.replace("<details>", '<details markdown="1">')
# The one repository self-link is unnecessary in the page it points to.
body = re.sub(r"(?m)^\[Enter\.\]\(https://signal-y-observatory\.github\.io/signal-y-observatory/\)\s*\n", "", body)
def math(m):
    return '<span class="math">' + html.escape(m.group(1).replace("\\to", "→").replace("-", "−")) + "</span>"
body = re.sub(r"\$([^$\n]+)\$", math, body)
canonical = markdown.markdown(body, extensions=["tables", "fenced_code", "toc", "md_in_html"], output_format="html5")
# Style the original heading and first paragraph, never substitute their words.
hero = re.match(r"(<h1[^>]*>.*?</h1>)\s*(<p>.*?</p>)", canonical, re.S)
assert hero, "README header must include an introductory paragraph"
heading, lead = hero.groups()
heading_id = re.search(r'id="([^"]+)"', heading).group(1)
audio_player = ('<audio class="hero-audio" controls preload="metadata" src="' + AUDIO_SRC
                + '" aria-label="How affine maps eliminate redundant work"></audio>')
rendered = ('<section class="hero" aria-labelledby="' + heading_id + '">' + heading + "\n"
            + audio_player + "\n" + lead.replace("<p>", '<p class="lead">', 1)
            + "</section>" + canonical[hero.end():])

class Check(HTMLParser):
    def __init__(self):
        super().__init__()
        self.ids = set()
        self.fragments = []
        self.text = []
        self.structure = []
        self.h1 = 0
        self.audio = 0
        self.audio_sources = []
    def handle_starttag(self, tag, attrs):
        a = dict(attrs)
        # Ordered content-bearing elements and links must match too.
        if tag in {"h1", "h2", "h3", "h4", "table", "thead", "tbody", "tr", "th", "td", "details", "summary", "a", "ul", "ol", "li", "p", "pre", "code"}:
            self.structure.append((tag, a.get("href"), a.get("name"), a.get("id")))
        if "id" in a:
            assert a["id"] not in self.ids, "Duplicate id: " + a["id"]
            self.ids.add(a["id"])
        if "name" in a:
            self.ids.add(a["name"])
        if tag == "a" and a.get("href", "").startswith("#"):
            self.fragments.append(a["href"][1:])
        if tag == "h1":
            self.h1 += 1
        if tag == "audio":
            self.audio += 1
            assert "controls" in a and a.get("preload") == "metadata", "Invalid audio controls"
            self.audio_sources.append(a.get("src"))
    def handle_data(self, data):
        self.text.append(data)

# A presentation wrapper and the media control may change layout, never the article text or ordered elements.
source_check = Check()
source_check.feed(canonical)
rendered_check = Check()
rendered_check.feed(rendered)
assert " ".join("".join(source_check.text).split()) == " ".join("".join(rendered_check.text).split()), "README/Page content divergence"
assert source_check.structure == rendered_check.structure, "README/Page ordered headings, tables, or links differ"
# Navigation is derived from the canonical article, not a separate outline.
short_labels = {
    "example": "Example",
    "why-affine-work-is-faster": "Why affine",
    "one-operation-many-problems": "Examples",
    "fields-of-application": "Fields",
    "how-the-work-moves": "Workflow",
    "working-language": "Working language",
    "proofs-and-examples-by-affine-shape": "Proofs",
    "left-to-solve": "Left to Solve",
}
nav_links = "".join(
    '<a href="#' + html.escape(anchor) + '">' + html.escape(short_labels.get(anchor, html.unescape(re.sub(r"<[^>]+>", "", label)))) + '</a>'
    for anchor, label in re.findall(r'<h2 id="([^"]+)">(.*?)</h2>', canonical, re.S)
)
assert nav_links, "No README section navigation"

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
.hero-audio{display:block;width:min(100%,540px);height:54px;margin:0 auto 25px;color-scheme:dark}
.hero .lead{font-size:clamp(1rem,2.2vw,1.25rem);color:var(--accent);margin-bottom:7px;text-wrap:balance}
.hero-description{max-width:710px;margin:auto;color:var(--muted);text-wrap:pretty}
main>h2{counter-increment:section;margin:44px 0 19px;padding:22px 0 0;border-top:1px solid var(--line);font-size:clamp(1.4rem,3vw,1.86rem);letter-spacing:-.05em;display:flex;align-items:baseline;gap:15px;scroll-margin-top:20px}
main>h2:before{content:counter(section,decimal-leading-zero);font-size:11px;letter-spacing:.07em;color:var(--muted);font-weight:400}
h3{font-size:1.04rem;margin:25px 0 10px;letter-spacing:-.035em}p{margin:0 0 17px}strong{font-weight:650;color:var(--accent)}
ul{padding-left:1.5em}li{margin:.45em 0}li::marker{color:var(--muted)}.math{font:600 1em var(--mono);color:var(--accent);white-space:nowrap}

details{border:1px solid var(--line);padding:17px;margin:18px 0;background:none}summary{cursor:pointer;font-weight:650;color:var(--accent)}details[open] summary{margin-bottom:13px}details p:last-child{margin-bottom:0}
table{width:100%;border-collapse:collapse;table-layout:fixed;margin:16px 0;font-size:14px}th,td{border-bottom:1px solid var(--line);padding:14px 11px;text-align:left;vertical-align:top;overflow-wrap:anywhere}th{font-size:11px;text-transform:uppercase;letter-spacing:.08em;color:var(--muted);font-weight:600}th:first-child{width:42%}td:first-child a{text-decoration:none}td:first-child a:after{content:" ↗";font-size:11px;color:var(--muted)}
pre{overflow:auto;background:var(--paper);border:1px solid var(--line);padding:16px;line-height:1.5}code,pre{font-family:var(--mono);font-size:.92em;color:var(--accent)}code{overflow-wrap:anywhere}pre code{overflow-wrap:normal}
footer{border-top:1px solid var(--line);padding-top:24px;padding-bottom:32px;font-size:12px;color:var(--muted);overflow-wrap:anywhere}
@media(max-width:720px){body{font-size:14px;line-height:1.7}.nav{padding:16px 18px;gap:8px}.navlinks{width:100%;gap:6px 15px}.brand{font-size:11px}main,footer{padding-inline:18px}main{padding-top:36px;padding-bottom:48px}.hero{margin-bottom:26px}h1{font-size:clamp(2rem,8vw,3.15rem);letter-spacing:-.065em}main>h2{margin:34px 0 16px;padding-top:16px;gap:10px}th,td{font-size:12px;padding:10px 7px}.math{white-space:normal}}
@media(prefers-reduced-motion:reduce){*{scroll-behavior:auto}}
"""
page = """<!doctype html>
<html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1">
<title>""" + html.escape(title) + """ | Signal Y</title>
<meta name="description" content=""" + '"' + html.escape(description, quote=True) + '"' + """>
<style>""" + style + """</style></head><body>
<header><nav class="nav" aria-label="Page navigation"><a class="brand" href="./">signal y / observatory</a><div class="navlinks">""" + nav_links + """<a href="https://github.com/signal-y-observatory/signal-y-observatory">Repository ↗</a></div></nav></header>
<main>""" + rendered + """</main>
<footer>Companion to the <a href="https://github.com/signal-y-observatory/signal-y-observatory/blob/main/README.md">repository README</a>. README content: <code>""" + readme_blob[:12] + """</code>.</footer>
</body></html>"""
check = Check()
check.feed(page)
assert all(f in check.ids for f in check.fragments), set(check.fragments) - check.ids
assert check.h1 == 1
assert check.audio == 1 and check.audio_sources == [AUDIO_SRC], "Expected the one designated audio player"
out = args.preview or root / "docs"
if args.check:
    assert (out / "index.html").read_bytes() == page.encode("utf-8"), "Pages is stale: regenerate from README.md"
    assert (out / ".nojekyll").is_file(), "Missing Pages .nojekyll"
else:
    out.mkdir(parents=True, exist_ok=True)
    (out / "index.html").write_text(page, encoding="utf-8", newline="\n")
    (out / ".nojekyll").touch()
print("PAGE VERIFIED:", out / "index.html")
print("README content parity verified; all local navigation anchors resolve")

from pathlib import Path
from html.parser import HTMLParser
from urllib.parse import quote, urlsplit
import argparse, html, re, subprocess, posixpath
import markdown

# All prose and mathematical examples come from README.md.
# The generator supplies compact presentation and links; pending obligations have their own Markdown source.
REPO = "https://github.com/signal-y-observatory/signal-y-observatory"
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

def rewrite_link(m, base="."):
    label, target = m.group(1), m.group(2)
    parts = urlsplit(target)
    if parts.scheme or target.startswith("#"):
        return m.group(0)
    path = posixpath.normpath(posixpath.join(base, parts.path))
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
# Nest long arguments in native disclosures, preserving their original HTML,
# headings, exact math and links. The core remains visible without interaction.
def nest(label, content):
    return ('<details class="reference" data-page-wrapper><summary data-page-label>'
            + html.escape(label) + '</summary>\n' + content
            + '</details><!-- /page-wrapper -->\n')

rest = canonical[hero.end():]
parts = re.split(r'(?=<h2 id="[^"]+">)', rest)
introduction = parts[0]
intro = re.match(r"\s*<p>.*?</p>", introduction, re.S)
assert intro, "Missing core introduction"
assert len(parts) > 2, "Expected original article sections"
core = ('<section class="hero" aria-labelledby="' + heading_id + '">' + heading + "\n"
        + lead.replace("<p>", '<p class="lead">', 1) + "</section>" + introduction[:intro.end()]
        + nest("How the method transfers and verifies", introduction[intro.end():]))
references = []
for part in parts[1:]:
    match = re.match(r'<h2 id="([^"]+)">(.*?)</h2>', part, re.S)
    assert match, "Missing original section heading"
    anchor, label = match.groups()
    label = html.unescape(re.sub(r"<[^>]+>", "", label))
    if anchor == "example":
        prefix = re.match(r'<h2[^>]*>.*?</h2>\s*<p>.*?</p>\s*<p>.*?</p>', part, re.S)
        assert prefix, "Missing core example"
        core += part[:prefix.end()] + nest("Why original scope matters", part[prefix.end():])
    elif anchor == "why-affine-work-is-faster":
        # Retain the speed rationale and affine-map identity; nest the longer worked comparisons.
        prefix = re.match(r'<h2[^>]*>.*?</h2>\s*<p>.*?</p>\s*<p>.*?</p>', part, re.S)
        assert prefix, "The core affine explanation must remain visible"
        core += part[:prefix.end()]
        references.append(nest("Worked speed comparisons", part[prefix.end():]))
    else:
        references.append(nest(label, part))
assert references, "No nested reference material"
reference_html = "".join(references)
rendered = core + reference_html
# Pending proofs are a project ledger rather than README prose. Keep this
# separate so users can update the exact outstanding obligation independently.
pending_source = root / "reports" / "left-to-solve" / "PENDING.md"
pending_markdown = pending_source.read_text(encoding="utf-8")
pending_markup = re.sub(r"\[([^\]\n]+)\]\(([^)\s]+)\)",
                        lambda m: rewrite_link(m, "reports/left-to-solve"), pending_markdown)
pending_markup = pending_markup.replace("<details>", '<details markdown="1">')
pending = markdown.markdown(pending_markup, extensions=["tables", "toc", "md_in_html"], output_format="html5")
assert pending.startswith('<h2 id="pending-proofs">'), "Missing pending proofs heading"

# The midpoint audit is the single source for both GitHub and Pages.
# Render both records from their repository Markdown, not copied summaries.
def midpoint_record(path):
    raw = (root / path).read_text(encoding="utf-8")
    directory = posixpath.dirname(path)
    raw = re.sub(r"^# ", "## ", raw, count=1)
    raw = re.sub(r"\[([^\]\n]+)\]\(([^)\s]+)\)", lambda m: rewrite_link(m, directory), raw)
    raw = raw.replace("<details>", '<details markdown="1">')
    return markdown.markdown(raw, extensions=["tables", "fenced_code", "toc", "md_in_html"], output_format="html5")

midpoint_overview = midpoint_record("proofs/MIDPOINTS.md")
midpoint_grand = midpoint_record("reports/left-to-solve/grand-challenges/MIDPOINTS.md")
assert midpoint_grand.count("<details>") + midpoint_grand.count('<details markdown="1">') == 6, "Expected six Grand Challenge groups"
assert len(re.findall(r'<strong><a href="https://github.com/signal-y-observatory/signal-y-observatory/blob/main/reports/left-to-solve/problems/', midpoint_grand)) == 50, "Expected all 50 original problems"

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

# The canonical README must still be present verbatim, once and in its original order.
# Strip only presentation-only disclosure labels; actual README details are untouched.
parity_markup = re.sub(r'<details class="reference" data-page-wrapper><summary data-page-label>.*?</summary>\n',
                       "", rendered, flags=re.S)
parity_markup = parity_markup.replace('</details><!-- /page-wrapper -->\n', "")
source_check = Check()
source_check.feed(canonical)
rendered_check = Check()
rendered_check.feed(parity_markup)
assert " ".join("".join(source_check.text).split()) == " ".join("".join(rendered_check.text).split()), "README/Page content divergence"
assert source_check.structure == rendered_check.structure, "README/Page ordered headings, tables, or links differ"
nav_links = ('<a href="#' + heading_id + '">Core</a>'
             '<a href="#pending-proofs">Pending proofs</a>'
             '<a href="#midpoint-audit">Midpoint audit</a>'
             '<a href="#research">Research</a>')

style="""
:root{color-scheme:dark;--bg:#151515;--fg:#d5d5d2;--bright:#f4f3ef;--muted:#b0b0ad;--line:#3b3b3b;--mono:ui-monospace,"Cascadia Code",Consolas,monospace}
*{box-sizing:border-box}
body{margin:0;background:var(--bg);color:var(--fg);font:16px/1.72 system-ui,-apple-system,BlinkMacSystemFont,"Segoe UI",sans-serif}
a{color:var(--bright);text-underline-offset:.2em;text-decoration-thickness:1px}a:hover{color:white}a:focus-visible,summary:focus-visible{outline:2px solid var(--bright);outline-offset:4px}
header,main,footer{max-width:780px;margin:auto;padding-inline:26px}
header{padding-top:28px}
.nav{display:flex;justify-content:space-between;gap:14px;align-items:baseline;flex-wrap:wrap;font:12px/1.6 var(--mono)}
.brand{font-weight:700;text-decoration:none;color:var(--bright)}
.navlinks{display:flex;flex-wrap:wrap;gap:8px 16px}
.navlinks a{color:var(--muted);text-decoration:none}
main{padding-top:60px;padding-bottom:48px}
.hero{margin-bottom:24px}
.hero h1{text-align:center}
.hero-audio{max-width:480px;margin:0 auto 20px;text-align:center}.hero-audio audio{display:block;width:100%;max-width:100%}
h1,h2,h3,strong{color:var(--bright)}
h1{font-size:clamp(2.1rem,5vw,3.25rem);font-weight:650;letter-spacing:-.055em;line-height:1.1;margin:0 0 22px;text-wrap:balance}
.lead{font-size:1.2rem;margin:0}
h2{font-size:1.35rem;font-weight:650;letter-spacing:-.025em;margin:40px 0 12px;line-height:1.3;scroll-margin-top:22px}
h3{font-size:1.02rem;font-weight:650;margin:24px 0 10px}
p{margin:0 0 16px}
.math,code,pre{font-family:var(--mono);color:var(--bright)}
.math{font-weight:550;overflow-wrap:anywhere}
ul,ol{padding-left:1.25rem}li{margin:.35em 0}
details{border-bottom:1px solid var(--line);padding:14px 0;margin:0}
summary{cursor:pointer;color:var(--bright);font-weight:600;line-height:1.5}
details[open]>summary{margin-bottom:14px}
details[open] details{margin-left:.9rem}
.reference h2{font-size:1.18rem;margin:20px 0 10px}
#pending-ledger summary{font-size:.91rem;font-weight:550}
#pending-ledger summary .group{font-weight:700;color:var(--bright)}
#pending-proofs,#research{border-top:1px solid var(--line);padding-top:22px}
#pending-ledger>p:first-of-type{color:var(--muted)}
table{width:100%;border-collapse:collapse;table-layout:fixed;font-size:.88rem;margin:16px 0}
th,td{border-bottom:1px solid var(--line);padding:10px 8px;text-align:left;vertical-align:top;overflow-wrap:anywhere}
th{color:var(--muted);font-weight:600}pre{overflow:auto;padding:14px;background:#1e1e1e;line-height:1.5}
footer{border-top:1px solid var(--line);padding-top:18px;padding-bottom:30px;color:var(--muted);font:12px/1.6 var(--mono)}
footer a{color:var(--muted)}
@media(max-width:620px){header,main,footer{padding-inline:20px}header{padding-top:18px}main{padding-top:38px}body{font-size:15px}.nav{gap:8px}.navlinks{width:100%;gap:10px 15px}h1{font-size:clamp(2rem,9vw,2.8rem)}h2{margin-top:32px}td,th{font-size:.78rem;padding:8px 5px}details[open] details{margin-left:.4rem}}
@media(prefers-reduced-motion:reduce){*{scroll-behavior:auto}}
"""
core = core.replace("</h1>\n", "</h1>\n" + '<div class="hero-audio"><audio controls preload="metadata" src="assets/how-the-affine-mapper-unifies-mathematics.mp3" aria-label="How the Affine Mapper Unifies Mathematics"></audio></div>' + "\n", 1)
page = """<!doctype html>
<html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1">
<title>""" + html.escape(title) + """</title>
<meta name="description" content=""" + '"' + html.escape(description, quote=True) + '"' + """>
<style>""" + style + """</style></head><body>
<header><nav class="nav" aria-label="Page navigation"><a class="brand" href="./">signal y / observatory</a><div class="navlinks">""" + nav_links + """<a href="https://github.com/signal-y-observatory/signal-y-observatory">Repository ↗</a></div></nav></header>
<main>""" + core + """<section id="pending-ledger">""" + pending + midpoint_grand + """</section>
<section id="midpoint-audit">""" + nest("Repository-wide midpoint audit · 793 source paths", midpoint_overview) + """</section>
<section aria-labelledby="research"><h2 id="research">Research and reference</h2>""" + reference_html + """</section></main>
<footer><a href="https://github.com/signal-y-observatory/signal-y-observatory/blob/main/README.md">Repository README</a> · <a href="https://github.com/signal-y-observatory/signal-y-observatory/blob/main/reports/left-to-solve/PENDING.md">Pending ledger</a><!-- README content: """ + readme_blob[:12] + """ --></footer>
</body></html>"""
check = Check()
check.feed(page)
assert all(f in check.ids for f in check.fragments), set(check.fragments) - check.ids
assert check.h1 == 1
assert "midpoint-audit" in check.ids and "grand-challenges-by-midpoint" in check.ids
assert check.audio == 1 and check.audio_sources == ['assets/how-the-affine-mapper-unifies-mathematics.mp3'], "Expected the new recording"
out = args.preview or root / "docs"
if args.check:
    assert (out / "index.html").read_bytes() == page.encode("utf-8"), "Pages is stale: regenerate from README.md"
    assert (out / ".nojekyll").is_file(), "Missing Pages .nojekyll"
else:
    out.mkdir(parents=True, exist_ok=True)
    (out / "index.html").write_text(page, encoding="utf-8", newline="\n")
    (out / ".nojekyll").touch()
print("PAGE VERIFIED:", out / "index.html")
print("README content parity verified; research nested; pending ledger and midpoint records rendered; audio player verified; all local anchors resolve")

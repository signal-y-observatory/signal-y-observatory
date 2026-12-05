#!/usr/bin/env python3
"""Render the repository's monochrome gradient badges deterministically."""
import argparse
import json
from pathlib import Path
from xml.sax.saxutils import escape

ROOT=Path(__file__).resolve().parents[2]
DIR=ROOT/"assets"/"badges"

def svg(label,value):
    lhs=max(37,round(14+5.9*len(label)))
    rhs=max(32,round(14+5.9*len(value)))
    w=lhs+rhs
    def mix(left,right,t):
        c=round(left+(right-left)*t)
        return f"#{c:02x}{c:02x}{c:02x}"
    strips=[]
    for off in range(rhs-2):
        t=off/max(1,rhs-3)
        rgb=mix(94,12,t**0.67)
        glint=mix(212,13,t**0.54)
        strips.append(f'<rect x="{lhs+off}" y="1" width="2" height="20" fill="{rgb}"/>')
        strips.append(f'<rect x="{lhs+off}" y="1" width="2" height="1" fill="{glint}"/>')
    ramp="".join(strips)
    return f'''<svg xmlns="http://www.w3.org/2000/svg" width="{w}" height="22" viewBox="0 0 {w} 22" role="img" aria-label="{escape(label)}: {escape(value)}">
<title>{escape(label)}: {escape(value)}</title>
<rect width="{w}" height="22" rx="2.5" fill="#080808"/>
{ramp}
<path d="M{lhs} 4v14" stroke="#777" stroke-opacity=".55"/>
<rect x=".5" y=".5" width="{w-1}" height="21" rx="2" fill="none" stroke="#777" stroke-opacity=".40"/>
<g fill="#fafafa" font-family="DejaVu Sans,Verdana,Arial,sans-serif" font-size="10.5" text-anchor="middle">
<text x="{lhs/2}" y="14.7" text-anchor="middle" font-family="DejaVu Sans" font-size="10.5" fill="#fafafa">{escape(label)}</text>
<text x="{lhs+rhs/2}" y="14.7" text-anchor="middle" font-family="DejaVu Sans" font-size="10.5" fill="#fafafa">{escape(value)}</text>
</g>
</svg>
'''

def main():
    q=argparse.ArgumentParser(description=__doc__)
    q.add_argument("--check",action="store_true")
    a=q.parse_args()
    values=json.loads((DIR/"labels.json").read_text(encoding="utf-8"))
    for key,(label,val) in values.items():
        f=DIR/(key+".svg")
        b=svg(label,val).encode("utf-8")
        if a.check:
            if f.read_bytes()!=b: q.error(f"Regenerate {f.name}")
        else: f.write_bytes(b)
    print(f"{len(values)} gradient badges {'verified' if a.check else 'written'}.")
if __name__=="__main__": main()

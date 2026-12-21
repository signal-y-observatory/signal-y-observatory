"""Create editable per-entry READMEs from the frozen queue without overwriting edits."""
import csv,gzip,hashlib,io,json,os,posixpath,re,sys,unicodedata
from collections import Counter,defaultdict
from pathlib import Path
from urllib.parse import quote,urlsplit

queue,audit,out = map(Path,sys.argv[1:])
BATCH=2000
COUNT=49602
PAGESIZE=160

def csvrows(path,op=open):
    with op(path,'rt',encoding='utf-8-sig',newline='') as f:return list(csv.DictReader(f))

def digest(path):
    with path.open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()

def show(s):
    s=' '.join((s or '').replace('\u202e','').split())
    return ''.join(('\\'+c if c in '\\\x60*_[]<>|' else c) for c in s)

def safe_link(url):
    url=(url or '').strip()
    p=urlsplit(url)
    if p.scheme not in ('http','https') or not p.hostname or p.username or p.password:
        return ''
    return quote(url,safe=':/?#[]@!$&\'()*+,;=%~.-_').replace('(','%28').replace(')','%29')

def rel_link(path,here):
    return posixpath.relpath(path,posixpath.dirname(here))

def addlink(lines, label, url):
    u=safe_link(url)
    if u:lines.append(f'- [{label}]({u})')

def key(url):
    u=urlsplit(url)
    if u.scheme!='https' or u.hostname!='lefttosolve.com' or not u.path.startswith('/p/'):
        raise ValueError('Unexpected source identity')
    return u.path.split('/p/',1)[1]

def slug(title):
    normalized=unicodedata.normalize('NFKD',title).encode('ascii','ignore').decode().casefold()
    return (re.sub(r'[^a-z0-9]+','-',normalized).strip('-')[:48].strip('-') or 'question')

def card_path(r):
    title=r['problem']
    stop=slug(title)
    letter=stop[0]
    letter=letter if 'a'<=letter<='z' else '0-9'
    sh=hashlib.sha256(r['catalogue'].encode()).hexdigest()
    return f'entries/{letter}/{sh[0]}/{stop}--{sh[:12]}/README.md', letter

def write(path,text,keep=False):
    path.parent.mkdir(parents=True,exist_ok=True)
    with path.open('x' if keep else 'w',encoding='utf-8',newline='\n') as f:f.write(text)

def sheet(s):
    s=s or ''
    return "'"+s if s.lstrip().startswith(('=','+','-','@')) else s

queue_rows=csvrows(queue)
records=csvrows(audit,gzip.open)
assert len(queue_rows)==len(records)==COUNT
expected={r['url']:r for r in queue_rows}
byurl={r['catalogue']:r for r in records}
assert len(expected)==len(byurl)==COUNT and set(expected)==set(byurl)
assert all(expected[url]['lane']==r['work'] for url,r in byurl.items())
assert sum(r['audit_state']=='compared_original_statement' for r in records)>0

# Source listings may share an original question; their proof states stay
# separate until the Lean statement correspondence has been established.
duplicate={
  'wp-big-line-big-clique-conjecture':'opg-big-line-or-big-clique-in-planar-point-sets',
  'wp-voronoi-diagram':'wp-in-parallelohedron',
}
root_docs={
  'Erdos723.erdos_723':'erdos-723/README.md',
  'Erdos723.erdos_723.variants.leq_11':'erdos-723/README.md',
  'Erdos724.erdos_724':'erdos-724/README.md',
}
work_names={
 'research_proof':'Original research question; no accepted resolution recorded.',
 'known_result_lean':'Known result; a Lean formalization is still needed.',
 'statement_first':'A checked Lean statement has not been located for this intake lane.',
 'accepted_needs_source_review':'A Lean proof was accepted; its match to the original still needs review.',
 'statement_correction':'The checked statement did not match the original question.',
 'pending_submission':'A submission is pending; it is not a checked proof.',
 'proof_record_needs_review_match':'There is a proof flag without a matching review outcome.',
 'warmup':'Warm-up; not new research.',
}
scope_pattern=re.compile(r'\b(?:cryptanaly\w*|discrete logarithm|factor(?:ing|ization) rsa|ecdlp|attack on aes|malware|weapon(?:ize|ization)|synthesis screening)\b',re.I)
state_names={
 'compared_original_statement': 'Reviewed against the original statement.',
 'typed_clue_not_compared': 'A formal clue is present, but the original statement has not been compared.',
 'lean_located_shape_not_compared': 'Lean source located; a shape has not been established.',
 'pinned_lean_shape_not_compared': 'Pinned Lean source located; a shape has not been established.',
 'statement_located_not_reviewed':'Statement located; placement has not been reviewed.',
 'original_text_available_not_compared':'Original text located; a shape has not been established.',
 'original_source_link_not_compared':'Original link located; statement and shape need checking.',
 'statement_source_missing':'The statement was not located in the current source snapshots.',
}
shape_names={
 'finite_incidence_and_recovery':'Finite incidence and pairwise recovery',
 'affine_flats_in_sumsets':'Affine flats in sumsets',
 'finite_affine_configurations':'Finite affine configurations',
 'mixed_affine_and_metric':'Affine configurations with metric constraints',
 'affine_change_of_coordinates':'Affine changes of coordinates',
 'planar_incidence_and_visibility':'Planar incidence and visibility',
 'affine_faces_and_subdivisions':'Affine faces and subdivisions',
 'affine_projection_fibers':'Affine projection fibers',
 'affine_sections_of_fixed_carrier':'Affine sections of a fixed carrier',
}
records.sort(key=lambda r:(unicodedata.normalize('NFKD',r['problem']).casefold(),r['catalogue']))
route={}
bykey={}
for r in records:
    kid=key(r['catalogue'])
    route[r['catalogue']]=card_path(r)
    bykey[kid]=r['catalogue']
assert len(set(p for p,_ in route.values()))==COUNT

def content(r, path):
    url=r['catalogue']; k=key(url); src=expected[url]
    same=duplicate.get(k)
    lines=[f"# {show(r['problem']) or 'Untitled catalog question'}",'','## Original question','']
    addlink(lines,'Original source',r['source_original'])
    addlink(lines,'Catalog statement and evidence',url)
    addlink(lines,'Pinned Lean statement',r['lean_source'])
    if not r['source_original']:
        lines.append('- Original source is not linked separately in this snapshot.')
    if same and same in bykey:
        other=rel_link(route[bykey[same]][0],path)
        lines += ['',f'Same original question as [this record]({other}). Keep this source’s Lean statement and proof status separate until the encodings are matched.']
    else:
        dependents=[alias for alias,target in duplicate.items() if target==k and alias in bykey]
        for alias in dependents:
            other=rel_link(route[bykey[alias]][0],path)
            lines += ['',f'[Related listing of this original question]({other}).']
    parent=src.get('candidate_parent') or ''
    if parent in bykey and parent != k:
        lines += ['',f"[Possible parent in the working intake]({rel_link(route[bykey[parent]][0],path)}). The catalog marks a part or variant; the reduction still needs its own evidence."]
    lines += ['','## Affine shape','',state_names.get(r['audit_state'],'Placement has not been reviewed.')]
    if r['audit_state']=='compared_original_statement' and r['shape']:
        lines.append(f"**Shape:** {show(shape_names.get(r['shape'],r['shape'].replace('_',' ')))}.")
    elif r['audit_state']=='typed_clue_not_compared' and r['evidence_symbols']:
        symbols=show(r['evidence_symbols'])
        lines.append(f"**Statement clue, not a classification:** {symbols}.")
    else:
        lines.append('No reviewed move or invariant recorded yet.')
    docs=r.get('existing_docs') or root_docs.get(k,'')
    if docs and '..' not in Path(docs).parts:
        lines += ['',f"[Existing shape notes or Lean work]({rel_link('../'+docs,path)})."]
    lines += ['','## Current checkpoint','',work_names.get(r['work'],'Keep this entry in its existing review lane.')]
    if docs and k in root_docs and root_docs[k]!=docs:
        lines += ['',f"[Existing problem proof map]({rel_link('../'+root_docs[k],path)})."]
    if scope_pattern.search(r['problem']):
        nxt='This is a source record only. Further work requires a scope review.'
    elif same and same in bykey:
        nxt='Continue from the linked original question. Keep any differences in the Lean statement visible here.'
    elif r['audit_state']=='compared_original_statement':
        nxt='Resume from the existing notes. Record the next supported connection or the exact missing condition here.'
    elif r['audit_state']=='statement_source_missing':
        nxt='Locate the original statement first. Leave the affine placement open.'
    else:
        nxt='Compare the original statement. Record what moves, what stays fixed, and the exact result being asked for.'
    lines += ['','## Next checkpoint','',nxt,'']
    return '\n'.join(lines)

out.mkdir(parents=True,exist_ok=True)
present=set(); counts=Counter(); byletter=defaultdict(list)
batches=[]
for start in range(0,COUNT,BATCH):
    sub=records[start:start+BATCH]
    ncreate=0; nold=0
    for r in sub:
        path,letter=route[r['catalogue']]
        p=out/path; proposed=content(r,path)
        if p.exists():
            nold+=1
        else:
            write(p,proposed,keep=True);ncreate+=1
        got=p.read_text(encoding='utf-8')
        # Confirm the source identity remains visible, even in a hand-edited card.
        assert f"]({safe_link(r['catalogue'])})" in got, path
        # Each fresh file must exactly match this entry's rendered data.
        if got==proposed:counts['matches_initial_record']+=1
        else:counts['retained_edit']+=1
        present.add(path)
        byletter[letter].append((r['problem'],path))
    b=dict(number=len(batches)+1,entries=len(sub),added=ncreate,retained=nold)
    batches.append(b);print(json.dumps(b),flush=True)
assert len(present)==COUNT and sum(b['entries'] for b in batches)==COUNT

csvpath=out/'paths.csv.gz'
with csvpath.open('wb') as f,gzip.GzipFile(fileobj=f,mode='wb',mtime=0) as g,io.TextIOWrapper(g,encoding='utf-8-sig',newline='') as h:
    w=csv.writer(h);w.writerow(['question','readme','audit_state','catalogue_source'])
    for r in records:w.writerow([sheet(r['problem']),route[r['catalogue']][0],r['audit_state'],r['catalogue']])
roundtrip=csvrows(csvpath,gzip.open)
assert {r['readme'] for r in roundtrip}==present and len(roundtrip)==COUNT

parts=['# Problem READMEs','','One editable README per entry in the frozen 49,602-entry intake. A README is a place to continue the audit, not evidence that the shape was reviewed or the problem solved.','',
       'Start with [the problem map](../PROBLEMS.md) for reviewed relationships, or [the searchable path index](paths.csv.gz) for the whole list. Related listings link back to one original question while retaining their distinct statement evidence.','',
       '**To continue:** open that problem’s README, add the evidence to its checkpoint, and name what comes next. The generator does not overwrite it.','',
       '## Browse by title','']
page_count=0
for letter,entries in sorted(byletter.items()):
    links=[]
    for p,start in enumerate(range(0,len(entries),PAGESIZE),1):
        block=entries[start:start+PAGESIZE]; idx=f'index/{letter}-{p:03d}.md'
        links.append(f'[{p}]({idx})')
        page=[f'# {letter.upper()} · page {p}','','[Back to all titles](../README.md)','']
        for title,path in block:
            assert path in present
            page.append(f'- [{show(title) or "Untitled question"}]({rel_link(path,idx)})')
        write(out/idx,'\n'.join(page)+'\n');page_count+=1
    parts.append(f"- **{letter.upper()}** ({len(entries):,}): "+' · '.join(links))
parts += ['', '[Generation and verification record](scaffold-check.json).','']
write(out/'README.md','\n'.join(parts))
manifest={
 'frozen_entries':COUNT,'readmes_verified':len(present),'index_pages':page_count,
 'generated_in_batches':len(batches),'batch_size':BATCH,'batches':batches,
 'reviewed_shapes_in_seed':sum(r['audit_state']=='compared_original_statement' for r in records),
 'same_original_crosslinks':sum(a in bykey and b in bykey for a,b in duplicate.items()),
 'input_queue_sha256':digest(queue),'input_audit_sha256':digest(audit),'path_index_sha256':digest(csvpath),
 'retained_readme_edits':counts['retained_edit'],
}
write(out/'scaffold-check.json',json.dumps(manifest,indent=2)+'\n')
print('VERIFIED '+json.dumps({k:v for k,v in manifest.items() if k!='batches'}),flush=True)

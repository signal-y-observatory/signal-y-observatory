"""Initial affine map of the frozen catalog. Does not run or prove statements."""
import csv,gzip,hashlib,json,re,subprocess,sys
from collections import Counter,defaultdict
from pathlib import Path
from urllib.parse import quote
root, src, out = (Path(x) for x in sys.argv[1:])
out.mkdir(parents=True,exist_ok=True)
pin = subprocess.check_output(['git','-C',str(src),'rev-parse','HEAD'],text=True).strip()
assert pin == '9097e2f90e66d2f6244209cb1c07f7120d17ec53'
manifest=json.loads((root/'snapshot.json').read_text(encoding='utf-8'))
input_csv=root/'remaining-by-affine.csv'
assert hashlib.sha256(input_csv.read_bytes()).hexdigest()==manifest['hashes'][input_csv.name]
with input_csv.open(encoding='utf-8-sig',newline='') as f: rows=list(csv.DictReader(f))
assert len(rows)==49602 and len({r['id'] for r in rows})==49602

# Exact tokens from formal proposition headers; this is not a title/abstract search.
# A witness here proves a construction occurs in a statement, not that the goal
# is invariant under that construction or that the proof transports.
signatures = {
    'affine_change_of_coordinates': {'AffineEquiv','affineEquiv','AffineHomeomorph'},
    'affine_transport_or_projection': {'AffineMap','affineMap','AffineIsometry','AffineIsometryEquiv'},
    'affine_flat_span_or_dependence': {'AffineSubspace','affineSpan','affineIndependent','AffineIndependent','affineCombination','Collinear','Coplanar','lineThrough'},
    'fixed_displacement_or_translation': {'VSub','VAdd','vsub','vadd','translate','translation','-ᵥ','+ᵥ'},
    'linear_subspace_or_map': {'LinearMap','LinearEquiv','Submodule','Subspace','ContinuousLinearMap','ContinuousLinearEquiv','LinearIsometry','LinearIsometryEquiv'},
    'finite_incidence_and_recovery': {'ProjectivePlane','AffinePlane','IsOrthogonal','LatinSquare','maxMOLS','IsCapSet','IsGeneral','Midpoint'},
}
by_token={tok:key for key,vals in signatures.items() for tok in vals}

# Pinned, individually compared originals from the existing map. A named
# special case remains linked to, not merged with, its parent theorem.
reviewed={}
def group(name, relation, note, *ids):
    for pid in ids: reviewed[pid]=(name,relation,note)
group('finite_incidence_and_recovery','finite_incidence/full_plane','finite-incidence/README.md',
      'Erdos723.erdos_723','Erdos723.erdos_723.variants.leq_11','Erdos723.erdos_723.variants.eq_12',
      'Erdos723.erdos_723.variants.bruck_ryser','Erdos723.erdos_723.variants.prime_power_is_projplane_order')
group('finite_incidence_and_recovery','finite_incidence/guaranteed_family','finite-incidence/README.md',
      'Erdos724.erdos_724',*[f'Erdos724.erdos_724.variants.{s}' for s in
          ('beth','bose_parker_shrikhande','chowla_erdos_straus','wilson')])
group('finite_incidence_and_recovery','finite_incidence/three_squares','finite-incidence/README.md','aist-three-mols-order-10')
group('finite_affine_configurations','cap_set/size','finite-affine-configurations/README.md','wp-cap-set','aist-cap-set-dimension-8')
group('finite_affine_configurations','cap_set/spectrum','finite-affine-configurations/README.md','mo-201269')
group('finite_affine_configurations','cap_set/point_extension','finite-affine-configurations/README.md','mo-491610')
group('finite_affine_configurations','cap_set/midpoint_triangle','finite-affine-configurations/README.md','mo-362228')
group('affine_change_of_coordinates','tiling/voronoi_original_question','PROBLEMS.md','wp-in-parallelohedron','wp-voronoi-diagram')
group('affine_change_of_coordinates','plane_sets/affine_images','PROBLEMS.md','mo-375339')

group('affine_flats_in_sumsets','binary_cosets/dense_ten_sum','affine-audit/SHAPE-NOTES.md','Green50.green_50')
group('affine_flats_in_sumsets','binary_cosets/small_complement','affine-audit/SHAPE-NOTES.md','Green52.green_52','Green52.green_52_log')
group('affine_flats_in_sumsets','binary_cosets/partition','affine-audit/SHAPE-NOTES.md','Green53.green_53')
group('finite_incidence_and_recovery','projective_plane/meeting_all_lines','affine-audit/SHAPE-NOTES.md','Erdos1159.erdos_1159')
group('mixed_affine_and_metric','circle_count','affine-audit/SHAPE-NOTES.md','Erdos506.erdos_506','Erdos506.erdos_506.variants.small_n')

def strip_comments(text):
    # Preserve offsets and newlines for exact source references.
    res=list(text); i=0; depth=0
    while i<len(text):
        if text.startswith('/-',i):
            res[i:i+2]=[' ',' ']; depth+=1;i+=2;continue
        if depth:
            if text.startswith('-/',i):
                res[i:i+2]=[' ',' '];depth-=1;i+=2;continue
            if text[i]!='\n':res[i]=' '
            i+=1;continue
        if text[i]=='"':
            j=i+1
            while j<len(text) and text[j]!='"':
                j+=2 if text[j]=='\\' else 1
            i=j+1;continue
        if text.startswith('--',i):
            j=text.find('\n',i)
            if j<0:j=len(text)
            res[i:j]=[' ']*(j-i);i=j;continue
        i+=1
    return ''.join(res)

names=r'[\w.«»₀-₉ₐ-ₜʰ-ʸ’′\']+'
declRx=re.compile(
    r'(?m)^[ \t]*(?:(?:@\[[^\n]*\][ \t]*)?'
    r'(?:(?:private|protected|public|noncomputable|local|scoped|unsafe|partial)[ \t]+)*'
    r'(?P<decl>theorem|lemma|def|abbrev|instance|structure|class|inductive)[ \t]+(?P<name>'+names+r')'
    r'|(?P<scope>namespace|section|end)(?:[ \t]+(?P<scope_name>'+names+r'))?'
    r'|(?P<boundary>(?:open|variable|universe|set_option|syntax|macro|notation|attribute|export|import)\b))')
tokenRx=re.compile(r"[\w₀-₉’']+|[-+]ᵥ")
bodyRx=re.compile(r':=\s*(?:by\b|fun\b|of\b|[\w⟨({\[])')
source_files=subprocess.check_output(['git','-C',str(src),'ls-files','FormalConjectures/*.lean'],encoding='utf-8').splitlines()
needs={r['id'] for r in rows}
found=defaultdict(list)

for rel in source_files:
    raw=(src/rel).read_text(encoding='utf-8')
    s=strip_comments(raw); scopes=[]; ms=list(declRx.finditer(s))
    for i,m in enumerate(ms):
        scope=m['scope']
        if scope=='namespace': scopes.append(m['scope_name'] or '')
        elif scope=='section': scopes.append('')
        elif scope=='end':
            if scopes: scopes.pop()
        elif m['decl'] in ('theorem','lemma'):
            local=m['name'].replace('«','').replace('»','')
            qname='.'.join([x.replace('«','').replace('»','') for x in scopes if x]+[local])
            if qname not in needs: continue
            end=ms[i+1].start() if i+1<len(ms) else len(s)
            # Headers ending in := by are standard theorem statements. For
            # other forms only match an assignment outside bracketed terms.
            chunk=s[m.end():end]
            pos=None; depth=0; j=0; in_string=False
            while j<len(chunk):
                c=chunk[j]
                if in_string:
                    if c=='\\': j+=2;continue
                    if c=='"':in_string=False
                elif c=='"':in_string=True
                elif c in '([{⟨': depth+=1
                elif c in ')]}⟩': depth=max(0,depth-1)
                elif not depth and chunk.startswith(':=',j) and re.match(r':=\s*by\b',chunk[j:]):
                    pos=j;break
                elif not depth and chunk.startswith(':=',j) and pos is None:
                    pos=j
                    # A later top-level := by outranks an internal let binding.
                j+=1
            if pos is None: continue
            hdr=chunk[:pos].strip()
            if not hdr.startswith((':','{','(','[')): continue
            line=s.count('\n',0,m.start())+1
            tags=defaultdict(set)
            for tok in tokenRx.findall(hdr):
                if tok in by_token:tags[by_token[tok]].add(tok)
            found[qname].append((rel,line,{k:sorted(v) for k,v in tags.items()}))

rows.sort(key=lambda r: (0 if r['id'] in reviewed else 1 if len(found.get(r['id'],[]))==1 and found[r['id']][0][2] else 2 if r['id'] in found else 3,
    reviewed[r['id']][0] if r['id'] in reviewed else ';'.join(sorted(found[r['id']][0][2])) if len(found.get(r['id'],[]))==1 else '',
    reviewed[r['id']][1] if r['id'] in reviewed else '',r['title'],r['id']))

cols=['problem','work','pass_state','initial_shape','statement_symbols','reviewed_question',
      'existing_docs','formal_statement','catalogue_source']
count=Counter(); groups=Counter(); examples=defaultdict(list); matches=0
def safe(v):
    s=(v or '').encode('utf-8','replace').decode('utf-8')
    return "'"+s if s.lstrip().startswith(('=','+','-','@')) else s
csvpath=out/'first-pass.csv.gz'
with csvpath.open('wb') as raw:
    # Fix compression timestamp so the same row assignment gives same bytes.
    with gzip.GzipFile(fileobj=raw,mode='wb',mtime=0) as gz:
        import io
        with io.TextIOWrapper(gz,encoding='utf-8-sig',newline='') as f:
            writer=csv.DictWriter(f,cols);writer.writeheader()
            for r in rows:
                pid=r['id']; path=''; located=found.get(pid,[])
                tags={}; rev=reviewed.get(pid)
                if len(located)==1:
                    matches+=1
                    rel,line,tags=located[0]
                    path='https://github.com/google-deepmind/formal-conjectures/blob/'+pin+'/'+quote(rel)+f'#L{line}'
                if rev:
                    state='compared_original_statement'; grp, relkey, doc=rev
                elif len(located)>1:
                    state='ambiguous_declaration';grp=relkey=doc=''
                elif tags:
                    state='typed_shape_anchor';grp='; '.join(sorted(tags));relkey=doc=''
                    for shape in sorted(tags):
                        if len(examples[shape])<5:
                            examples[shape].append({'problem':r['title'],'source':path,'symbols':tags[shape]})
                elif located:
                    state='statement_read_no_affine_anchor';grp=relkey=doc=''
                else:
                    state='statement_not_located_in_pinned_checkout';grp=relkey=doc=''
                count[state]+=1
                for shape in grp.split('; '):
                    if shape:groups[shape]+=1
                writer.writerow(dict(problem=safe(r['title']),work=r['lane'],pass_state=state,
                  initial_shape=grp,statement_symbols='; '.join(sorted({v for ts in tags.values() for v in ts})),
                  reviewed_question=relkey,existing_docs=doc,formal_statement=path,catalogue_source=r['url']))
assert sum(count.values())==49602
with gzip.open(csvpath,'rt',encoding='utf-8-sig',newline='') as f:
    output=list(csv.DictReader(f))
assert len(output)==49602 and len({v['catalogue_source'] for v in output})==49602
assert all(v['formal_statement'] and v['statement_symbols'] for v in output if v['pass_state']=='typed_shape_anchor')
assert all(v['existing_docs'] for v in output if v['pass_state']=='compared_original_statement')
report=dict(inventory=49602,upstream_revision=pin,input_sha256=manifest['hashes'][input_csv.name],
    output_sha256=hashlib.sha256(csvpath.read_bytes()).hexdigest(),
    scanned_formal_files=len(source_files),unique_statement_matches=matches,state_counts=dict(count),
    shape_counts_nonexclusive=dict(groups),examples=examples)
(out/'coverage.json').write_text(json.dumps(report,indent=2,ensure_ascii=True)+'\n',encoding='utf-8')
print(json.dumps({k:v for k,v in report.items() if k!='examples'}))

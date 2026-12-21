"""Join a licensed public statement snapshot to the frozen local audit."""
import csv,gzip,hashlib,io,json,re,sys
from collections import Counter,defaultdict
from pathlib import Path
from urllib.parse import quote

import duckdb

queue, first, parquet, out = [Path(a) for a in sys.argv[1:]]
out.mkdir(parents=True,exist_ok=True)
HF_REV='6a910b8454eea6d437f493e00e257c187a700517'
PIN='3211839da681b6e2eb741bb15065194e640d95f4'
HF='https://huggingface.co/datasets/Left-To-Solve/open-problems'
UP='https://github.com/lefttosolve2/open-math-agents/blob/'
FC='https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/'
def sha(path):
    with path.open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
def readcsv(path,op=open):
    with op(path,'rt',encoding='utf-8-sig',newline='') as f:return list(csv.DictReader(f))
def urlid(url):return url.split('/p/',1)[1]
rows=readcsv(queue)
previous={r['catalogue_source']:r for r in readcsv(first,gzip.open)}
assert len(rows)==len(previous)==49602
assert {r['url'] for r in rows}==set(previous)
db=duckdb.connect()
cur=db.execute('select id,lean_statement,lean_statement_file,lean_declaration,lean_file,formalized_here,informal_statement,reference_url,snapshot_commit from read_parquet(?)',[str(parquet)])
bulk={}
for rec in cur.fetchall():
    i, *_ = rec
    assert i not in bulk
    bulk[i]=rec
assert {v[-1] for v in bulk.values()}=={PIN}

# Read only proposition text. Do not execute contributed Lean, and do not use
# nearby commentary, titles or proof bodies to assign structural clues.
def strip(s):
    i=0; depth=0; out=[]
    while i<len(s):
        if s.startswith('/-',i): depth+=1;i+=2;continue
        if depth:
            if s.startswith('-/',i):depth-=1;i+=2;out.append(' ')
            else:i+=1
            continue
        if s.startswith('--',i):
            j=s.find('\n',i);i=len(s) if j<0 else j
            out.append(' ');continue
        if s[i]=='"':
            i+=1
            while i<len(s) and s[i]!='"':i+=2 if s[i]=='\\' else 1
            i+=1;out.append(' ');continue
        out.append(s[i]);i+=1
    return ''.join(out)

def header(s, full, decl):
    t=strip(s or '').strip()
    if not t and full:
        src=strip(full)
        short=(decl or 'main').split('.')[-1]
        m=re.search(r'\b(?:theorem|lemma)\s+'+re.escape(short)+r'\b',src)
        if not m and short!='main':m=re.search(r'\btheorem\s+main\b',src)
        if not m:return ''
        t=src[m.start():]
        t=t.split('\nend ', 1)[0]
    if re.search(r':=\s*by\b',t):
        t=re.split(r':=\s*by\b',t,maxsplit=1)[0]
    elif not s and full:
        return '' # Don't accidentally use the rest of a file as a theorem type.
    return t.strip()

roles={
 'affine_change_of_coordinates':{'AffineEquiv','AffineHomeomorph','AffineIsometryEquiv'},
 'affine_transport':{'AffineMap','ContinuousAffineMap'},
 'metric_preserving_map':{'AffineIsometry','LinearIsometry','LinearIsometryEquiv','AffineIsometryEquiv'},
 'affine_span_and_collinearity':{'AffineSubspace','affineSpan','affineIndependent','AffineIndependent','Collinear','collinear','Coplanar','coplanar','lineThrough','affineCombination'},
 'common_shift_and_displacement':{'VSub','VAdd','vsub','vadd','-ᵥ','+ᵥ'},
 'finite_incidence_and_recovery':{'ProjectivePlane','AffinePlane','OrthogonalArray','IsLatin','LatinSquare','maxMOLS','IsOrthogonal'},
 'finite_affine_configurations':{'CapSpace','IsCapSet','isCapSet','OnlyDegenerate','IsGeneral','NoThreeCollinear','MidpointTriangle'},
 'midpoint_operation_only':{'midpoint'},
 'linear_subspace_or_map':{'LinearMap','LinearEquiv','Submodule','ContinuousLinearMap','LinearIsometry','LinearIsometryEquiv'},
 'mixed_affine_metric_clue':{'Cospherical','cospherical','Circumcircle','circumcircle'},
}
safety=re.compile(r'\b(?:cryptanaly\w*|discrete logarithm|elliptic.curve discrete.log|lattice attack|collision attack|rsa|ecdlp|side.channel.exploit|malware)\b',re.I)
tokens=re.compile(r"[-+]ᵥ|[\w₀-₉’']+")
def clues(txt):
    ts=set(tokens.findall(txt))
    return {k:sorted(vals & ts) for k,vals in roles.items() if vals & ts}

tot=Counter(); status=Counter(); roles_seen=Counter(); extra_examples=defaultdict(list); output=[]
compared_bulk={
    'mo-345785':('mixed_affine_and_metric','midpoint/ball_intersection'),
    'mo-341474':('mixed_affine_and_metric','midpoint/polygon_partition'),
    'mo-331957':('weighted_hyperbolic_midpoint','midpoint/hyperbolic_intercept'),
    'mo-195905':('affine_projection_fibers','convex_geometry/neighborly_lift'),
    'mo-196467':('affine_sections_of_fixed_carrier','convex_geometry/cone_sections'),
}
batch_compared={
 'opg-big-line-or-big-clique-in-planar-point-sets':('planar_incidence_and_visibility','line_or_visible_clique'),
 'wp-big-line-big-clique-conjecture':('planar_incidence_and_visibility','line_or_visible_clique'),
 'opg-generalised-empty-hexagon-conjecture':('planar_incidence_and_visibility','line_or_empty_hexagon'),
 'opg-diracs-conjecture':('planar_incidence_and_visibility','dirac_point_degree'),
 'wp-dirac-motzkin-conjecture':('planar_incidence_and_visibility','dirac_motzkin_ordinary_lines'),
 'mo-292406':('planar_incidence_and_visibility','two_set_incidence_bound'),
 'mo-155196':('affine_faces_and_subdivisions','triangular_bounded_chambers'),
 'mo-162197':('affine_faces_and_subdivisions','polytope_triangulation_boundary'),
 'mo-291812':('affine_faces_and_subdivisions','well_separated_hull_facet'),
 'mo-461308':('mixed_affine_and_metric','rectangle_nearest_point_angles'),
 'mo-124919':('mixed_affine_and_metric','triangle_angle_and_side_comparison'),
 'mo-390751':('mixed_affine_and_metric','affine_grassmannian_symmetry'),
}
metric_compared={
    'mo-348289': ('mixed_affine_and_metric','sphere/two_distance_relations'),
    'mo-344268': ('mixed_affine_and_metric','disk/angular_ratio'),
    'mo-314154': ('mixed_affine_and_metric','triangle/morley_perspector'),
    'mo-212113': ('weighted_hyperbolic_geometry','triangle/karcher_energy'),
    'mo-461054': ('mixed_affine_and_metric','partition/area_perimeter'),
    'mo-379560': ('mixed_affine_and_rigid_motion','cage/rigid_escape'),
    'mo-477283': ('mixed_affine_and_metric','simplex/tangent_facets'),
    'mo-25052': ('affine_hull_with_algorithm_obligation','convex_hull/constructive_moments'),
    'mo-442003': ('mixed_affine_and_metric','partition/equal_diameter'),
    'mo-283093': ('mixed_affine_and_metric','delaunay/circumcenter_iteration'),
    'mo-26663': ('affine_incidence_with_finite_average','tetrahedralization/expected_degree'),
    'mo-65374': ('mixed_affine_and_metric','interpolation/local_simplex'),
    'mo-73734': ('affine_line_incidence','incidence/common_pencil_points'),
    'mo-248225': ('affine_line_incidence','cover/private_point_and_line_limit'),
    'mo-318747': ('mixed_affine_metric_and_lattice','sphere/lattice_count_uniformity'),
    'mo-370111': ('mixed_affine_and_metric','triangle/perimeter_equalities'),
    'mo-161218': ('affine_measure_with_algorithm_obligation','convex_hull/sampling_cost'),
    'mo-306703': ('mixed_affine_and_metric','circle/uniqueness_among_shapes'),
    'mo-403370': ('mixed_affine_and_metric','ellipse/area_vs_perimeter'),
    'mo-382731': ('mixed_affine_and_metric','polyhedron/prescribed_defect'),
}
compared_bulk.update(batch_compared)
compared_bulk.update(metric_compared)
n_bulk=0;n_bulk_lean=0;n_new=0
for r in rows:
    i=urlid(r['url']); old=previous[r['url']]; rec=bulk.get(i)
    form=''; ref=''; source=''; formal=''; contributed=False
    if rec:
        n_bulk+=1
        _,st,sf,decl,path,contributed,informal,ref,_=rec
        ref=ref or ''
        if not ref.startswith(('https://','http://')):ref=''
        form=header(st,sf,decl)
        formal=(UP+PIN+'/statements/'+quote(i,safe='.-_')+'.lean') if contributed and form else (FC+quote(path,safe='/') if path and form else '')
        if form:
            n_bulk_lean+=1;tot['bulk_has_lean']+=1
            if not old['formal_statement']:
                n_new+=1;tot['new_lean_source']+=1
                if contributed:tot['new_contributed_lean_source']+=1
        elif informal:tot['informal_text_only']+=1
        elif ref:tot['reference_only']+=1
        else:tot['matched_without_statement_or_reference']+=1
        if informal:tot['has_informal_text']+=1
    else:
        tot['absent_from_bulk_release']+=1
    if old['pass_state']=='compared_original_statement':
        state='compared_original_statement'; group=old['initial_shape']; syms=old['statement_symbols']
    elif i in compared_bulk and form and ref:
        state='compared_original_statement'; group,relkey=compared_bulk[i]
        syms='; '.join(sorted({t for vs in clues(form).values() for t in vs}))
        old=dict(old,reviewed_question=relkey,existing_docs=('affine-audit/bulk-statements/METRIC-BATCH.md' if i in metric_compared else 'affine-audit/bulk-statements/LINE-SPAN-BATCH.md' if i in batch_compared else 'affine-audit/bulk-statements/SHAPE-NOTES.md'))
    elif form and not safety.search(r['title']+' '+form):
        sh=clues(form)
        if sh:
            state='typed_clue_not_compared'; group='; '.join(sorted(sh)); syms='; '.join(sorted({t for vs in sh.values() for t in vs}))
            for k in sh:
                roles_seen[k]+=1
                if len(extra_examples[k])<15:
                    extra_examples[k].append(dict(problem=r['title'],catalogue=r['url'],statement=formal or r['url'],symbols=sh[k],source_link=ref))
        elif old['pass_state']=='typed_shape_anchor':
            state='typed_clue_not_compared'; group=old['initial_shape']; syms=old['statement_symbols']
        else:
            state='lean_located_shape_not_compared';group=syms=''
    elif form:
        state='statement_located_not_reviewed';group=syms=''
    elif old['formal_statement']:
        state='pinned_lean_shape_not_compared';group=old['initial_shape'];syms=old['statement_symbols']
    elif rec and informal:
        state='original_text_available_not_compared';group=syms=''
    elif ref:
        state='original_source_link_not_compared';group=syms=''
    else:
        state='statement_source_missing';group=syms=''
    status[state]+=1
    output.append(dict(problem=r['title'],work=r['lane'],audit_state=state,shape=group,
       evidence_symbols=syms,reviewed_question=old['reviewed_question'],existing_docs=old['existing_docs'],
       lean_source=old['formal_statement'] or formal,source_original=ref,catalogue=r['url']))
rank={'compared_original_statement':0,'typed_clue_not_compared':1,'lean_located_shape_not_compared':2,'pinned_lean_shape_not_compared':2,'original_text_available_not_compared':3,'original_source_link_not_compared':4,'statement_source_missing':5}
output.sort(key=lambda v:(rank.get(v['audit_state'],9),v['shape'],v['reviewed_question'],v['problem'],v['catalogue']))
p=out/'statement-bound-audit.csv.gz'
def clean(s):
    s=(s or '').encode('utf-8','replace').decode('utf-8')
    return ("'"+s) if s.lstrip().startswith(('=','+','-','@')) else s
with p.open('wb') as f,gzip.GzipFile(fileobj=f,mode='wb',mtime=0) as g,io.TextIOWrapper(g,encoding='utf-8-sig',newline='') as h:
    w=csv.DictWriter(h,fieldnames=list(output[0])); w.writeheader()
    for v in output:w.writerow({k:clean(x) for k,x in v.items()})
reread=readcsv(p,gzip.open)
assert len(reread)==49602 and {r['catalogue'] for r in reread}==set(previous)
assert Counter(r['work'] for r in reread)==Counter(r['lane'] for r in rows)
assert all(r['existing_docs'] for r in reread if r['audit_state']=='compared_original_statement')
assert sum(status.values())==len(rows)
report=dict(queue_rows=len(rows),release_url=HF+'/tree/'+HF_REV,release_revision=HF_REV,
    source_commit=PIN,release_rows=len(bulk),release_overlap=n_bulk,source_coverage=dict(tot),
    audit_state_counts=dict(status),typed_clue_counts_nonexclusive=dict(roles_seen),
    input_sha256=sha(queue),prior_audit_sha256=sha(first),parquet_sha256=sha(parquet),
    output_sha256=sha(p),examples=extra_examples)
(out/'source-coverage.json').write_text(json.dumps(report,ensure_ascii=True,indent=2)+'\n',encoding='utf-8')
print(json.dumps({k:v for k,v in report.items() if k!='examples'},ensure_ascii=True))

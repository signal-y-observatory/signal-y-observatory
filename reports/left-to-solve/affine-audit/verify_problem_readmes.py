import csv,gzip,hashlib,json,re,sys
from pathlib import Path
root=Path(sys.argv[1])
with gzip.open(root/'paths.csv.gz','rt',encoding='utf-8-sig',newline='') as f: rows=list(csv.DictReader(f))
stats=json.loads((root/'scaffold-check.json').read_text(encoding='utf-8'))
assert len(rows)==49602==stats['frozen_entries']==stats['readmes_verified']
assert len({r['catalogue_source'] for r in rows})==49602
assert hashlib.sha256((root/'paths.csv.gz').read_bytes()).hexdigest()==stats['path_index_sha256']
actual={p.relative_to(root).as_posix() for p in (root/'entries').rglob('README.md')}
assert len(actual)==49602 and actual=={r['readme'] for r in rows}
for p in [root/'README.md', *sorted((root/'index').glob('*.md'))]:
 for link in re.findall(r'(?<!\\)\]\(([^)\n]+)\)',p.read_text(encoding='utf-8')):
  assert (p.parent/link).is_file(),(p,link)
checked=0
for row in rows:
 if row['audit_state']!='compared_original_statement':
  continue
 p=root/row['readme']
 text=p.read_text(encoding='utf-8')
 for v in re.findall(r'\]\(([^)\n]+)\)',text):
  if v.startswith('../'):
   assert (p.parent/v).is_file(),(p,v)
 assert '## Next checkpoint' in text and '## Current checkpoint' in text
 checked+=1
assert checked==stats['reviewed_shapes_in_seed']==55
assert len(stats['batches'])==25 and all(b['entries']==b['added']+b['retained'] for b in stats['batches'])
print(f'VERIFIED {len(actual)} README paths across {len(stats["batches"])} batches; {checked} reviewed entries retained; all generated navigation links resolve.')

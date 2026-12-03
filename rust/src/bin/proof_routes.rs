use std::{fs,path::PathBuf,collections::{BTreeMap,BTreeSet,VecDeque}};
fn main()->Result<(),Box<dyn std::error::Error>>{
 let base=PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("proof-container");
 let mut graph:BTreeMap<String,BTreeSet<String>>=BTreeMap::new();
 for l in fs::read_to_string(base.join("dependency-graph.tsv"))?.lines().skip(1){if let Some((a,b))=l.split_once('\t'){graph.entry(a.into()).or_default().insert(b.into());}}
 let targets:Vec<_>=std::env::args().skip(1).collect();
 let targets=if targets.is_empty(){fs::read_to_string(base.join("theorem-index.tsv"))?.lines().skip(1).filter_map(|l|l.split('\t').nth(2)).map(|n|n.trim_matches(char::from(39)).to_owned()).filter(|n|!n.starts_with("SignalY.")).collect::<BTreeSet<_>>().into_iter().collect()}else{targets};
 let mut report=String::from("target\tdepth\tanchor\tpath\n");let mut linked=0;
 for target in &targets{
  if !graph.contains_key(target){return Err(format!("unknown target {target}").into())}
  let mut seen=BTreeSet::new();let mut q=VecDeque::from([vec![target.clone()]]);let mut anchors=Vec::new();
  while let Some(path)=q.pop_front(){let n=path.last().unwrap();if !seen.insert(n.clone()){continue}
   if n.starts_with("SignalY.")&&path.len()>1{anchors.push(path.clone());}
   if path.len()<7{if let Some(ds)=graph.get(n){for d in ds{let mut p=path.clone();p.push(d.clone());q.push_back(p);}}}
  }
  if !anchors.is_empty(){linked+=1}
  anchors.sort_by_key(|p|{let a=p.last().unwrap();let priority=if a.contains("Affine"){0}else if a.contains("ThreeLattice"){1}else{2};(priority,p.len(),a.clone())});
  for p in anchors{report.push_str(&format!("{target}\t{}\t{}\t{}\n",p.len()-1,p.last().unwrap(),p.join(" -> ")));}
 }
 fs::write(base.join("backward-routes.tsv"),report)?;
 println!("targets={} linked={} unresolved={}",targets.len(),linked,targets.len()-linked);Ok(())
}


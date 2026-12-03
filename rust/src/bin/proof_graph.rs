use std::{fs,collections::{BTreeMap,BTreeSet},path::PathBuf};
fn main()->Result<(),Box<dyn std::error::Error>>{
 let base=PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("proof-container");
 let raw=fs::read(base.join("dependency-expanded.log"))?;
 let log=if raw.starts_with(&[255,254]){String::from_utf16(&raw[2..].chunks_exact(2).map(|x|u16::from_le_bytes([x[0],x[1]])).collect::<Vec<_>>())?}else{String::from_utf8(raw)?};
 let mut graph:BTreeMap<String,BTreeSet<String>>=BTreeMap::new();
 for line in log.lines(){if let Some((a,b))=line.split_once("SYEDGE|").and_then(|(_,s)|s.split_once('|')){graph.entry(a.into()).or_default().insert(b.trim().into());}}
 if graph.is_empty(){return Err("no dependency edges".into())}
 let mut edges=String::from("theorem\tdependency\n");let mut anchors=String::from("theorem\tdirect_signal_y_reference\n");let mut count=0;let mut links=0;
 for (a,bs) in &graph{for b in bs{edges.push_str(&format!("{a}\t{b}\n"));count+=1;if b.starts_with("SignalY."){anchors.push_str(&format!("{a}\t{b}\n"));links+=1;}}}
 fs::write(base.join("dependency-graph.tsv"),edges)?;fs::write(base.join("signal-y-anchors.tsv"),anchors)?;
 println!("theorems={} edges={count} direct_signal_y_links={links}",graph.len());Ok(())
}


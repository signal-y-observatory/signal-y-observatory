use std::{env,fs,io,path::{Path,PathBuf},process::{Command,Stdio},time::Instant,collections::{BTreeMap,BTreeSet,VecDeque}};
type R<T> = Result<T,Box<dyn std::error::Error>>;
fn main(){if let Err(e)=run(){eprintln!("{e}");std::process::exit(1)}}
fn route(graph:&BTreeMap<String,BTreeSet<String>>,target:&str)->Vec<Vec<String>>{
 let mut seen=BTreeSet::new();let mut q=VecDeque::from([vec![target.to_owned()]]);let mut out=Vec::new();
 while let Some(p)=q.pop_front(){let n=p.last().unwrap();if !seen.insert(n.clone()){continue}
 if p.len()>1&&(n.starts_with("SignalY.")||n.starts_with("EuclideanFamilies.")){out.push(p.clone());}
 if let Some(ds)=graph.get(n){for d in ds{if !seen.contains(d){let mut next=p.clone();next.push(d.clone());q.push_back(next);}}}}
 out.sort_by_key(|p|{let a=p.last().unwrap();let rank=if a.contains("AffineLock")||a.contains("ThreeLattice"){0}else if a.contains("Affine"){1}else{2};(rank,p.len(),a.clone())});out
}
fn graph(base:&Path)->R<BTreeMap<String,BTreeSet<String>>>{
 let mut g=BTreeMap::<String,BTreeSet<String>>::new();for l in fs::read_to_string(base.join("dependency-graph.tsv"))?.lines().skip(1){if let Some((a,b))=l.split_once('\t'){g.entry(a.into()).or_default().insert(b.into());}}Ok(g)
}
fn build(project:&Path,logs:&Path)->R<()>{
 let elan=PathBuf::from(env::var("USERPROFILE")?).join(".elan/bin");let paths=env::join_paths(std::iter::once(elan.clone()).chain(env::split_paths(&env::var_os("PATH").unwrap_or_default())))?;
 fs::create_dir_all(logs)?;let start=Instant::now();
 for target in ["SignalY","SignalYExternal"]{let log=logs.join(format!("{target}.log"));let f=fs::File::create(&log)?;let t=Instant::now();
 let s=Command::new(elan.join("lake.exe")).args(["build",target]).current_dir(project).env("PATH",&paths).stdin(Stdio::null()).stdout(f.try_clone()?).stderr(f).status()?;
 fs::write(logs.join(format!("{target}.receipt")),format!("target={target}\nexit={:?}\nelapsed_ms={}\nclassification=build_only\n",s.code(),t.elapsed().as_millis()))?;
 println!("{target}: exit={:?} elapsed_ms={}",s.code(),t.elapsed().as_millis());if !s.success(){return Err(io::Error::other(format!("build failed: {}",log.display())).into())}}
 println!("total_ms={}",start.elapsed().as_millis());Ok(())
}
fn run()->R<()>{
 let root=PathBuf::from(env!("CARGO_MANIFEST_DIR"));let base=root.join("proof-container");let args:Vec<_>=env::args().skip(1).collect();
 match args.first().map(String::as_str){
 Some("build") if args.len()==1=>{let id=format!("{}-{}",std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH)?.as_nanos(),std::process::id());build(&root.join("..").canonicalize()?,&base.join("build-receipts").join(id))?;}
 Some("route") if args.len()==2=>{let g=graph(&base)?;if !g.contains_key(&args[1]){return Err("target not in dependency index; refresh graph first".into())}let paths=route(&g,&args[1]);println!("historical indexed routes={} (not proof of equivalence)",paths.len());for p in paths.iter().take(20){println!("{}",p.join(" -> "));}}
 _=>return Err("usage: signal_y build | route THEOREM".into())
 }Ok(())
}
#[cfg(test)]mod tests{use super::*;#[test]fn affine_priority_and_cycles(){let g=BTreeMap::from([("target".into(),BTreeSet::from(["SignalY.Other".into(),"middle".into()])),("middle".into(),BTreeSet::from(["SignalY.AffineLockBundle.affine_shape".into(),"target".into()]))]);let r=route(&g,"target");assert_eq!(r.len(),2);assert_eq!(r[0].last().unwrap(),"SignalY.AffineLockBundle.affine_shape");}}

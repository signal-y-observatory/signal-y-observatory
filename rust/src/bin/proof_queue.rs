use std::{env,fs,path::{Path,PathBuf},process::{Command,Stdio},sync::{Arc,Mutex},thread,time::{Instant,SystemTime,UNIX_EPOCH},collections::VecDeque};
type R<T>=Result<T,Box<dyn std::error::Error>>;
fn main(){if let Err(e)=run(){eprintln!("{e}");std::process::exit(1)}}
fn valid_id(s:&str)->bool{!s.is_empty()&&s.bytes().all(|b|b.is_ascii_digit()||b==b'-')}
fn attempts(dir:&Path)->R<usize>{
 let current=fs::read(dir.join("source.lean"))?;let mut n=0;
 for e in fs::read_dir(dir)?{let e=e?;if e.file_name().to_string_lossy().starts_with("attempt-")&&fs::read(e.path().join("source.lean")).ok().as_deref()==Some(current.as_slice()){
 if fs::read_to_string(e.path().join("receipt.txt")).is_ok_and(|r|r.starts_with("exit=Some(")&&!r.starts_with("exit=Some(0)")){n+=1}}}Ok(n)
}
fn run()->R<()>{
 let args:Vec<_>=env::args().skip(1).collect();if args.len()<3||args[0]!="--trusted-local"{return Err("usage: proof_queue --trusted-local WORKERS ID [ID ...]".into())}
 let workers:usize=args[1].parse()?;if !(1..=2).contains(&workers){return Err("workers must be 1 or 2 (memory bound)".into())}
 let root=PathBuf::from(env!("CARGO_MANIFEST_DIR"));let base=root.join("proof-container");
 let mut ids=args[2..].to_vec();ids.sort();ids.dedup();for id in &ids{if !valid_id(id)||!base.join(id).join("source.lean").is_file(){return Err(format!("invalid intake {id}").into())}}
 let exe=env::current_exe()?.with_file_name("proof_container.exe");if !exe.is_file(){return Err("build proof_container first".into())}
 let id=format!("{}-{}",SystemTime::now().duration_since(UNIX_EPOCH)?.as_nanos(),std::process::id());let logs=base.join("queue-receipts").join(id);fs::create_dir_all(&logs)?;
 let q=Arc::new(Mutex::new(VecDeque::from(ids)));let results=Arc::new(Mutex::new(Vec::new()));let start=Instant::now();
 thread::scope(|scope|{for _ in 0..workers{let(q,results,base,exe,logs)=(q.clone(),results.clone(),&base,&exe,&logs);scope.spawn(move||loop{
 let Some(id)=q.lock().unwrap().pop_front()else{break};let t=Instant::now();
 let status=match attempts(&base.join(&id)){Ok(n) if n>=3=>"AB_FIX_REQUIRED".to_owned(),Ok(_)=>{
 let run=(||->std::io::Result<bool>{let f=fs::File::create(logs.join(format!("{id}.log")))?;Ok(Command::new(exe).args(["check",&id,"--trusted-local"]).stdin(Stdio::null()).stdout(f.try_clone()?).stderr(f).status()?.success())})();
 match run{Ok(true)=>"CHECKER_PASS",Ok(false)=>"HOLD",Err(_)=>"EXEC_ERROR"}.to_owned()},Err(_)=>"RECEIPT_ERROR".to_owned()};
 println!("{id} {status} {}ms",t.elapsed().as_millis());results.lock().unwrap().push((id,status,t.elapsed().as_millis()));
 });}});
 let mut r=results.lock().unwrap();r.sort();let mut report=String::from("intake\tstatus\telapsed_ms\n");for (id,s,t) in r.iter(){report.push_str(&format!("{id}\t{s}\t{t}\n"))}fs::write(logs.join("summary.tsv"),report)?;
 println!("checked={} total_ms={} receipt={}",r.len(),start.elapsed().as_millis(),logs.display());if r.iter().any(|(_,s,_)|s!="CHECKER_PASS"){return Err("queue contains held proofs; no admission performed".into())}Ok(())
}
#[cfg(test)]mod tests{use super::*;#[test]fn ids(){assert!(valid_id("123-456"));assert!(!valid_id("../123"));assert!(!valid_id(""));}}

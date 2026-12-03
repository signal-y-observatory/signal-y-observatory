use std::{env,fs,io,path::{Path,PathBuf},process::{Command,Stdio},thread,time::{Duration,Instant}};
fn main(){if let Err(e)=run(){eprintln!("{e}");std::process::exit(1)}}
fn run()->Result<(),Box<dyn std::error::Error>>{
 let args:Vec<String>=env::args().collect();
 let base=PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("proof-container");
 fs::create_dir_all(&base)?;
 match args.get(1).map(String::as_str){
 Some("intake") if args.len()==4=>{
  let src=Path::new(&args[2]);let provenance=&args[3];
  if src.extension().and_then(|x|x.to_str())!=Some("lean"){return Err("expected .lean source".into())}
  let bytes=fs::read(src)?;if bytes.len()>8_000_000{return Err("source exceeds intake limit".into())}
  let id=format!("{}-{}",std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH)?.as_nanos(),std::process::id());
  let dir=base.join(&id);fs::create_dir(&dir)?;
  fs::write(dir.join("source.lean"),bytes)?;
  fs::write(dir.join("provenance.txt"),format!("source: {}\norigin: {}\n",src.display(),provenance))?;
  println!("{id} STAGED");
 }
 Some("check") if args.len()==4 && args[3]=="--trusted-local"=>{
  let id=&args[2];if id.is_empty()||!id.bytes().all(|b|b.is_ascii_digit()||b==b'-'){return Err("invalid intake id".into())}
  let dir=base.join(id);let source=dir.join("source.lean");
  let lean_project=PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("..").canonicalize()?;
  let elan=PathBuf::from(env::var("USERPROFILE")?).join(".elan/bin");
  let paths=env::join_paths(std::iter::once(elan.clone()).chain(env::split_paths(&env::var_os("PATH").unwrap_or_default())))?;
  let attempt=dir.join(format!("attempt-{}",std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH)?.as_nanos()));fs::create_dir(&attempt)?;
  let snapshot=attempt.join("source.lean");fs::copy(source,&snapshot)?;
  let start=Instant::now();
  let mut child=Command::new(elan.join("lake.exe")).args(["env","lean"]).arg(&snapshot).current_dir(lean_project).env("PATH",paths).stdin(Stdio::null()).stdout(fs::File::create(attempt.join("stdout.txt"))?).stderr(fs::File::create(attempt.join("stderr.txt"))?).spawn()?;
  let status=loop{if let Some(s)=child.try_wait()?{break format!("exit={:?}",s.code())}if start.elapsed()>Duration::from_secs(60){child.kill()?;child.wait()?;break "timeout".into()}thread::sleep(Duration::from_millis(100));};
  fs::write(attempt.join("receipt.txt"),format!("{}\nelapsed_ms={}\nclassification=checker_result_only\n",status,start.elapsed().as_millis()))?;
  println!("{} {}",id,status);
  if status!="exit=Some(0)"{return Err(io::Error::other("checker did not succeed").into())}
 }
 Some("bulk") if args.len()==4=>{
  let mut pending=vec![PathBuf::from(&args[2])];let mut sources=Vec::new();
  while let Some(dir)=pending.pop(){
   for entry in fs::read_dir(dir)?{let e=entry?;let t=e.file_type()?;
    if t.is_symlink(){continue}
    if t.is_dir(){if !e.file_name().to_string_lossy().starts_with('.') {pending.push(e.path());}}
    else if t.is_file()&&e.path().extension().and_then(|x|x.to_str())==Some("lean"){sources.push(e.path());if sources.len()>10000{return Err("bulk limit".into())}}
   }
  }
  sources.sort();let mut count=0;
  for src in sources{
   let status=Command::new(env::current_exe()?).arg("intake").arg(src).arg(&args[3]).status()?;
   if !status.success(){return Err("bulk intake interrupted".into())}count+=1;
  }
  println!("staged={count}");
 }
 Some("queue") if args.len()==3 && args[2]=="--trusted-local"=>{
  let mut ids=Vec::new();
  for e in fs::read_dir(&base)?{let e=e?;if e.path().join("source.lean").is_file(){ids.push(e.file_name());}}
  ids.sort();let mut passed=0;let mut failed=0;
  for id in ids{let status=Command::new(env::current_exe()?).arg("check").arg(id).arg("--trusted-local").status()?;
   if status.success(){passed+=1}else{failed+=1}
  }
  println!("checker_passed={passed} failed={failed}");
  if failed>0{return Err("queue contains failures".into())}
 }
 Some("list")=>{for e in fs::read_dir(base)?{println!("{}",e?.file_name().to_string_lossy());}}
 _=>return Err("usage: proof_container intake FILE ORIGIN | list | check ID --trusted-local".into())
 }
 Ok(())
}



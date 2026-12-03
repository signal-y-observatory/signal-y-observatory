use std::{env,fs,path::{Path,PathBuf},process::Command,collections::{BTreeMap,BTreeSet},time::{Instant,SystemTime,UNIX_EPOCH}};
type R<T>=Result<T,Box<dyn std::error::Error>>;
const SNAPSHOT:&str=r#"
$ErrorActionPreference='Stop'
Set-Location -LiteralPath $env:SY_PROJECT
$project=(Get-Location).Path
$elan=Join-Path $env:USERPROFILE '.elan/bin/elan.exe'
$lean=(& $elan which lean | Select-Object -Last 1).Trim()
if ($LASTEXITCODE -ne 0 -or !(Test-Path -LiteralPath $lean)) {throw 'Lean identity unavailable'}
$ver=(& $lean --version | Out-String).Trim()
if ($LASTEXITCODE -ne 0) {throw 'Lean version unavailable'}
$files=@(Get-ChildItem -LiteralPath $project -Recurse -File -Force | Where-Object { $_.Extension -in '.lean','.olean','.ilean','.dll','.so','.dylib' -or $_.Name -in 'lean-toolchain','lake-manifest.json','lakefile.toml' } | ForEach-Object FullName)
$files+=@($lean,(Join-Path (Split-Path $lean) 'lake.exe'))
$files+=@('proof_container.exe','proof_queue.exe','proof_cached.exe','signal_y.exe' | ForEach-Object {Join-Path $env:SY_BIN $_})
$rows=@("toolchain=$lean","version=$ver")
foreach($f in ($files | Sort-Object -Unique)) {
 $h=(Get-FileHash -LiteralPath $f -Algorithm SHA256).Hash
 $rows+=("$f"+[char]9+$h)
}
$sha=[System.Security.Cryptography.SHA256]::Create()
try { $digest=[BitConverter]::ToString($sha.ComputeHash([Text.Encoding]::UTF8.GetBytes(($rows -join "`n")))).Replace('-','').ToLowerInvariant() } finally {$sha.Dispose()}
Write-Output ("REV"+[char]9+$digest)
foreach($id in ($env:SY_IDS -split ',')) {
 $h=(Get-FileHash -LiteralPath (Join-Path (Join-Path $env:SY_BASE $id) 'source.lean') -Algorithm SHA256).Hash.ToLowerInvariant()
 Write-Output ($id+[char]9+$h)
}
"#;
#[derive(Debug,PartialEq,Eq)]
struct Snapshot{revision:String,proofs:BTreeMap<String,String>}
fn valid_id(s:&str)->bool{!s.is_empty()&&s.bytes().all(|b|b.is_ascii_digit()||b==b'-')}
fn digest(s:&str)->bool{s.len()==64&&s.bytes().all(|x|x.is_ascii_hexdigit())}
fn parse(s:&str,ids:&[String])->R<Snapshot>{
 let mut revision=None;let mut proofs=BTreeMap::new();
 for line in s.lines(){let (k,v)=line.trim().split_once('\t').ok_or("bad snapshot row")?;if !digest(v){return Err("bad digest".into())}
 if k=="REV"{if revision.replace(v.to_owned()).is_some(){return Err("duplicate revision".into())}}
 else if !valid_id(k)||proofs.insert(k.to_owned(),v.to_owned()).is_some(){return Err("invalid proof snapshot".into())}}
 if proofs.keys().cloned().collect::<BTreeSet<_>>()!=ids.iter().cloned().collect(){return Err("incomplete snapshot".into())}
 Ok(Snapshot{revision:revision.ok_or("missing revision")?,proofs})
}
fn snapshot(project:&Path,base:&Path,bin:&Path,ids:&[String])->R<Snapshot>{
 let o=Command::new("powershell.exe").args(["-NoProfile","-NonInteractive","-Command",SNAPSHOT])
 .env("SY_PROJECT",project).env("SY_BASE",base).env("SY_BIN",bin).env("SY_IDS",ids.join(",")).output()?;
 if !o.status.success(){return Err(format!("snapshot failed: {}",String::from_utf8_lossy(&o.stderr)).into())}
 parse(&String::from_utf8(o.stdout)?,ids)
}
fn cache_file(base:&Path,s:&Snapshot,id:&str)->PathBuf{base.join("cache-v1").join(id).join(format!("{}-{}.receipt",s.revision,s.proofs[id]))}
fn valid_receipt(path:&Path,s:&Snapshot,id:&str)->bool{
 let Ok(r)=fs::read_to_string(path)else{return false};
 let expected=format!("classification=checker_result_only\nrevision={}\nsource={}\n",s.revision,s.proofs[id]);
 let Some(origin)=r.strip_prefix(&expected).and_then(|x|x.strip_prefix("origin=")).map(str::trim)else{return false};
 Path::new(origin).is_file()
}
fn run()->R<()>{
 let args:Vec<_>=env::args().skip(1).collect();if args.len()<3||args[0]!="--trusted-hermetic-local"{return Err("usage: proof_cached --trusted-hermetic-local WORKERS ID [ID ...]; use only reviewed local deterministic proofs without external inputs".into())}
 let workers:usize=args[1].parse()?;if !(1..=2).contains(&workers){return Err("workers must be 1 or 2".into())}
 let root=PathBuf::from(env!("CARGO_MANIFEST_DIR"));let project=root.join("..");let base=root.join("proof-container");
 let bin=env::current_exe()?.parent().ok_or("missing binary directory")?.to_path_buf();let mut ids=args[2..].to_vec();ids.sort();ids.dedup();
 for id in &ids{if !valid_id(id)||!base.join(id).join("source.lean").is_file(){return Err(format!("invalid intake {id}").into())}}
 let start=Instant::now();
 if !Command::new(bin.join("signal_y.exe")).arg("build").status()?.success(){return Err("build gate failed".into())}
 let before=snapshot(&project,&base,&bin,&ids)?;
 let misses:Vec<_>=ids.iter().filter(|id|!valid_receipt(&cache_file(&base,&before,id),&before,id)).cloned().collect();
 println!("CACHE_HITS={} CACHE_MISSES={}",ids.len()-misses.len(),misses.len());
 if misses.is_empty(){let after=snapshot(&project,&base,&bin,&ids)?;if after!=before{return Err("revision changed during cache read".into())}println!("CACHE_PASS checker_result_only total_ms={}",start.elapsed().as_millis());return Ok(())}
 let receipt_id=format!("{}-{}",SystemTime::now().duration_since(UNIX_EPOCH)?.as_nanos(),std::process::id());
 let dir=base.join("cache-runs").join(receipt_id);fs::create_dir_all(&dir)?;
 let out=Command::new(bin.join("proof_queue.exe")).arg("--trusted-local").arg(workers.to_string()).args(&misses).output()?;
 fs::write(dir.join("queue.stdout"),&out.stdout)?;fs::write(dir.join("queue.stderr"),&out.stderr)?;
 print!("{}",String::from_utf8_lossy(&out.stdout));eprint!("{}",String::from_utf8_lossy(&out.stderr));
 if !out.status.success(){return Err("queue held; no cache promotion".into())}
 let after=snapshot(&project,&base,&bin,&ids)?;
 if before!=after{return Err("revision or candidate changed; no cache promotion".into())}
 let origin=dir.join("queue.stdout");
 for id in &misses{let p=cache_file(&base,&before,id);fs::create_dir_all(p.parent().unwrap())?;
 fs::write(&p,format!("classification=checker_result_only\nrevision={}\nsource={}\norigin={}\n",before.revision,before.proofs[id],origin.display()))?;}
 println!("CACHE_PASS checker_result_only total_ms={}",start.elapsed().as_millis());Ok(())
}
fn main(){if let Err(e)=run(){eprintln!("{e}");std::process::exit(1)}}
#[cfg(test)]mod tests{use super::*;#[test]fn snapshot_requires_all_ids(){let h="a".repeat(64);assert!(parse(&format!("REV\t{h}\n123\t{h}"),&["123".into()]).is_ok());assert!(parse(&format!("REV\t{h}"),&["123".into()]).is_err());assert!(parse(&format!("REV\t{h}\nREV\t{h}"),&[]).is_err());}}

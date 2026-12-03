use std::{env,fs,path::PathBuf,process::Command,collections::BTreeSet,time::Instant};
fn main()->Result<(),Box<dyn std::error::Error>>{
 let root=PathBuf::from(env!("CARGO_MANIFEST_DIR"));let base=root.join("proof-container");let project=root.join("..").canonicalize()?;
 let exe=env::current_exe()?.with_file_name("signal_y.exe");
 if !Command::new(exe).arg("build").status()?.success(){return Err("build gate failed".into())}
 let elan=PathBuf::from(env::var("USERPROFILE")?).join(".elan/bin");let paths=env::join_paths(std::iter::once(elan.clone()).chain(env::split_paths(&env::var_os("PATH").unwrap_or_default())))?;
 let t=Instant::now();let out=Command::new(elan.join("lake.exe")).args(["env","lean"]).arg(base.join("dependency-query-v2.lean")).current_dir(project).env("PATH",paths).output()?;
 fs::write(base.join("dependency-v2.stdout"),&out.stdout)?;fs::write(base.join("dependency-v2.stderr"),&out.stderr)?;
 if !out.status.success(){return Err("dependency extraction failed; previous graph retained".into())}
 let mut edges=BTreeSet::new();for l in String::from_utf8(out.stdout)?.lines(){if let Some((a,b))=l.split_once("SYEDGE|").and_then(|(_,r)|r.split_once('|')){edges.insert((a.to_owned(),b.trim().to_owned()));}}
 if edges.is_empty(){return Err("empty graph".into())}
 let mut report=String::from("theorem\tdependency\n");for (a,b) in &edges{report.push_str(&format!("{a}\t{b}\n"))}
 fs::write(base.join("dependency-graph.next.tsv"),report)?;
 fs::rename(base.join("dependency-graph.next.tsv"),base.join("dependency-graph.tsv"))?;
 println!("REFRESH_PASS edges={} elapsed_ms={}",edges.len(),t.elapsed().as_millis());Ok(())
}

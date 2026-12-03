use std::{fs,path::PathBuf,process::Command,collections::BTreeSet};
fn main()->Result<(),Box<dyn std::error::Error>>{
 let root=PathBuf::from(env!("CARGO_MANIFEST_DIR"));let base=root.join("proof-container");
 let index=fs::read_to_string(base.join("theorem-index.tsv"))?;
 let mut names=BTreeSet::new();
 for line in index.lines().skip(1){if let Some(n)=line.split('\t').nth(2){let n=n.trim_matches('\'');if n.chars().all(|c|c.is_alphanumeric()||c=='.'||c=='_'||c=='\''){names.insert(n.to_owned());}}}
 let mut query=String::from("import SignalY\nimport SignalYExternal\nset_option pp.universes true\n");
 for n in &names{query.push_str(&format!("#check @{n}\n#print axioms {n}\n"));}
 let file=base.join("statement-query.lean");fs::write(&file,query)?;
 let project=root.join("..").canonicalize()?;
 let elan=PathBuf::from(std::env::var("USERPROFILE")?).join(".elan/bin");
 let path=std::env::join_paths(std::iter::once(elan.clone()).chain(std::env::split_paths(&std::env::var_os("PATH").unwrap_or_default())))?;
 let out=Command::new(elan.join("lake.exe")).args(["env","lean"]).arg(file).current_dir(project).env("PATH",path).output()?;
 fs::write(base.join("statement-query.stdout.txt"),&out.stdout)?;fs::write(base.join("statement-query.stderr.txt"),&out.stderr)?;
 println!("queried={} exit={:?}",names.len(),out.status.code());if !out.status.success(){return Err("statement query incomplete".into())}Ok(())
}

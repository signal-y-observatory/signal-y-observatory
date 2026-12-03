use std::{fs,path::PathBuf,collections::BTreeSet};
fn main()->Result<(),Box<dyn std::error::Error>>{
 let base=PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("proof-container");
 let mut rows=BTreeSet::new();
 for e in fs::read_dir(&base)?{
  let e=e?;if !e.file_type()?.is_dir(){continue}
  let mut attempts=fs::read_dir(e.path())?.filter_map(Result::ok).filter(|a|a.file_name().to_string_lossy().starts_with("attempt-")).collect::<Vec<_>>();
  attempts.sort_by_key(|a|a.file_name());
  let Some(a)=attempts.last()else{continue};
  let receipt=fs::read_to_string(a.path().join("receipt.txt"))?;
  let output=fs::read_to_string(a.path().join("stdout.txt"))?;
  for line in output.lines(){
   if let Some((name,axioms))=line.split_once(" depends on axioms: "){
    let allowed=axioms.trim().trim_start_matches('[').trim_end_matches(']').split(',').map(str::trim).all(|x|matches!(x,""|"propext"|"Classical.choice"|"Quot.sound"));
    let gate=if receipt.lines().next()==Some("exit=Some(0)")&&allowed{"REVIEW"}else{"HOLD"};
    rows.insert(format!("{}\t{}\t{}\t{}\t{}",e.file_name().to_string_lossy(),a.file_name().to_string_lossy(),name,axioms,gate));
   }
  }
 }
 let mut out=String::from("intake\tattempt\ttheorem\taxioms\tgate\n");
 for row in &rows{out.push_str(row);out.push('\n');}
 fs::write(base.join("theorem-index.tsv"),out)?;
 println!("indexed={} admitted=0",rows.len());Ok(())
}

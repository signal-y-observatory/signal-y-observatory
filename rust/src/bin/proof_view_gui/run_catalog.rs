use super::*;
use std::path::PathBuf;

#[derive(Clone)]
pub(super) struct Claim {
    pub(super) name:String,
    pub(super) statement:Option<String>,
}
pub(super) struct Row {
    pub(super) key:String,
    pub(super) title:String,
    pub(super) state:String,
    pub(super) progress:Option<String>,
    pub(super) rail:Option<String>,
    pub(super) checked_ascii:Option<&'static str>,
    pub(super) group:u8,
    pub(super) orbit:bool,
    pub(super) claims:Vec<Claim>,
    pub(super) detail:Vec<String>,
}
fn statement(source:&str,name:&str)->Option<String> {
    let mut out=Vec::new();
    let mut found=false;
    for line in source.lines() {
        let t=line.trim();
        if !found {
            let Some(rest)=t.strip_prefix("theorem ").or_else(||t.strip_prefix("def "))
                .or_else(||t.strip_prefix("lemma ")).or_else(||t.strip_prefix("private theorem ")) else {continue};
            let Some(suffix)=rest.strip_prefix(name) else {continue};
            if !suffix.starts_with(|c:char|c.is_whitespace() || matches!(c,':'|'('|'{'|'[')){continue;}
            found=true;
        }
        if out.len()>=14 {break;}
        if let Some((head,_))=t.split_once(":=") {
            if !head.trim().is_empty(){out.push(head.trim());}
            break;
        }
        if !t.is_empty(){out.push(t);}
    }
    found.then(||out.join(" "))
}
pub(super) fn claims(namespace:&str,names:&[&str],source:&str)->Vec<Claim> {
    names.iter().map(|name|Claim {name:format!("{namespace}.{name}"),statement:statement(source,name)}).collect()
}
const EVENTUAL_SOURCE:&str=include_str!("../../../../SignalY/ProofViewEventuality.lean");
pub(super) fn eventual_claims(reached:bool)->Vec<Claim> {
    let names=if reached {vec![eventuality::STEP,eventuality::END]} else {vec![eventuality::END]};
    names.into_iter().map(|name|Claim{name:name.into(),statement:statement(EVENTUAL_SOURCE,name.rsplit(".").next().unwrap_or(name))}).collect()
}
pub(super) fn existing_receipts(dirs:&[PathBuf])->Vec<Row> {
    let mut paths=BTreeSet::new();
    for dir in dirs {
        let Ok(list)=std::fs::read_dir(dir) else {continue;};
        for e in list.filter_map(Result::ok) {
            if !e.file_type().is_ok_and(|t|t.is_file()) {continue;}
            let file=e.file_name();
            let Some(name)=file.to_str() else{continue;};
            if name.starts_with("eventuality-run-") && name.ends_with(".txt"){
                if let Ok(path)=e.path().canonicalize(){paths.insert(path);}
            }
        }
    }
    paths.into_iter().rev().map(|path|{
        let file=path.file_name().unwrap().to_string_lossy().to_string();
        match eventuality::catalog_receipt(&path) {
            Ok((input,outcome))=>{
                let reached=matches!(&outcome,eventuality::Outcome::Reached(_));
                let mut detail=vec![format!("Saved receipt: {file}"),
                    format!("Witness A={}; held B={}; width {}; budget {}",input.source,input.pin,input.width,input.budget),
                    "Historical readback. No fresh Lean check.".into()];
                match outcome {
                    eventuality::Outcome::Reached(steps)=>detail.push(format!("Recorded {} checked step(s).",steps.len())),
                    eventuality::Outcome::Gated{projected}=>detail.push(format!("No step: projected {projected}, not B={}.",input.pin)),
                }
                Row{key:path.to_string_lossy().into_owned(),
                    title:format!("A={} -> B={} / {} trits",input.source,input.pin,input.width),
                    state:if reached {"REACHED"} else {"GATED"}.into(),progress:None,rail:None,checked_ascii:None,group:2,orbit:false,
                    claims:eventual_claims(reached),detail}
            }
            Err(_)=>Row{key:path.to_string_lossy().into_owned(),title:"Unreadable eventuality receipt".into(),
                state:"UNREADABLE".into(),progress:None,rail:None,checked_ascii:None,group:2,orbit:false,claims:Vec::new(),detail:vec![file]},
        }
    }).collect()
}

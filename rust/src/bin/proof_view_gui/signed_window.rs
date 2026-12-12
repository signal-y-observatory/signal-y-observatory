use super::*;
use super::eventuality::{bind,fingerprint};

#[derive(Clone,Copy)]
pub(super) struct Inputs { pub(super) source: i16, pub(super) parent: i16, pub(super) candidate: i16 }
pub(super) struct Receipt {
    pub(super) input: Inputs,
    pub(super) source_word: u16,
    pub(super) parent_word: u16,
    pub(super) candidate_word: u16,
    pub(super) projected: i16,
    pub(super) compatible: [i16; 3],
    pub(super) formed: bool,
}

#[derive(Debug,PartialEq,Eq)]
pub(super) struct ParentReceipt {
    pub(super) parent: i16,
    pub(super) parent_word: u16,
    pub(super) compatible: [i16; 3],
}

pub(super) enum Display {
    Witness(Receipt),
    ParentOnly(ParentReceipt),
}

pub(super) fn parent_input(s: &str) -> Result<i16,String> {
    let bad = || "Enter signed-parent PARENT (-40..40), without a source or candidate.".to_owned();
    let mut fields = s.split_whitespace();
    if fields.next() != Some("signed-parent") { return Err(bad()); }
    let parent = fields.next().and_then(|p| p.parse::<i16>().ok()).ok_or_else(bad)?;
    if fields.next().is_some() || !(-40..=40).contains(&parent) { return Err(bad()); }
    Ok(parent)
}

pub(super) fn inputs(s: &str) -> Result<Inputs,String> {
    let bad = || "Enter signed SOURCE PARENT CANDIDATE (sources -121..121, parent -40..40).".to_owned();
    let parts: Vec<_> = s.split_whitespace().collect();
    let ["signed",a,b,c] = parts.as_slice() else { return Err(bad()); };
    let number = |raw:&str,limit:i16| raw.parse().ok().filter(|n| (-limit..=limit).contains(n)).ok_or_else(bad);
    Ok(Inputs{source:number(a,121)?,parent:number(b,40)?,candidate:number(c,121)?})
}

fn compatible_row(row: &str, parent: i16) -> Option<[i16; 3]> {
    if !(-40..=40).contains(&parent) { return None; }
    let mut fields = row.split('|');
    if fields.next()? != "COMPATIBLE" { return None; }
    let a = fields.next()?.parse().ok()?;
    let b = fields.next()?.parse().ok()?;
    let c = fields.next()?.parse().ok()?;
    let actual: [i16; 3] = [a,b,c];
    (fields.next().is_none() && actual == [parent-81,parent,parent+81]).then_some(actual)
}

fn bad() -> io::Error { io::Error::other("Lean did not return the exact signed case.") }

fn checked_rows(extra: &[(&str,&str)], cancel: &AtomicBool) -> io::Result<Vec<String>> {
    let base = repo_root().join(".lake/build/lib/lean/SignalY/ProofViewEventuality.olean");
    let signed = repo_root().join(".lake/build/lib/lean/SignalY/ProofViewSignedWindow.olean");
    let fiber = repo_root().join(".lake/build/lib/lean/SignalY/ProofViewSignedFiber.olean");
    let before = fingerprint(&base)?;
    let signed_before = fingerprint(&signed).map_err(|_|io::Error::other("Build SignalY.ProofViewSignedWindow first."))?;
    let fiber_before = fingerprint(&fiber).map_err(|_|io::Error::other("Build SignalY.ProofViewSignedFiber first."))?;
    let (out,_) = run_checker(&["lean","--trust=0","tools/proof-view/signed_window.lean"],extra,cancel)?;
    let stdout=String::from_utf8_lossy(&out.stdout);
    if !out.status.success() {
        return Err(io::Error::other(stdout.lines().find(|l|l.contains("error:")).unwrap_or("Signed intake failed.")));
    }
    let mut rows=stdout.lines().filter_map(|l|l.split_once("SYSIGNED|").map(|(_,r)|r.trim()));
    let base_path=rows.next().and_then(|r|r.strip_prefix("ARTIFACT|")).ok_or_else(bad)?;
    let signed_path=rows.next().and_then(|r|r.strip_prefix("ARTIFACT|")).ok_or_else(bad)?;
    let fiber_path=rows.next().and_then(|r|r.strip_prefix("ARTIFACT|")).ok_or_else(bad)?;
    bind(&before,Path::new(base_path),&fingerprint(&base)?)?;
    bind(&signed_before,Path::new(signed_path),&fingerprint(&signed)?)?;
    bind(&fiber_before,Path::new(fiber_path),&fingerprint(&fiber)?)?;
    if cancel.load(Ordering::Relaxed) {return Err(io::Error::new(io::ErrorKind::Interrupted,"Signed check cancelled."));}
    Ok(rows.map(str::to_owned).collect())
}

pub(super) fn run_parent(parent: i16,cancel: &AtomicBool) -> io::Result<ParentReceipt> {
    let b = parent.to_string();
    let rows = checked_rows(&[("SIGNAL_Y_SIGNED_MODE","parent"),("SIGNAL_Y_SIGNED_PARENT",&b)],cancel)?;
    parent_receipt(parent,rows.iter().map(String::as_str))
}

fn parent_receipt<'a>(parent: i16,mut rows: impl Iterator<Item=&'a str>) -> io::Result<ParentReceipt> {
    if !(-40..=40).contains(&parent) { return Err(bad()); }
    let parent_word = (parent+40) as u16;
    if rows.next() != Some(format!("PARENT_ONLY|{parent}|{parent_word}").as_str()) { return Err(bad()); }
    let compatible = compatible_row(rows.next().ok_or_else(bad)?,parent).ok_or_else(bad)?;
    if rows.next()!=Some("GATED|NO_WITNESS") || rows.next()!=Some("DONE") || rows.next().is_some() {
        return Err(bad());
    }
    Ok(ParentReceipt{parent,parent_word,compatible})
}

const PARENT_HEADER: &str = "SIGNAL-Y-SIGNED-PARENT v1";
const NOTE_SEP: &str = "NOTE\n";
const MAX_PARENT_RECEIPT: u64 = 4096;

fn parent_record(receipt: &ParentReceipt,note: Option<&str>) -> io::Result<String> {
    let [low,mid,high]=receipt.compatible;
    let note=note.unwrap_or_default();
    if note.chars().any(|c| c.is_control() && c!='\n') {
        return Err(io::Error::other("original words contain unsupported control characters"));
    }
    let record=format!("{PARENT_HEADER}\nPARENT_ONLY|{}|{}\nCOMPATIBLE|{low}|{mid}|{high}\nGATED|NO_WITNESS\nDONE\n{NOTE_SEP}{note}",receipt.parent,receipt.parent_word);
    if record.len() as u64 > MAX_PARENT_RECEIPT {return Err(io::Error::other("signed parent receipt is too large"));}
    Ok(record)
}

fn parse_parent_record(text: &str) -> io::Result<(ParentReceipt,Option<String>)> {
    let invalid=||io::Error::other("invalid saved signed parent record");
    if text.len() as u64 > MAX_PARENT_RECEIPT {return Err(invalid());}
    let mut parts=text.splitn(6,'\n');
    if parts.next()!=Some(PARENT_HEADER) {return Err(invalid());}
    let case=parts.next().ok_or_else(invalid)?;
    let raw=case.strip_prefix("PARENT_ONLY|").and_then(|s|s.split_once('|')).ok_or_else(invalid)?;
    let parent=raw.0.parse::<i16>().map_err(|_|invalid())?;
    let rows=[case,parts.next().ok_or_else(invalid)?,parts.next().ok_or_else(invalid)?,parts.next().ok_or_else(invalid)?];
    let receipt=parent_receipt(parent,rows.into_iter())?;
    let note=parts.next().and_then(|s|s.strip_prefix(NOTE_SEP)).ok_or_else(invalid)?;
    let note=(!note.is_empty()).then_some(note.to_owned());
    if parent_record(&receipt,note.as_deref())? != text {return Err(invalid());}
    Ok((receipt,note))
}

fn parent_directory() -> std::path::PathBuf {
    repo_root().join(".lake/build/proof-view")
}

pub(super) fn save_parent(receipt: &ParentReceipt,note: Option<&str>) -> io::Result<String> {
    use std::io::Write;
    let record=parent_record(receipt,note)?;
    let dir=parent_directory();
    std::fs::create_dir_all(&dir)?;
    let stamp=std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).map_err(io::Error::other)?.as_nanos();
    let name=format!("signed-parent-{}-{stamp}.syparent",std::process::id());
    let path=dir.join(&name);
    let mut file=std::fs::OpenOptions::new().write(true).create_new(true).open(&path)?;
    if let Err(e)=file.write_all(record.as_bytes()).and_then(|_|file.sync_all()) {
        drop(file);
        let _=std::fs::remove_file(path);
        return Err(e);
    }
    Ok(name)
}

pub(super) fn is_parent_file(input: &str) -> bool {
    Path::new(input.trim().trim_matches('"')).extension()
        .and_then(|e|e.to_str()).is_some_and(|e|e.eq_ignore_ascii_case("syparent"))
}

pub(super) fn reopen_parent(input: &str,cancel: &AtomicBool) -> io::Result<(ParentReceipt,Option<String>)> {
    use std::io::Read;
    let chosen=input.trim().trim_matches('"');
    if !is_parent_file(chosen) || chosen.starts_with(r"\\") || chosen.starts_with("//")
        || chosen.matches(':').count()>1
        || (chosen.contains(':') && chosen.as_bytes().get(1)!=Some(&b':')) {
        return Err(io::Error::other("enter a local .syparent filename or path"));
    }
    let path=Path::new(chosen);
    let path=if path.components().count()==1 {parent_directory().join(path)} else {path.to_owned()};
    let meta=std::fs::metadata(&path)?;
    if !meta.is_file() || meta.len()>MAX_PARENT_RECEIPT {
        return Err(io::Error::other("expected a regular signed parent receipt under 4 KB"));
    }
    let mut text=String::new();
    std::fs::File::open(path)?.take(MAX_PARENT_RECEIPT+1).read_to_string(&mut text)?;
    let (stored,note)=parse_parent_record(&text)?;
    let fresh=run_parent(stored.parent,cancel)?;
    if stored!=fresh {return Err(io::Error::other("record disagrees with fresh parent-only check"));}
    Ok((fresh,note))
}

pub(super) fn run(input: Inputs,cancel: &AtomicBool) -> io::Result<Receipt> {
    let a=input.source.to_string();
    let b=input.parent.to_string();
    let c=input.candidate.to_string();
    let lines=checked_rows(&[("SIGNAL_Y_SIGNED_MODE","witness"),("SIGNAL_Y_SIGNED_SOURCE",&a),
        ("SIGNAL_Y_SIGNED_PARENT",&b),("SIGNAL_Y_SIGNED_CANDIDATE",&c)],cancel)?;
    let mut rows=lines.iter().map(String::as_str);
    if rows.next()!=Some(format!("CASE|{a}|{b}|{c}").as_str()) { return Err(bad()); }
    let codes:Vec<_>=rows.next().ok_or_else(bad)?.split('|').collect();
    let ["CODES",sc,pc,cc]=codes.as_slice() else {return Err(bad());};
    let source_word=sc.parse::<u16>().map_err(|_|bad())?;
    let parent_word=pc.parse::<u16>().map_err(|_|bad())?;
    let candidate_word=cc.parse::<u16>().map_err(|_|bad())?;
    if (source_word as i16,parent_word as i16,candidate_word as i16)!=(input.source+121,input.parent+40,input.candidate+121)
       || source_word>242 || parent_word>80 || candidate_word>242 { return Err(bad()); }
    let projected=rows.next().and_then(|r|r.strip_prefix("PARENT|")).and_then(|v|v.parse::<i16>().ok())
        .filter(|v|*v==(input.candidate+121).rem_euclid(81)-40).ok_or_else(bad)?;
    let compatible=compatible_row(rows.next().ok_or_else(bad)?,input.parent).ok_or_else(bad)?;
    let should_form=input.source==input.candidate && input.parent==projected;
    let expected=format!("FORMED|{c}|{b}");
    let formed=match rows.next() {
        Some(r) if r==expected && should_form => true,
        Some("GATED") if !should_form => false,
        _ => return Err(bad()),
    };
    if rows.next()!=Some("DONE") || rows.next().is_some() {return Err(bad());}
    Ok(Receipt{input,source_word,parent_word,candidate_word,projected,compatible,formed})
}

#[cfg(test)]
mod tests {
    use super::{compatible_row,parent_input,parent_receipt,parent_record,parse_parent_record};

    #[test]
    fn parent_only_rejects_any_witness_verdict() {
        assert_eq!(parent_input("signed-parent 0"),Ok(0));
        for invalid in ["signed-parent 0 81","signed-parent 41","signed-parent"] {
            assert!(parent_input(invalid).is_err());
        }
        let rows=["PARENT_ONLY|0|40","COMPATIBLE|-81|0|81","GATED|NO_WITNESS","DONE"];
        assert!(parent_receipt(0,rows.into_iter()).is_ok());
        let mut changed=rows;
        changed[2]="FORMED|81|0";
        assert!(parent_receipt(0,changed.into_iter()).is_err());
        assert!(parent_receipt(1,rows.into_iter()).is_err());
        assert!(parent_receipt(0,rows.into_iter().chain(["FORMED|81|0"])).is_err());
    }

    #[test]
    fn saved_parent_record_never_accepts_an_added_witness() {
        let receipt=parent_receipt(0,["PARENT_ONLY|0|40","COMPATIBLE|-81|0|81","GATED|NO_WITNESS","DONE"].into_iter()).unwrap();
        let record=parent_record(&receipt,Some("original words\nFORMED|81|0")).unwrap();
        assert_eq!(parse_parent_record(&record).unwrap(),(receipt,Some("original words\nFORMED|81|0".into())));
        for changed in [record.replace("GATED|NO_WITNESS","FORMED|81|0"),
            record.replace("COMPATIBLE|-81|0|81","COMPATIBLE|0|81|81"),
            record.replace("DONE\n","SOURCE|81\nDONE\n"),
            format!("{}\u{001b}",record)] {
            assert!(parse_parent_record(&changed).is_err());
        }
    }

    #[test]
    fn signed_fiber_row_requires_all_three_exact_values() {
        assert_eq!(compatible_row("COMPATIBLE|-81|0|81",0),Some([-81,0,81]));
        assert_eq!(compatible_row("COMPATIBLE|-121|-40|41",-40),Some([-121,-40,41]));
        for row in ["COMPATIBLE|-81|0", "COMPATIBLE|-81|0|0",
            "COMPATIBLE|81|0|-81", "COMPATIBLE|-81|0|81|162",
            "COMPATIBLE|-81|0|80", "FORMED|-81|0|81"] {
            assert_eq!(compatible_row(row,0),None);
        }
        assert_eq!(compatible_row("COMPATIBLE|-81|0|81",1),None);
    }
}

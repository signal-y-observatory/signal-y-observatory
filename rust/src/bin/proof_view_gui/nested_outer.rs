use super::*;
use std::path::PathBuf;
use super::eventuality::{bind, fingerprint};

const HEADER: &str = "SIGNAL-Y-NESTED-OUTER v1";
const LIMIT: u64 = 256;

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct OuterPair {
    pub(super) mid_width: u8,
    pub(super) middle: u16,
    pub(super) outer_width: u8,
    pub(super) outer: u16,
}

pub(super) fn is_file(input: &str) -> bool {
    Path::new(input.trim().trim_matches('"')).extension().and_then(|x| x.to_str())
        .is_some_and(|x| x.eq_ignore_ascii_case("syouter"))
}

fn parse(data: &str) -> io::Result<OuterPair> {
    let bad = || io::Error::other("Expected only middle and outer observations in the .syouter receipt");
    if data.len() as u64 > LIMIT { return Err(bad()); }
    let mut lines = data.lines();
    if lines.next() != Some(HEADER) { return Err(bad()); }
    let word = |row: Option<&str>, field: &str| -> io::Result<(u8,u16)> {
        let (width,value) = row.and_then(|r| r.strip_prefix(field)).and_then(|r| r.split_once('|')).ok_or_else(bad)?;
        let width: u8 = width.parse().map_err(|_| bad())?;
        let value: u16 = value.parse().map_err(|_| bad())?;
        if !(1..=8).contains(&width) || value >= 3u16.pow(width.into()) { return Err(bad()); }
        Ok((width,value))
    };
    let (mid_width,middle) = word(lines.next(),"MIDDLE|")?;
    let (outer_width,outer) = word(lines.next(),"OUTER|")?;
    if outer_width >= mid_width || lines.next().is_some() { return Err(bad()); }
    Ok(OuterPair {mid_width,middle,outer_width,outer})
}

#[derive(Clone,Debug,PartialEq,Eq)]
pub(super) struct Observation {
    pair: OuterPair,
    file: PathBuf,
    bytes: Vec<u8>,
}
impl std::ops::Deref for Observation {
    type Target=OuterPair;
    fn deref(&self) -> &OuterPair { &self.pair }
}

fn read_bytes(path: &Path,limit: u64) -> io::Result<Vec<u8>> {
    let mut out=Vec::new();
    let meta=std::fs::metadata(path)?;
    if !meta.is_file() || meta.len()>limit {return Err(io::Error::other("Expected a bounded regular receipt file"));}
    std::fs::File::open(path)?.take(limit+1).read_to_end(&mut out)?;
    if out.len() as u64>limit {return Err(io::Error::other("Receipt exceeds its size limit"));}
    Ok(out)
}

pub(super) fn reopen(input: &str, cancel: &AtomicBool) -> io::Result<Observation> {
    let input = input.trim().trim_matches('"');
    if !is_file(input) || input.starts_with(r"\\") || input.starts_with("//")
        || input.matches(':').count()>1 || (input.contains(':') && input.as_bytes().get(1)!=Some(&b':')) {
        return Err(io::Error::other("Enter a local .syouter filename or path"));
    }
    let file = Path::new(input);
    let file = if file.components().count()==1 { repo_root().join(".lake/build/proof-view").join(file) } else { file.to_owned() };
    let mut data = String::new();
    let meta = std::fs::metadata(&file)?;
    if !meta.is_file() || meta.len() > LIMIT { return Err(io::Error::other("Expected a small regular .syouter file")); }
    std::fs::File::open(&file)?.take(LIMIT+1).read_to_string(&mut data)?;
    let pair = parse(&data)?;
    let base = repo_root().join(".lake/build/lib/lean/SignalY/ProofViewEventuality.olean");
    let nested = repo_root().join(".lake/build/lib/lean/SignalY/ProofViewNestedGate.olean");
    let before = fingerprint(&base)?;
    let nested_before = fingerprint(&nested)?;
    let m = pair.mid_width.to_string();
    let n = pair.outer_width.to_string();
    let mid = pair.middle.to_string();
    let outer = pair.outer.to_string();
    let vars = [("SIGNAL_Y_NEST_MODE","outer-only"),("SIGNAL_Y_NEST_MID_WIDTH",&*m),
        ("SIGNAL_Y_NEST_END_WIDTH",&*n),("SIGNAL_Y_NEST_RETAINED",&*mid),("SIGNAL_Y_NEST_TARGET",&*outer)];
    let (out,_) = run_checker(&["lean","--trust=0","tools/proof-view/reverse_nested.lean"],&vars,cancel)?;
    let stdout = String::from_utf8_lossy(&out.stdout);
    if !out.status.success() {
        return Err(io::Error::other(stdout.lines().find(|l|l.contains("error:")).unwrap_or("Lean outer-pair check failed")));
    }
    let bad = || io::Error::other("No exact outer-only verdict from Lean");
    let mut rows = stdout.lines().filter_map(|line|line.split_once("SYNEST|").map(|(_,r)|r.trim()));
    let base_path = rows.next().and_then(|r|r.strip_prefix("ARTIFACT|")).ok_or_else(bad)?;
    let nested_path = rows.next().and_then(|r|r.strip_prefix("ARTIFACT|")).ok_or_else(bad)?;
    if rows.next()!=Some(format!("OUTER_ONLY|{m}|{mid}|{n}|{outer}").as_str())
        || rows.next()!=Some("GATED|MISSING_INNER") || rows.next()!=Some("DONE") || rows.next().is_some() {
        return Err(bad());
    }
    bind(&before,Path::new(base_path),&fingerprint(&base)?)?;
    bind(&nested_before,Path::new(nested_path),&fingerprint(&nested)?)?;
    if cancel.load(Ordering::Relaxed) { return Err(io::Error::new(io::ErrorKind::Interrupted,"Outer-pair check cancelled")); }
    if read_bytes(&file,LIMIT)? != data.as_bytes() {
        return Err(io::Error::other("Outer receipt changed during recheck"));
    }
    Ok(Observation {pair,file,bytes:data.into_bytes()})
}

#[derive(Debug)]
pub(super) struct Attached {
    pub(super) source: u16,
    pub(super) held: u8,
    pub(super) receipt: String,
    file: PathBuf,
    bytes: Vec<u8>,
}

pub(super) fn attach(pair: &OuterPair, input: &str,cancel: &AtomicBool) -> io::Result<Attached> {
    let chosen = input.trim().trim_matches('"');
    let bad = || io::Error::other("Enter a local checked eventuality .txt receipt");
    if chosen.starts_with(r"\\") || chosen.starts_with("//") || chosen.matches(':').count()>1
        || (chosen.contains(':') && chosen.as_bytes().get(1)!=Some(&b':')) {
        return Err(bad());
    }
    let path = Path::new(chosen);
    let path = if path.components().count()==1 { repo_root().join(".lake/build/proof-view").join(path) }
        else { repo_root().join(path) };
    if !path.extension().and_then(|e| e.to_str()).is_some_and(|e|e.eq_ignore_ascii_case("txt")) {
        return Err(bad());
    }
    let snapshot = || -> io::Result<Vec<u8>> {
        let mut bytes = Vec::new();
        let meta = std::fs::metadata(&path)?;
        if !meta.is_file() || meta.len()>4096 { return Err(bad()); }
        std::fs::File::open(&path)?.take(4097).read_to_end(&mut bytes)?;
        if bytes.len()>4096 { return Err(bad()); }
        Ok(bytes)
    };
    let before = snapshot()?;
    let replayed = eventuality::reopen(&path,cancel)?;
    let source = eventuality::attach_first_move(&replayed,(pair.mid_width,pair.middle),(pair.outer_width,pair.outer),cancel)?;
    if before != snapshot()? { return Err(io::Error::other("The inner receipt changed during the check")); }
    Ok(Attached {source, held:replayed.input.pin, receipt:path.file_name().ok_or_else(bad)?.to_string_lossy().into_owned(), file:path, bytes:before})
}

const JOIN_HEADER: &str="SIGNAL-Y-NESTED-JOIN v1";

pub(super) fn is_join(input: &str) -> bool {
    Path::new(input.trim().trim_matches('"')).extension().and_then(|e|e.to_str())
        .is_some_and(|e|e.eq_ignore_ascii_case("syjoin"))
}

fn pin_file(path: &Path, limit:u64, observed: &[u8]) -> io::Result<(String,String)> {
    let root=repo_root().canonicalize()?;
    let resolved=path.canonicalize()?;
    let bad=||io::Error::other("Join addresses must name receipts within this checkout");
    let rel=resolved.strip_prefix(root).map_err(|_|bad())?.to_str().ok_or_else(bad)?;
    let rel=rel.replace('\\',"/");
    if rel.chars().any(char::is_control) {return Err(bad());}
    if read_bytes(&path,limit)?!=observed {return Err(io::Error::other("A receipt changed since the live check"));}
    let digest=eventuality::sha256(&path)?;
    if read_bytes(&path,limit)?!=observed {return Err(io::Error::other("A receipt changed while being pinned"));}
    Ok((rel,digest))
}

pub(super) fn save_join(outer:&Observation,inner:&Attached) -> io::Result<String> {
    let (outer_path,outer_hash)=pin_file(&outer.file,LIMIT,&outer.bytes)?;
    let (inner_path,inner_hash)=pin_file(&inner.file,4096,&inner.bytes)?;
    let dir=repo_root().join(".lake/build/proof-view");
    std::fs::create_dir_all(&dir)?;
    let stamp=std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).map_err(io::Error::other)?.as_nanos();
    let name=format!("nested-join-{}-{stamp}.syjoin",std::process::id());
    let path=dir.join(&name);
    let mut file=OpenOptions::new().write(true).create_new(true).open(&path)?;
    use std::io::Write;
    let result=write!(file,"{JOIN_HEADER}\nouter={outer_path}\nouter_sha256={outer_hash}\ninner={inner_path}\ninner_sha256={inner_hash}\n")
        .and_then(|_|file.sync_all());
    drop(file);
    if let Err(err)=result {let _=std::fs::remove_file(&path);return Err(err);}
    Ok(name)
}

fn resolve_pin(address: &str, ext:&str) -> io::Result<PathBuf> {
    use std::path::Component;
    let bad=||io::Error::other("Invalid or unavailable receipt address in saved join");
    let file=Path::new(address);
    if file.components().any(|part|!matches!(part,Component::Normal(_))) ||
        address.contains(':') || address.contains('\\') || address.chars().any(char::is_control) ||
        file.extension().and_then(|e|e.to_str()).is_none_or(|e|!e.eq_ignore_ascii_case(ext)) {
        return Err(bad());
    }
    let root=repo_root();
    let file=root.join(file);
    let resolved=file.canonicalize().map_err(|_|bad())?;
    if !resolved.starts_with(root.canonicalize()?) {return Err(bad());}
    Ok(file)
}

pub(super) fn reopen_join(input:&str,cancel:&AtomicBool) -> io::Result<(Observation,Attached)> {
    let chosen=input.trim().trim_matches('"');
    let bad=||io::Error::other("Invalid local .syjoin record");
    if !is_join(chosen) || chosen.starts_with(r"\\") || chosen.starts_with("//") ||
        chosen.matches(':').count()>1 || (chosen.contains(':') && chosen.as_bytes().get(1)!=Some(&b':')) {return Err(bad());}
    let file=Path::new(chosen);
    let file=if file.components().count()==1 {repo_root().join(".lake/build/proof-view").join(file)} else {file.to_owned()};
    let bytes=read_bytes(&file,4096)?;
    let text=std::str::from_utf8(&bytes).map_err(io::Error::other)?;
    let fields:Vec<_>=text.lines().collect();
    let [JOIN_HEADER,outer,outer_hash,inner,inner_hash]=fields.as_slice() else {return Err(bad());};
    let outer=resolve_pin(outer.strip_prefix("outer=").ok_or_else(bad)?,"syouter")?;
    let inner=resolve_pin(inner.strip_prefix("inner=").ok_or_else(bad)?,"txt")?;
    let outer_hash=outer_hash.strip_prefix("outer_sha256=").ok_or_else(bad)?;
    let inner_hash=inner_hash.strip_prefix("inner_sha256=").ok_or_else(bad)?;
    let check=|path:&Path, expected:&str, label:&str| -> io::Result<()> {
        if eventuality::sha256(path)?!=expected {
            return Err(io::Error::other(format!("Saved {label} receipt digest does not match; no substitution")));
        }
        Ok(())
    };
    check(&outer,outer_hash,"outer")?;
    check(&inner,inner_hash,"inner")?;
    let outer=reopen(outer.to_str().ok_or_else(bad)?,cancel)?;
    let attached=attach(&outer,inner.to_str().ok_or_else(bad)?,cancel)?;
    if pin_file(&outer.file,LIMIT,&outer.bytes)?.1!=outer_hash
        || pin_file(&attached.file,4096,&attached.bytes)?.1!=inner_hash
        || read_bytes(&file,4096)?!=bytes {
        return Err(io::Error::other("Saved join or linked receipts changed during the recheck"));
    }
    Ok((outer,attached))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn outer_receipt_cannot_supply_an_inner_witness() {
        let valid = "SIGNAL-Y-NESTED-OUTER v1\nMIDDLE|4|40\nOUTER|3|13\n";
        assert_eq!(parse(valid).unwrap(), OuterPair{mid_width:4,middle:40,outer_width:3,outer:13});
        for changed in [format!("{valid}SOURCE|5|202\n"),format!("{valid}PROVED\n"),
            valid.replace("OUTER|3|13","OUTER|4|13"),valid.replace("MIDDLE|4|40","MIDDLE|4|81")] {
            assert!(parse(&changed).is_err());
        }
    }
}

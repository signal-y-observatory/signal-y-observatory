//! This is one evidence-bound handoff, not a general certificate loader.
use super::{eventuality::sha256,repo_root,run_checker};
use std::{fs,io::{Read,Write},path::{Component,Path,PathBuf},sync::atomic::AtomicBool,
    time::{Duration,SystemTime,UNIX_EPOCH}};

pub(super) const NAME: &str = "SignalY.TraceworkBOnly.Concrete.exactCertificate";
pub(super) const TABLE_SHA: &str = "9e5aa4a5bf8ac64e02a6a3222561aca68193ce9ba346814556ac548100e90462";
pub(super) const SOURCE_HASHES: [(&str,&str);2] = [
    ("work/arc_like_maze/cyclic_action_continuation.py","48bddf04c39cdb131c38c583f858f4b3d5d0795365f857e3f17d200732487ffe"),
    ("network/tests/test_arc_like_cyclic_action_continuation.py","f1e867163b59fe4606f2570265ec0c7aaa0c4636e7bc656ad82d806d3199ad63"),
];
const LEAN: &str = "SignalY/TraceworkBOnlyConcrete.lean";
const TABLE_FILES: [(&str,&str);4] = [
    (LEAN,"e8c0fbf664aa5075d165294aeb514158e481ced35819af40b860067ad8c8ed65"),
    ("SignalY/TraceworkBOnlyObligation.lean","c6680afd27f6902a5e6de727216f988ee23097e6711f97752d7823674c67ba85"),
    ("tools/proof-view/reports/tracework-b-only-81.tsv",TABLE_SHA),
    ("tools/proof-view/reports/tracework-b-only-81.receipt.json","ed1f43217440bd7e5e2e4fb6f1c940edbb1ba013db4fed7133d8f1cd01e9ffa0"),
];

fn require_hash(root: &Path,relative: &str,expected: &str) -> Result<(),String> {
    let root = root.canonicalize().map_err(|e|e.to_string())?;
    let path = root.join(relative);
    if !std::fs::symlink_metadata(&path).is_ok_and(|m|m.is_file() && m.len()<=2_000_000) {
        return Err(format!("Missing or oversized evidence: {relative}"));
    }
    let canonical = path.canonicalize().map_err(|e|e.to_string())?;
    if !canonical.starts_with(&root) { return Err(format!("Evidence leaves the repository: {relative}")); }
    if sha256(&canonical).ok().as_deref()!=Some(expected) {
        return Err(format!("Evidence digest mismatch: {relative}"));
    }
    Ok(())
}

const TRACEWORK_REVISION: &str = "19839dfdf6a5a37a6bd2cd51fc37cf1f017f3d9d";
const OLEAN: &str = ".lake/build/lib/lean/SignalY/TraceworkBOnlyObligation.olean";
const RECEIPT_DIR: &str = ".lake/build/proof-view";

pub(super) struct HistoricalReceipt {
    pub(super) name: String,
    pub(super) text: String,
    pub(super) offset: usize,
}

/// A historical view checks the file format only. It never admits a proof.
pub(super) fn open_history(chosen: &str) -> Result<HistoricalReceipt,String> {
    let chosen = chosen.trim().trim_matches('"');
    let input = Path::new(chosen);
    let bad = || "Use a saved receipt filename or a regular local .txt path.".to_owned();
    if chosen.starts_with(r"\\") || chosen.starts_with("//") ||
        !input.extension().and_then(|s|s.to_str()).is_some_and(|s|s.eq_ignore_ascii_case("txt"))
    { return Err(bad()); }
    let path = if input.is_absolute() { input.to_owned() }
    else if input.components().count()==1 && matches!(input.components().next(),Some(Component::Normal(_))) {
        repo_root().join(RECEIPT_DIR).join(input)
    } else { return Err(bad()); };
    if !fs::symlink_metadata(&path).is_ok_and(|m|m.is_file()) { return Err(bad()); }
    let mut text = String::new();
    fs::File::open(&path).map_err(|e|e.to_string())?.take(32_769)
        .read_to_string(&mut text).map_err(|e|e.to_string())?;
    let mut lines = text.lines();
    let name = format!("certificate={NAME}");
    if text.len()>32_768 || lines.next()!=Some("signal-y-tracework-lean-receipt-v1")
        || lines.next()!=Some(name.as_str())
        || lines.next()!=Some("result=PROVED_EXPORTED_FINITE_TABLES_ONLY")
    { return Err("Not a saved Tracework B-only check receipt.".into()); }
    Ok(HistoricalReceipt {name:path.file_name().unwrap_or_default().to_string_lossy().into_owned(),text,offset:0})
}

pub(super) struct Verdict {
    pub(super) elapsed: Duration,
    checked_unix_ms: u128,
    build: Vec<(&'static str,String)>,
}

fn build_digests() -> Result<Vec<(&'static str,String)>,String> {
    let root = repo_root();
    let mut records = Vec::new();
    for (relative,mandatory) in [
        ("lean-toolchain",true),(OLEAN,true),
        (".lake/build/lib/lean/SignalY/TraceworkBOnlyObligation.olean.server",false),
        (".lake/build/lib/lean/SignalY/TraceworkBOnlyObligation.olean.private",false),
    ] {
        let path = root.join(relative);
        if !mandatory && !path.try_exists().map_err(|e|e.to_string())? { continue; }
        let sha = sha256(&path).map_err(|_|format!("Cannot fingerprint Lean input: {relative}"))?;
        records.push((relative,sha));
    }
    Ok(records)
}

impl Verdict {
    pub(super) fn save(&self) -> Result<PathBuf,String> {
        let stamp = SystemTime::now().duration_since(UNIX_EPOCH).map_err(|e|e.to_string())?.as_nanos();
        let dir = repo_root().join(RECEIPT_DIR);
        fs::create_dir_all(&dir).map_err(|e|e.to_string())?;
        let path = dir.join(format!("tracework-b-only-lean-{}-{stamp}.txt",std::process::id()));
        let mut file = fs::OpenOptions::new().create_new(true).write(true).open(&path).map_err(|e|e.to_string())?;
        let result = (|| -> std::io::Result<()> {
            writeln!(file,"signal-y-tracework-lean-receipt-v1")?;
            writeln!(file,"certificate={NAME}\nresult=PROVED_EXPORTED_FINITE_TABLES_ONLY\naxioms=propext\ntrust=0")?;
            writeln!(file,"tracework_revision={TRACEWORK_REVISION}\ntable_sha256={TABLE_SHA}\nchecked_unix_ms={}\nelapsed_ms={}",self.checked_unix_ms,self.elapsed.as_millis())?;
            for (path,sha) in SOURCE_HASHES { writeln!(file,"matched_source_sha256={sha}\t{path}")?; }
            for (path,sha) in TABLE_FILES { writeln!(file,"matched_evidence_sha256={sha}\t{path}")?; }
            for (path,sha) in &self.build { writeln!(file,"lean_input_sha256={sha}\t{path}")?; }
            writeln!(file,"scope=Historical check of the exact exported tables. Not a new Lean check when read. Does not prove Python or simultaneous A/B conjugacy.")?;
            file.sync_all()
        })();
        drop(file);
        if let Err(err) = result {
            let _ = fs::remove_file(&path);
            return Err(err.to_string());
        }
        Ok(path)
    }
}

pub(super) fn check(source: &Path,cancel: &AtomicBool) -> Result<Verdict,String> {
    let binding = || {
        for (path,sha) in SOURCE_HASHES { require_hash(source,path,sha)?; }
        for (path,sha) in TABLE_FILES { require_hash(&repo_root(),path,sha)?; }
        Ok::<(),String>(())
    };
    binding()?;
    let build = build_digests()?;
    let (output,elapsed) = run_checker(&["lean","--trust=0",LEAN],&[],cancel).map_err(|e|e.to_string())?;
    let audit = format!("'{NAME}' depends on axioms: [propext]");
    let stdout = String::from_utf8_lossy(&output.stdout);
    if !output.status.success() || !stdout.lines().any(|line|line.trim()==audit) {
        return Err("Lean certificate or axiom audit did not pass. Build the obligation module and retry.".into());
    }
    binding()?;
    if build_digests()? != build { return Err("Lean inputs changed during checking; no receipt.".into()); }
    let checked_unix_ms = SystemTime::now().duration_since(UNIX_EPOCH).map_err(|e|e.to_string())?.as_millis();
    Ok(Verdict {elapsed,checked_unix_ms,build})
}

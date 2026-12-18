use super::Bundle;
use std::collections::BTreeMap;

use super::*;
use std::{fs, path::PathBuf, time::{SystemTime, UNIX_EPOCH}};

const RECEIPTS: &str = ".lake/build/proof-view";
const CLASSIFICATION: &str = "classification=live Lean route; no earlier replay PASS inherited";
const LEGACY_SCHEMA: &str = "schema=signal-y-eventuality-run-v1";
const SCHEMA: &str = "schema=signal-y-eventuality-run-v2";
const WIDTH_ROUTE: &str = "width-v1:";
const MAX_RECEIPT_BYTES: u64 = 4096;
const MODULE: &str = "SignalY.ProofViewEventuality";
const ARTIFACT: &str = ".lake/build/lib/lean/SignalY/ProofViewEventuality.olean";

#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) struct Fingerprint { path: PathBuf, sha: String, server: Option<String>, private: Option<String> }

pub(super) fn sha256(path: &Path) -> io::Result<String> {
    #[cfg(windows)]
    let out = Command::new("powershell.exe")
        .args(["-NoProfile", "-NonInteractive", "-Command",
            "$ErrorActionPreference='Stop'; (Get-FileHash -Algorithm SHA256 -LiteralPath $env:SIGNAL_Y_HASH_FILE).Hash"])
        .env("SIGNAL_Y_HASH_FILE", path)
        .creation_flags(0x08000000)
        .output()?;
    #[cfg(not(windows))]
    let out = Command::new("sha256sum").arg("--").arg(path).output()?;
    let text = std::str::from_utf8(&out.stdout).map_err(io::Error::other)?;
    let sha = text.split_whitespace().next().unwrap_or_default();
    if !out.status.success() || sha.len() != 64 || !sha.bytes().all(|b| b.is_ascii_hexdigit()) {
        return Err(io::Error::other("could not fingerprint the compiled eventuality artifact"));
    }
    Ok(sha.to_ascii_lowercase())
}

#[cfg(windows)]
use std::os::windows::process::CommandExt;

pub(super) fn fingerprint(expected: &Path) -> io::Result<Fingerprint> {
    let part = |ext| {
        let file = expected.with_extension(ext);
        if file.try_exists()? { sha256(&file).map(Some) } else { Ok(None) }
    };
    Ok(Fingerprint { path: expected.canonicalize()?, sha: sha256(expected)?,
        server: part("olean.server")?, private: part("olean.private")? })
}

pub(super) fn bind(before: &Fingerprint, reported: &Path, after: &Fingerprint) -> io::Result<()> {
    if before.path != reported.canonicalize()? || before != after {
        return Err(io::Error::other("eventuality artifact did not match before and after the Lean run; no receipt"));
    }
    Ok(())
}

fn write_receipt(dir: &Path, hash: &Fingerprint, route: &str, rows: &str) -> io::Result<PathBuf> {
    fs::create_dir_all(dir)?;
    let stamp = SystemTime::now().duration_since(UNIX_EPOCH).map_err(io::Error::other)?.as_nanos();
    let file = dir.join(format!("eventuality-run-{}-{stamp}.txt",std::process::id()));
    let mut out = OpenOptions::new().write(true).create_new(true).open(&file)?;
    let result = write!(out, "{SCHEMA}\nmodule={MODULE}\nartifact={ARTIFACT}\nsha256={}\nserver_sha256={}\nprivate_sha256={}\n{CLASSIFICATION}\nroute_id={route}\n\n{rows}\n",
        hash.sha, hash.server.as_deref().unwrap_or("none"), hash.private.as_deref().unwrap_or("none")).and_then(|_| out.sync_all());
    drop(out);
    if let Err(err) = result { let _ = fs::remove_file(&file); return Err(err); }
    Ok(file)
}

pub(super) const STEP: &str = "SignalY.ProofView.Eventuality.step_from";
pub(super) const CARRY: &str = "SignalY.ProofView.Eventuality.carry_witness";
pub(super) const SAME: &str = "SignalY.ProofView.Eventuality.step_preserves_endpoint";
pub(super) const END: &str = "SignalY.ProofView.Eventuality.direct_endpoint";
#[derive(Clone,Copy,PartialEq,Eq,PartialOrd,Ord)]
pub(super) struct Inputs { pub(super) source: u16, pub(super) pin: u8, pub(super) budget: u8, pub(super) width: u8 }
#[derive(Clone)]
pub(super) struct Run { pub(super) input: Inputs, pub(super) outcome: Outcome, pub(super) elapsed: Duration, pub(super) sha: String, pub(super) receipt: PathBuf, pub(super) reopened: bool, artifact: Fingerprint }
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(super) struct Step { pub(super) from: u16, pub(super) to: u16, pub(super) from_width: u8, pub(super) to_width: u8 }
#[derive(Clone, PartialEq, Eq)]
pub(super) enum Outcome { Reached(Vec<Step>), Gated { projected: u8 } }

// This names the shape, not the witness, displacement, or Lean build.
fn width_route(input: Inputs, outcome: &Outcome) -> String {
    match outcome {
        Outcome::Gated {..} => format!("{WIDTH_ROUTE}gated:{}",input.width),
        Outcome::Reached(steps) => {
            let mut id = format!("{WIDTH_ROUTE}{}",input.width);
            for step in steps { id.push_str(&format!("-{}",step.to_width)); }
            id
        }
    }
}

fn read_route(id: &str, input: Inputs) -> io::Result<String> {
    let bad = || io::Error::other("Invalid width route identifier");
    let body = id.strip_prefix(WIDTH_ROUTE).ok_or_else(bad)?;
    if body == format!("gated:{}",input.width) { return Ok(id.into()); }
    if body.len() > 15 { return Err(bad()); }
    let widths: Vec<_> = body.split('-').map(|width| match width.as_bytes() {
        [n @ b'1'..=b'8'] => Ok(n-b'0'),
        _ => Err(bad()),
    }).collect::<io::Result<_>>()?;
    if widths.first()!=Some(&input.width) || widths.last()!=Some(&1)
        || widths.len()>usize::from(input.budget)+1 || widths.windows(2).any(|w|w[0]<=w[1]) {
        return Err(bad());
    }
    Ok(id.into())
}

fn require_route(saved: &str, input: Inputs, observed: &Outcome) -> io::Result<()> {
    let live = width_route(input,observed);
    if live != saved {
        return Err(io::Error::other(format!("{} width route differs: saved {saved}; Lean returned {live}",input_label(input))));
    }
    Ok(())
}

fn capacity(width: u8) -> u16 { 3u16.pow(width.into()) }
pub(super) fn inputs(text: &str) -> Result<Inputs,String> {
    let p: Vec<_> = text.split_whitespace().collect();
    let err = || "Enter B (0-2), witness A, optional steps (1-7) and width (2-8). Example: 1 202 3 5.".to_owned();
    if !(2..=4).contains(&p.len()) { return Err(err()); }
    let pin = p[0].parse::<u8>().ok().filter(|n|*n<3).ok_or_else(err)?;
    let budget = p.get(2).copied().unwrap_or("2").parse::<u8>().ok().filter(|n|(1..=7).contains(n)).ok_or_else(err)?;
    let width = p.get(3).copied().unwrap_or("3").parse::<u8>().ok().filter(|n|(2..=8).contains(n)).ok_or_else(err)?;
    let source = p[1].parse::<u16>().ok().filter(|n|*n<capacity(width)).ok_or_else(|| format!("Witness A must fit {width} trits (0-{}).",capacity(width)-1))?;
    Ok(Inputs {source,pin,budget,width})
}

fn parse(text: &str, input: Inputs) -> io::Result<(Outcome, &str)> {
    let err = || io::Error::other("Lean did not return a complete, continuous run for this held eventuality");
    let Inputs {source,pin,budget,width} = input;
    let mut rows = text.lines().filter_map(|l|l.split_once("SYEVT|").map(|(_,r)|r.trim()));
    let artifact = rows.next().and_then(|r|r.strip_prefix("ARTIFACT|")).filter(|p| Path::new(p).is_absolute()).ok_or_else(err)?;
    if rows.next() != Some("ADMITTED") || rows.next() != Some(format!("RUN|{source}|{pin}|{budget}|{width}").as_str()) {
        return Err(err());
    }
    let mut row = rows.next().ok_or_else(err)?;
    let outcome = if let Some(projected) = row.strip_prefix("GATED|") {
        let n = projected.parse::<u8>().ok().filter(|n|*n<3 && *n!=pin).ok_or_else(err)?;
        Outcome::Gated { projected:n }
    } else {
        let mut steps = Vec::new();
        let mut w = width;
        let mut value = source;
        for left in (1..=budget).rev() {
            if w == 1 { break; }
            let next = if left == 1 { 1 } else { w-1 };
            let p: Vec<_> = row.split('|').collect();
            let ["STEP",n,k,a,b,STEP] = p.as_slice() else { return Err(err()); };
            let (Ok(from_width),Ok(to_width)) = (n.parse::<u8>(),k.parse::<u8>()) else { return Err(err()); };
            if (from_width,to_width) != (w,next) {
                let step = steps.len()+1;
                return Err(io::Error::other(format!(
                    "Traversal width differs at step {step}: expected {w} -> {next}; Lean returned {from_width} -> {to_width}"
                )));
            }
            if a.parse::<u16>() != Ok(value) { return Err(err()); }
            let to = b.parse::<u16>().ok().filter(|m|*m<capacity(next)).ok_or_else(err)?;
            steps.push(Step { from:value,to,from_width:w,to_width:next });
            value = to; w = next;
            row = rows.next().ok_or_else(err)?;
        }
        if w != 1 || value != u16::from(pin) || row != format!("AT|{pin}") { return Err(err()); }
        Outcome::Reached(steps)
    };
    if rows.next() != Some("DONE") || rows.next().is_some() { return Err(err()); }
    Ok((outcome, artifact))
}

struct Checked { outcome: Outcome, elapsed: Duration, artifact: Fingerprint, rows: String }

fn check(input: Inputs, cancel: &AtomicBool, before: Fingerprint) -> io::Result<Checked> {
    let a = input.source.to_string();
    let b = input.pin.to_string();
    let n = input.budget.to_string();
    let w = input.width.to_string();
    let expected = repo_root().join(ARTIFACT);
    let (out,elapsed) = run_checker(&["lean","--trust=0","tools/proof-view/eventuality_run.lean"],
        &[("SIGNAL_Y_EVENTUAL_WITNESS",&a),("SIGNAL_Y_EVENTUAL_RESULT",&b),
          ("SIGNAL_Y_EVENTUAL_BUDGET",&n),("SIGNAL_Y_EVENTUAL_WIDTH",&w),("SIGNAL_Y_EVENTUAL_WITHHOLD","0")],cancel)?;
    let text = String::from_utf8_lossy(&out.stdout);
    if !out.status.success() {
        let detail = text.lines().find(|l|l.contains("error:")).unwrap_or("no Lean run receipt");
        return Err(io::Error::other(format!("Eventuality check failed: {detail}")));
    }
    let (outcome, reported) = parse(&text,input)?;
    let after = fingerprint(&expected)?;
    bind(&before,Path::new(reported),&after)?;
    if cancel.load(Ordering::Relaxed) { return Err(io::Error::new(io::ErrorKind::Interrupted,"run cancelled; no receipt")); }
    let rows = text.lines().filter_map(|line|line.split_once("SYEVT|").map(|(_, row)|row.trim()))
        .filter(|row|!row.starts_with("ARTIFACT|")).map(|row|format!("SYEVT|{row}")).collect::<Vec<_>>().join("\n");
    Ok(Checked { outcome, elapsed, artifact: before, rows })
}

impl Checked {
    fn finish(self, input: Inputs, receipt: PathBuf, reopened: bool) -> Run {
        Run { input, outcome: self.outcome, elapsed: self.elapsed, sha: self.artifact.sha.clone(), receipt, reopened, artifact: self.artifact }
    }
}

pub(super) fn run(input: Inputs, cancel: &AtomicBool) -> io::Result<Run> {
    let checked = check(input,cancel,fingerprint(&repo_root().join(ARTIFACT))?)?;
    let receipt = write_receipt(&repo_root().join(RECEIPTS), &checked.artifact, &width_route(input,&checked.outcome), &checked.rows)?;
    Ok(checked.finish(input,receipt,false))
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum CandidateVerdict { Formed, NotRetained, WrongParent }

pub(super) fn recheck_candidate(run: &Run, index: usize, candidate: u16,
    cancel: &AtomicBool) -> io::Result<CandidateVerdict> {
    let Outcome::Reached(steps) = &run.outcome else {
        return Err(io::Error::other("No reached route for a reverse recheck."));
    };
    let step = steps.get(index).ok_or_else(|| io::Error::other("No held step."))?;
    if candidate >= capacity(step.from_width) {
        return Err(io::Error::other(format!("Candidate must fit width {}.",step.from_width)));
    }
    run.require_current_artifact()?;
    let vals = [run.input.source.to_string(),run.input.pin.to_string(),(index+1).to_string(),
        step.from_width.to_string(),step.to_width.to_string(),step.from.to_string(),
        step.to.to_string(),candidate.to_string()];
    let names = ["SIGNAL_Y_REV_A","SIGNAL_Y_REV_B","SIGNAL_Y_REV_INDEX","SIGNAL_Y_REV_WIDTH",
        "SIGNAL_Y_REV_NEXT","SIGNAL_Y_REV_FROM","SIGNAL_Y_REV_TO","SIGNAL_Y_REV_CANDIDATE"];
    let args: Vec<_> = names.into_iter().zip(vals.iter().map(String::as_str)).collect();
    let (out,_) = run_checker(&["lean","--trust=0","tools/proof-view/reverse_candidate.lean"],&args,cancel)?;
    let text = String::from_utf8_lossy(&out.stdout);
    let bad = || io::Error::other("Lean did not return a complete verdict for the exact held move.");
    if !out.status.success() {
        return Err(io::Error::other(text.lines().find(|l|l.contains("error:")).unwrap_or("Reverse check failed.")));
    }
    let mut rows = text.lines().filter_map(|l|l.split_once("SYREV|").map(|(_,r)|r.trim()));
    let artifact = rows.next().and_then(|r|r.strip_prefix("ARTIFACT|")).ok_or_else(bad)?;
    if rows.next() != Some(format!("CASE|{}",vals.join("|")).as_str()) { return Err(bad()); }
    let formed = format!("FORMED|{candidate}");
    let verdict = match rows.next() {
        Some(row) if row == formed && candidate == step.from => CandidateVerdict::Formed,
        Some("GATED|NOT_RETAINED") if candidate != step.from => CandidateVerdict::NotRetained,
        Some("GATED|WRONG_PARENT") if candidate == step.from => CandidateVerdict::WrongParent,
        _ => return Err(bad()),
    };
    if rows.next()!=Some("DONE") || rows.next().is_some() { return Err(bad()); }
    bind(&run.artifact,Path::new(artifact),&fingerprint(&repo_root().join(ARTIFACT))?)?;
    if cancel.load(Ordering::Relaxed) { return Err(io::Error::new(io::ErrorKind::Interrupted,"recheck cancelled")); }
    Ok(verdict)
}

pub(super) fn recheck_withheld(run: &Run, index: usize, cancel: &AtomicBool) -> io::Result<String> {
    let Outcome::Reached(steps) = &run.outcome else { return Err(io::Error::other("No reached route.")); };
    if index>=steps.len() { return Err(io::Error::other("No held move to withhold.")); }
    run.require_current_artifact()?;
    let i=(index+1).to_string();
    let a=run.input.source.to_string();
    let b=run.input.pin.to_string();
    let n=run.input.budget.to_string();
    let w=run.input.width.to_string();
    let (out,_) = run_checker(&["lean","--trust=0","tools/proof-view/eventuality_run.lean"],
        &[("SIGNAL_Y_EVENTUAL_WITNESS",&a),("SIGNAL_Y_EVENTUAL_RESULT",&b),("SIGNAL_Y_EVENTUAL_BUDGET",&n),
          ("SIGNAL_Y_EVENTUAL_WIDTH",&w),("SIGNAL_Y_EVENTUAL_WITHHOLD",&i)],cancel)?;
    let stdout = String::from_utf8_lossy(&out.stdout);
    let bad = ||io::Error::other("Lean did not return the exact held prefix.");
    if !out.status.success() {
        return Err(io::Error::other(stdout.lines().find(|l|l.contains("error:")).unwrap_or("Prefix recheck failed.")));
    }
    let mut rows = stdout.lines().filter_map(|l|l.split_once("SYEVT|").map(|(_,r)|r.trim()));
    let artifact=rows.next().and_then(|r|r.strip_prefix("ARTIFACT|")).ok_or_else(bad)?;
    if rows.next()!=Some("ADMITTED") || rows.next()!=Some(format!("RUN|{a}|{b}|{n}|{w}").as_str()){return Err(bad());}
    let mut prefix=vec![a];
    for step in &steps[..index] {
        let expected=format!("STEP|{}|{}|{}|{}|{STEP}",step.from_width,step.to_width,step.from,step.to);
        if rows.next()!=Some(expected.as_str()) { return Err(bad()); }
        prefix.push(step.to.to_string());
    }
    let expected=format!("WITHHELD|{i}|{}",prefix.join(","));
    if rows.next()!=Some(expected.as_str()) || rows.next()!=Some("DONE") || rows.next().is_some() { return Err(bad()); }
    bind(&run.artifact,Path::new(artifact),&fingerprint(&repo_root().join(ARTIFACT))?)?;
    if cancel.load(Ordering::Relaxed) { return Err(io::Error::new(io::ErrorKind::Interrupted,"prefix recheck cancelled")); }
    Ok(prefix.join(" -> "))
}

pub(super) fn recheck_nested(run: &Run, index: usize, candidate: Option<u16>, cancel: &AtomicBool) -> io::Result<bool> {
    let Outcome::Reached(steps) = &run.outcome else { return Err(io::Error::other("No reached route.")); };
    let pair = index.checked_sub(1).and_then(|start|steps.get(start..=index))
        .ok_or_else(||io::Error::other("Hold the second of two adjacent moves."))?;
    let (a,b) = (&pair[0],&pair[1]);
    if (a.to,a.to_width)!=(b.from,b.from_width) {
        return Err(io::Error::other("The held moves do not share an exact intermediate word and width."));
    }
    check_nested_join(run,index,a,(b.to_width,b.to),candidate,cancel)
}

pub(super) fn attach_first_move(run: &Run, middle: (u8,u16), outer: (u8,u16), cancel: &AtomicBool) -> io::Result<u16> {
    let Outcome::Reached(steps) = &run.outcome else { return Err(io::Error::other("No reached route in the inner receipt.")); };
    let first = steps.first().ok_or_else(||io::Error::other("No checked first move in the inner receipt."))?;
    if !run.reopened || (first.from_width,first.from)!=(run.input.width,run.input.source) {
        return Err(io::Error::other("The inner receipt must freshly check its exact first move."));
    }
    if (first.to_width,first.to)!=middle {
        return Err(io::Error::other("The checked inner move does not end at the outer receipt's exact middle word and width."));
    }
    if !check_nested_join(run,1,first,outer,Some(first.to),cancel)? {
        return Err(io::Error::other("Lean did not close the attached pair."));
    }
    Ok(first.from)
}

fn check_nested_join(run: &Run,index: usize,a: &Step,outer: (u8,u16),candidate: Option<u16>,cancel: &AtomicBool) -> io::Result<bool> {
    let missing = candidate.is_none();
    let candidate = candidate.unwrap_or(a.to);
    if candidate>=capacity(a.to_width) {
        return Err(io::Error::other("Candidate must fit the held intermediate width."));
    }
    run.require_current_artifact()?;
    let nested = repo_root().join(".lake/build/lib/lean/SignalY/ProofViewNestedGate.olean");
    let before = fingerprint(&nested).map_err(|_|io::Error::other("Build SignalY.ProofViewNestedGate first."))?;
    let vals = [run.input.source.to_string(),run.input.pin.to_string(),(index+1).to_string(),
        a.from_width.to_string(),a.to_width.to_string(),outer.0.to_string(),a.from.to_string(),
        a.to.to_string(),outer.1.to_string(),candidate.to_string(),u8::from(missing).to_string()];
    let names = ["A","B","INDEX","WIDTH","MID_WIDTH","END_WIDTH","SOURCE","RETAINED","TARGET","CANDIDATE","MISSING"]
        .map(|name|format!("SIGNAL_Y_NEST_{name}"));
    let args: Vec<_> = names.iter().zip(&vals).map(|(k,v)|(k.as_str(),v.as_str())).collect();
    let (out,_) = run_checker(&["lean","--trust=0","tools/proof-view/reverse_nested.lean"],&args,cancel)?;
    let stdout = String::from_utf8_lossy(&out.stdout);
    let bad = ||io::Error::other("Lean did not return a complete verdict for the held pair.");
    if !out.status.success() {
        return Err(io::Error::other(stdout.lines().find(|l|l.contains("error:")).unwrap_or("Nested recheck failed.")));
    }
    let mut rows = stdout.lines().filter_map(|l|l.split_once("SYNEST|").map(|(_,r)|r.trim()));
    let base_path = rows.next().and_then(|r|r.strip_prefix("ARTIFACT|")).ok_or_else(bad)?;
    let nested_path = rows.next().and_then(|r|r.strip_prefix("ARTIFACT|")).ok_or_else(bad)?;
    if rows.next()!=Some(format!("CASE|{}",vals.join("|")).as_str()) { return Err(bad()); }
    let formed = format!("FORMED|{}|{candidate}",a.from);
    let closed = match rows.next() {
        Some(row) if row==formed && candidate==a.to && !missing => true,
        Some("MISSING_INNER") if missing => false,
        Some("GATED") if !missing && candidate!=a.to => false,
        _ => return Err(bad()),
    };
    if rows.next()!=Some("DONE") || rows.next().is_some() { return Err(bad()); }
    bind(&run.artifact,Path::new(base_path),&fingerprint(&repo_root().join(ARTIFACT))?)?;
    bind(&before,Path::new(nested_path),&fingerprint(&nested)?)?;
    if cancel.load(Ordering::Relaxed) { return Err(io::Error::new(io::ErrorKind::Interrupted,"nested check cancelled")); }
    Ok(closed)
}

struct Saved { input: Inputs, sha: String, server: Option<String>, private: Option<String>, rows: String }

fn parse_saved(text: &str) -> io::Result<Saved> {
    let err = || io::Error::other("not a complete Signal Y eventuality run receipt");
    let mut lines = text.lines();
    let versioned = match lines.next() { Some(SCHEMA)=>true, Some(LEGACY_SCHEMA)=>false, _=>return Err(err()) };
    if lines.next() != Some(format!("module={MODULE}").as_str())
        || lines.next() != Some(format!("artifact={ARTIFACT}").as_str()) { return Err(err()); }
    fn digest(line: Option<&str>, key: &str) -> Option<Option<String>> {
        let raw = line?.strip_prefix(key)?;
        if raw == "none" { return Some(None); }
        if raw.len() != 64 || !raw.bytes().all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b)) { return None; }
        Some(Some(raw.to_owned()))
    }
    let sha = digest(lines.next(),"sha256=").flatten().ok_or_else(err)?;
    let server = digest(lines.next(),"server_sha256=").ok_or_else(err)?;
    let private = digest(lines.next(),"private_sha256=").ok_or_else(err)?;
    if lines.next() != Some(CLASSIFICATION) { return Err(err()); }
    let route = if versioned { Some(lines.next().and_then(|l|l.strip_prefix("route_id=")).ok_or_else(err)?) } else { None };
    if lines.next() != Some("") { return Err(err()); }
    let rows: Vec<_> = lines.collect();
    if !(4..=11).contains(&rows.len()) || rows.first() != Some(&"SYEVT|ADMITTED") || rows.last() != Some(&"SYEVT|DONE") {
        return Err(err());
    }
    let row: Vec<_> = rows[1].split('|').collect();
    let ["SYEVT","RUN",a,b,budget,width] = row.as_slice() else { return Err(err()); };
    let input = inputs(&format!("{b} {a} {budget} {width}")).map_err(|_|err())?;
    let rows = rows.join("\n");
    // The format never imports a saved path. Use the fixed expected path to
    // validate the saved numeric events; only the live Lean run reports its path.
    let framed = format!("SYEVT|ARTIFACT|{}\n{rows}",repo_root().join(ARTIFACT).display());
    let (outcome,_) = parse(&framed,input).map_err(|_|err())?;
    if let Some(route) = route {
        if read_route(route,input)? != width_route(input,&outcome) {
            return Err(io::Error::other("Receipt width route identifier does not match its recorded steps"));
        }
    }
    Ok(Saved { input, sha, server, private, rows })
}

fn load_saved(path: &Path) -> io::Result<(Saved, PathBuf)> {
    let path = if path.components().count() == 1 {
        repo_root().join(RECEIPTS).join(path)
    } else { repo_root().join(path) };
    if path.extension().and_then(|os|os.to_str()).is_none_or(|ext| !ext.eq_ignore_ascii_case("txt"))
        || !path.metadata()?.is_file() {
        return Err(io::Error::other("choose a local eventuality receipt .txt file"));
    }
    let input = fs::File::open(&path)?;
    let mut data = String::new();
    input.take(MAX_RECEIPT_BYTES + 1).read_to_string(&mut data)?;
    if data.len() as u64 > MAX_RECEIPT_BYTES { return Err(io::Error::other("eventuality receipt is too large")); }
    Ok((parse_saved(&data)?,path))
}

// Validate the receipt format for display only. This does not rerun Lean
// and does not authorize substituting the saved build for a current build.
pub(super) fn catalog_receipt(path:&Path) -> io::Result<(Inputs,Outcome)> {
    let (saved,_)=load_saved(path)?;
    let framed=format!("SYEVT|ARTIFACT|{}\n{}",repo_root().join(ARTIFACT).display(),saved.rows);
    let (outcome,_)=parse(&framed,saved.input)?;
    Ok((saved.input,outcome))
}

fn ensure_current(saved: &Saved, current: &Fingerprint) -> io::Result<()> {
    if saved.sha != current.sha {
        return Err(io::Error::other(format!("Build differs: saved SHA {}..., current {}...; no rerun", &saved.sha[..12], &current.sha[..12])));
    }
    if saved.server != current.server || saved.private != current.private {
        return Err(io::Error::other("Build differs: compiled companion hash mismatch; no rerun"));
    }
    Ok(())
}

fn rerun(saved: Saved, path: PathBuf, current: Fingerprint, cancel: &AtomicBool) -> io::Result<Run> {
    let checked = check(saved.input,cancel,current)?;
    if checked.rows != saved.rows {
        return Err(io::Error::other("Fresh Lean events differ from the saved route; the original is unchanged"));
    }
    Ok(checked.finish(saved.input,path,true))
}

pub(super) fn reopen(path: &Path, cancel: &AtomicBool) -> io::Result<Run> {
    let (saved,path) = load_saved(path)?;
    let current = fingerprint(&repo_root().join(ARTIFACT))?;
    ensure_current(&saved,&current)?;
    rerun(saved,path,current,cancel)
}

pub(super) struct Comparison { pub(super) runs: [Run; 2] }

impl Comparison {
    pub(super) fn summary(&self) -> &'static str {
        let [left,right] = &self.runs;
        let a = left.input;
        let b = right.input;
        match (a.source == b.source, a.width == b.width, a.budget == b.budget) {
            (true,true,true) => "Same witness, width, and budget.",
            (true,true,false) if left.outcome != right.outcome => "Same witness and width; only the budget changed the route.",
            (true,true,false) => "Same witness and width; different budgets, same observed route.",
            (true,false,true) => "Same number, different carrier widths; not the same witnessed state.",
            (true,false,false) => "Same number; carrier widths and budgets differ.",
            (false,true,true) => "Different retained witnesses; width and budget match.",
            _ => "Different retained witnesses; width or budget also differs.",
        }
    }
}

pub(super) fn compare(left: &Path, right: &Path, cancel: &AtomicBool) -> io::Result<Comparison> {
    let (a, left) = load_saved(left)?;
    let (b, right) = load_saved(right)?;
    if a.input.pin != b.input.pin {
        return Err(io::Error::other(format!("Hold one B: the receipts pin B={} and B={}",a.input.pin,b.input.pin)));
    }
    let current = fingerprint(&repo_root().join(ARTIFACT))?;
    ensure_current(&a,&current)?;
    ensure_current(&b,&current)?;
    let l = rerun(a,left,current.clone(),cancel)?;
    let r = rerun(b,right,current,cancel)?;
    Ok(Comparison { runs: [l,r] })
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(super) struct StepAttachment {
    pub(super) held: u8,
    pub(super) side: usize,
    pub(super) witness: u16,
    pub(super) other: u16,
    pub(super) from: u16,
    pub(super) to: u16,
    pub(super) step: usize,
    pub(super) referent: String,
    pub(super) width_route_id: String,
    pub(super) route: Route,
    pub(super) sha: String,
    pub(super) evidence: String,
    pub(super) machine: String,
    // In-memory observations, never filled in from a portable record.
    // Reopening populates these only from a fresh checked Lean run.
    checked_steps: Vec<Step>,
}

fn reached_widths(id: &str) -> Option<Vec<u8>> {
    let widths: Vec<u8> = id.strip_prefix(WIDTH_ROUTE)?.split('-')
        .map(str::parse).collect::<Result<_,_>>().ok()?;
    if !(2..=8).contains(&widths.len()) || widths.last()!=Some(&1)
        || widths[0]>8 || widths.windows(2).any(|w|w[0]<=w[1]) {
        return None;
    }
    Some(widths)
}

#[derive(Debug,PartialEq,Eq)]
pub(super) struct SplitSource<'a> {
    pub(super) number: usize,
    pub(super) id: &'a str,
    pub(super) movement: Option<&'a Step>,
    history: Option<&'a [Step]>,
}

impl SplitSource<'_> {
    pub(super) fn checked_move(&self) -> Option<String> { self.movement.map(step_label) }

    pub(super) fn return_to_held(&self, after: usize) -> Option<String> {
        let rest = self.history?.get(after..)?;
        Some(coordinates(rest.first()?.from,rest))
    }
}

fn coordinates(start: u16, moves: &[Step]) -> String {
    std::iter::once(start).chain(moves.iter().map(|m|m.to))
        .map(|n|n.to_string()).collect::<Vec<_>>().join(" -> ")
}

#[derive(Debug,PartialEq,Eq)]
pub(super) struct WidthSplit<'a> {
    pub(super) held: u8,
    pub(super) witness: u16,
    pub(super) step: usize,
    pub(super) from: u8,
    pub(super) left: u8,
    pub(super) right: u8,
    pub(super) routes: usize,
    pub(super) proof_route: &'a Route,
    // 1-based pin ordinals in the same snapshot the caller supplied.
    pub(super) sources: Vec<SplitSource<'a>>,
}

impl WidthSplit<'_> {
    // Compare whole checked moves, not just width tags or shared endpoints.
    pub(super) fn shared_prefix(&self) -> Option<(usize,String)> {
        let reference = self.sources.first()?.history?;
        let count = self.sources.iter().try_fold(reference.len(),|common,source| {
            let other = source.history?;
            Some(reference[..common].iter().zip(other).take_while(|(a,b)|a==b).count())
        })?;
        let text = if count==0 { format!("{} (no shared move)",self.witness) }
            else { coordinates(self.witness,&reference[..count]) };
        Some((count,text))
    }

    pub(super) fn heading(&self) -> String { format!("FIRST WIDTH SPLIT | STEP {}",self.step) }

    pub(super) fn detail(&self) -> String {
        format!("B={} A={}: {} -> {} vs {} -> {}",self.held,self.witness,
            self.from,self.left,self.from,self.right)
    }
}

type SplitKey<'a> = (u8,u16,u8,&'a str,&'a Route);

#[derive(Default)]
struct SplitEvidence<'a> {
    widths: BTreeSet<Vec<u8>>,
    sources: Vec<(usize,&'a StepAttachment)>,
}

pub(super) fn width_splits<'a>(pins: impl IntoIterator<Item=&'a StepAttachment>) -> Vec<WidthSplit<'a>> {
    let mut groups = BTreeMap::<SplitKey<'a>,SplitEvidence<'a>>::new();
    for (index,pin) in pins.into_iter().enumerate() {
        let Some(widths) = reached_widths(&pin.width_route_id) else { continue; };
        let group = groups.entry((pin.held,pin.witness,widths[0],&pin.referent,&pin.route)).or_default();
        group.widths.insert(widths);
        group.sources.push((index+1,pin));
    }
    groups.into_iter().filter_map(|((held,witness,_,_,proof_route),SplitEvidence {widths: routes,sources})| {
        let (left,right) = (routes.first()?,routes.last()?);
        // Sorted extremes share precisely the prefix common to every route.
        let step = left.iter().zip(right).position(|(a,b)|a!=b)?;
        let sources = sources.into_iter().map(|(number,pin)| {
            let history = reached_widths(&pin.width_route_id).and_then(|widths| pin.checked_history(&widths));
            let movement = history.and_then(|moves|moves.get(step-1));
            SplitSource { number,id:&pin.width_route_id,movement,history }
        }).collect();
        Some(WidthSplit { held,witness,step,from:left[step-1],left:left[step],right:right[step],routes:routes.len(),proof_route,sources })
    }).collect()
}

impl StepAttachment {
    fn checked_history(&self, widths: &[u8]) -> Option<&[Step]> {
        let steps = self.checked_steps.as_slice();
        if steps.len()+1 != widths.len() || steps.first()?.from != self.witness
            || steps.last()?.to != u16::from(self.held)
            || steps.windows(2).any(|pair|pair[0].to!=pair[1].from)
            || steps.iter().zip(widths.windows(2)).any(|(m,w)| w!=[m.from_width,m.to_width]) {
            return None;
        }
        Some(steps)
    }

    pub(super) fn label(&self) -> String {
        let widths = self.width_route_id.strip_prefix(WIDTH_ROUTE).unwrap_or(&self.width_route_id);
        format!("B={} | A={} | w{} | step {}: {} -> {}",self.held,self.witness,widths,self.step,self.from,self.to)
    }
}

pub(super) fn attach_step(pair: &Comparison, side: usize, proof: &StepProof) -> io::Result<StepAttachment> {
    let run = &pair.runs[side];
    let other = &pair.runs[1-side];
    let fail = || io::Error::other("The selected numeric step and its exact proof path are required");
    let Outcome::Reached(steps) = &run.outcome else { return Err(fail()); };
    let step = steps.get(proof.step).ok_or_else(fail)?;
    let referent = proof.path.last().cloned().ok_or_else(fail)?;
    if proof.view.root != STEP || proof.path.first().map(String::as_str) != Some(STEP) {return Err(fail());}
    let route: Route = proof.path.windows(2).map(|hops| {
        proof.view.nodes.get(&hops[0]).and_then(|n|n.refs.iter().find(|(_,to)|to==&hops[1]))
            .cloned().ok_or_else(fail)
    }).collect::<io::Result<_>>()?;
    proof.view.check_saved_route(&referent,&route_text(STEP,&route)).map_err(io::Error::other)?;
    run.require_current_artifact()?;
    let (server,private) = run.companion_hashes();
    let file_name = |r: &Run| r.receipt.file_name().map_or_else(||"unavailable".into(),|name|name.to_string_lossy().into_owned());
    let evidence = format!("{} route; width {} trits; budget {}; step width {} to {} trits. Other input: A={}, width {}, budget {}. Target companion hashes: server {}, private {}. Input receipts: {}; {}.",
        if side==0 {"Left"} else {"Right"},run.input.width,run.input.budget,step.from_width,step.to_width,
        other.input.source,other.input.width,other.input.budget,server.unwrap_or("none"),private.unwrap_or("none"),file_name(run),file_name(other));
    let evidence = format!("{evidence} Width routes: selected {}; other {}.",run.route_id(),other.route_id());
    Ok(StepAttachment { held:run.input.pin,side,witness:run.input.source,other:other.input.source,from:step.from,to:step.to,
        step:proof.step+1,referent,width_route_id:run.route_id(),machine:step_record(run,other,side,proof.step,step,route.iter().map(|(k,n)|(k.as_str(),n.as_str()))),route,sha:run.sha.clone(),evidence,checked_steps:steps.clone() })
}

impl Run {
    pub(super) fn route_id(&self) -> String {
        width_route(self.input,&self.outcome)
    }

    pub(super) fn companion_hashes(&self) -> (Option<&str>,Option<&str>) {
        (self.artifact.server.as_deref(),self.artifact.private.as_deref())
    }

    pub(super) fn require_current_artifact(&self) -> io::Result<()> {
        if fingerprint(&repo_root().join(ARTIFACT))? != self.artifact {
            return Err(io::Error::other("The build changed. Recompare the saved routes before exporting."));
        }
        Ok(())
    }
}

pub(super) fn step_query(run: &Run) -> impl FnOnce() -> io::Result<View> + Send + 'static {
    let checked = run.artifact.clone();
    move || {
        let expected = repo_root().join(ARTIFACT);
        let gated = || io::Error::other("The compiled build changed. Recompare the original receipts before opening a step proof.");
        if fingerprint(&expected)? != checked { return Err(gated()); }
        let view = load_view(STEP).map_err(|e|io::Error::other(e.to_string()))?;
        if fingerprint(&expected)? != checked { return Err(gated()); }
        Ok(view)
    }
}

pub(super) fn step_record<'a>(run: &Run, other: &Run, side: usize, index: usize, step: &Step, edges: impl IntoIterator<Item=(&'a str,&'a str)>) -> String {
    let a = run.input;
    let b = other.input;
    let (server, private) = run.companion_hashes();
    let side = if side == 0 { "left" } else { "right" };
    let mut text = format!("schema=signal-y-step-pin-v2\nheld_b={}\nside={side}\nstep={}\nmove={}\t{}\t{}\t{}\nselected={}\t{}\t{}\nother={}\t{}\t{}\nselected_route_id={}\nother_route_id={}\nartifact_sha256={}\nserver_sha256={}\nprivate_sha256={}\nroot={STEP}\n",
        a.pin,index+1,step.from,step.to,step.from_width,step.to_width,a.source,a.width,a.budget,
        b.source,b.width,b.budget,run.route_id(),other.route_id(),run.sha,server.unwrap_or("none"),private.unwrap_or("none"));
    for (kind,to) in edges { text.push_str(&format!("edge={kind}\t{to}\n")); }
    text
}

struct PortableStep {
    side: usize,
    step: usize,
    movement: Step,
    selected: Inputs,
    other: Inputs,
    routes: Option<[String;2]>,
    sha: String,
    server: Option<String>,
    private: Option<String>,
    edges: Vec<(String,String)>,
}

fn portable_step(html: &str) -> io::Result<PortableStep> {
    let bad = || io::Error::other("invalid machine-readable step pin");
    let mut blocks = html.split("<pre id=step-pin-v1>");
    blocks.next();
    let raw = blocks.next().ok_or_else(bad)?;
    if blocks.next().is_some() { return Err(bad()); }
    let text = witness_intake::decode_pre(raw,8192).map_err(|_|bad())?;
    parse_step_record(&text)
}

fn parse_step_record(text: &str) -> io::Result<PortableStep> {
    let bad = || io::Error::other("invalid machine-readable step pin");
    if text.len() > 8192 { return Err(bad()); }
    let mut lines = text.lines();
    fn field<'a>(lines: &mut std::str::Lines<'a>, key: &str) -> io::Result<&'a str> {
        lines.next().and_then(|l|l.strip_prefix(key)).ok_or_else(||io::Error::other("missing or out-of-order step pin field"))
    }
    fn digest(value: &str) -> io::Result<Option<String>> {
        if value == "none" { return Ok(None); }
        if value.len() == 64 && value.bytes().all(|c|c.is_ascii_digit() || (b'a'..=b'f').contains(&c)) {
            return Ok(Some(value.into()));
        }
        Err(io::Error::other("invalid artifact fingerprint in the step pin"))
    }
    let versioned = match field(&mut lines,"schema=")? {
        "signal-y-step-pin-v2" => true, "signal-y-step-pin-v1" => false, _ => return Err(bad()),
    };
    let b = field(&mut lines,"held_b=")?;
    let side = match field(&mut lines,"side=")? { "left"=>0,"right"=>1,_=>return Err(bad()) };
    let index = field(&mut lines,"step=")?.parse::<usize>().ok().filter(|n|(1..=7).contains(n)).ok_or_else(bad)?-1;
    let parts = field(&mut lines,"move=")?.split('\t').collect::<Vec<_>>();
    let [from,to,from_width,to_width] = parts.as_slice() else { return Err(bad()); };
    let movement = Step {from:from.parse().map_err(|_|bad())?,to:to.parse().map_err(|_|bad())?,
        from_width:from_width.parse().map_err(|_|bad())?,to_width:to_width.parse().map_err(|_|bad())?};
    let mut read_inputs = |key| -> io::Result<Inputs> {
        let parts = field(&mut lines,key)?.split('\t').collect::<Vec<_>>();
        let [a,w,budget] = parts.as_slice() else { return Err(bad()); };
        inputs(&format!("{b} {a} {budget} {w}")).map_err(io::Error::other)
    };
    let selected = read_inputs("selected=")?;
    let other = read_inputs("other=")?;
    let routes = if versioned {
        Some([read_route(field(&mut lines,"selected_route_id=")?,selected)?,
            read_route(field(&mut lines,"other_route_id=")?,other)?])
    } else { None };
    let sha = digest(field(&mut lines,"artifact_sha256=")?)?.ok_or_else(bad)?;
    let server = digest(field(&mut lines,"server_sha256=")?)?;
    let private = digest(field(&mut lines,"private_sha256=")?)?;
    if field(&mut lines,"root=")? != STEP { return Err(bad()); }
    let mut visited = BTreeSet::from([STEP]);
    let mut edges = Vec::new();
    for line in lines {
        let (kind,to) = line.strip_prefix("edge=").and_then(|line|line.split_once('\t')).ok_or_else(bad)?;
        if edges.len() >= 64 || !matches!(kind,"body"|"body + type"|"type only")
            || !lean_name(to) || !visited.insert(to) { return Err(bad()); }
        edges.push((kind.into(),to.into()));
    }
    Ok(PortableStep {side,step:index,movement,selected,other,routes,sha,server,private,edges})
}

#[derive(Debug)]
pub(super) struct PrefixDeclaration {
    pub(super) name: String,
    pub(super) incoming: Option<String>,
    pub(super) statement: String,
}

#[derive(Debug)]
pub(super) struct PathMismatch {
    pub(super) index: usize,
    pub(super) from: String,
    pub(super) kind: String,
    pub(super) to: String,
    pub(super) reason: String,
    pub(super) prefix: Vec<PrefixDeclaration>,
}

impl PathMismatch {
    pub(super) fn from_error(err: &io::Error) -> Option<&Self> {
        err.get_ref()?.downcast_ref::<Self>()
    }
}

impl std::fmt::Display for PathMismatch {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f,"The saved reference path does not match the fresh Lean dependency graph: edge {}: {} -[{}]-> {}; {}",
            self.index,self.from,self.kind,self.to,self.reason)
    }
}
impl std::error::Error for PathMismatch {}

fn exact_path(view: &View, edges: &[(String,String)]) -> io::Result<Vec<String>> {
    if view.root != STEP {
        return Err(io::Error::other(format!("The saved reference path does not match the fresh Lean dependency graph: expected root {STEP}, found {}",view.root)));
    }
    let mut path = vec![view.root.clone()];
    for (i,(kind,to)) in edges.iter().enumerate() {
        let previous = path.last().expect("path starts at the requested root");
        let fail = |reason: String| io::Error::other(PathMismatch {
            index:i+1,from:previous.clone(),kind:kind.clone(),to:to.clone(),reason,
            prefix:path.iter().enumerate().map(|(n,name)|PrefixDeclaration {
                name:name.clone(),incoming:n.checked_sub(1).map(|j|edges[j].0.clone()),
                statement:view.nodes.get(name).map_or_else(String::new,|node|node.statement.clone()),
            }).collect(),
        });
        let from = view.nodes.get(previous).ok_or_else(||fail("predecessor not expanded".into()))?;
        if !from.refs.iter().any(|(k,n)|k==kind && n==to) {
            let found = from.refs.iter().filter(|(_,n)|n==to).map(|(k,_)|k.as_str()).collect::<Vec<_>>().join(", ");
            return Err(fail(if found.is_empty() {"reference absent".into()} else {format!("Lean reports [{found}]")}));
        }
        if !view.nodes.get(to).is_some_and(|node| !node.kind.is_empty()) {
            return Err(fail("target is outside the expanded trace".into()));
        }
        path.push(to.clone());
    }
    Ok(path)
}

#[test]
fn exact_path_stops_at_first_unconfirmed_edge_after_a_match() {
    let view = View::parse(&format!(
        "SYV|ROOT|{STEP}\nSYV|NODE|{STEP}|theorem|yes|0|start\nSYV|NODE|Demo.One|theorem|yes|0|one\nSYV|NODE|Demo.Two|theorem|yes|0|two\nSYV|EDGE|{STEP}|body|Demo.One\nSYV|EDGE|Demo.One|body|Demo.Two\nSYV|DONE|3"),STEP).unwrap();
    let edges = [("body".into(),"Demo.One".into()),("type only".into(),"Demo.Two".into()),("body".into(),"Demo.Three".into())];
    let err = exact_path(&view,&edges).unwrap_err();
    let edge = err.get_ref().unwrap().downcast_ref::<PathMismatch>().unwrap();
    assert_eq!((edge.index,edge.from.as_str(),edge.to.as_str(),edge.reason.as_str()),(2,"Demo.One","Demo.Two","Lean reports [body]"));
    assert_eq!(edge.prefix.iter().map(|d|d.name.as_str()).collect::<Vec<_>>(),[STEP,"Demo.One"]);
    assert_eq!(edge.prefix[1].incoming.as_deref(),Some("body"));
    assert_eq!(edge.prefix[1].statement,"one");
}

pub(super) const REVERSE_PATH_SCHEMA: &str = "schema=signal-y-reverse-path-v1";
pub(super) const REVERSE_PATH_SCOPE: &str = "scope=Recorded forward declaration path; not a proof of invertibility.";

struct SavedReversePath {
    input: Inputs,
    route: String,
    index: usize,
    movement: Step,
    sha: String,
    edges: Vec<(String,String)>,
}

fn parse_reverse_path(text: &str) -> io::Result<SavedReversePath> {
    let bad = || io::Error::other("Malformed Signal Y reverse path receipt");
    let mut lines = text.strip_prefix('\u{feff}').unwrap_or(text).trim_end_matches(['\r','\n']).lines();
    if lines.next()!=Some(REVERSE_PATH_SCHEMA) { return Err(bad()); }
    let mut take = |key| lines.next().and_then(|line|line.strip_prefix(key)).ok_or_else(bad);
    let route = take("route_id=")?;
    let pin = take("held_b=")?;
    let source = take("retained_a=")?;
    let width = take("input_width=")?;
    let budget = take("budget=")?;
    if [pin,source,width,budget].iter().any(|s|s.is_empty() || !s.bytes().all(|b|b.is_ascii_digit())) {
        return Err(bad());
    }
    let input = inputs(&format!("{pin} {source} {budget} {width}")).map_err(io::Error::other)?;
    let route = read_route(route,input)?;
    let index = take("forward_step=")?.parse::<usize>().ok().filter(|n| (1..=usize::from(input.budget)).contains(n)).ok_or_else(bad)?-1;
    let (from,to) = take("forward_move=")?.split_once(" -> ").ok_or_else(bad)?;
    let (w0,w1) = take("forward_width=")?.split_once(" -> ").ok_or_else(bad)?;
    let movement = Step {from:from.parse().map_err(|_|bad())?,to:to.parse().map_err(|_|bad())?,
        from_width:w0.parse().map_err(|_|bad())?,to_width:w1.parse().map_err(|_|bad())?};
    if take("read_backward=")? != format!("{} -> {}",movement.to,movement.from) {
        return Err(io::Error::other("Reverse move does not mirror the recorded forward move"));
    }
    let sha = take("lean_artifact_sha256=")?;
    if sha.len()!=64 || !sha.bytes().all(|b|b.is_ascii_digit() || (b'a'..=b'f').contains(&b)) { return Err(bad()); }
    if take("root=")?!=STEP {return Err(io::Error::other("Receipt names a different step declaration"));}
    let mut edges = Vec::new();
    let mut seen = BTreeSet::from([STEP]);
    loop {
        let row = lines.next().ok_or_else(bad)?;
        if row==REVERSE_PATH_SCOPE { break; }
        let (kind,name) = row.strip_prefix("edge=[").and_then(|s|s.split_once("] ")).ok_or_else(bad)?;
        if !matches!(kind,"body"|"type only"|"body + type") || name.is_empty()
            || name.chars().any(|c|c.is_control() || c.is_whitespace())
            || !seen.insert(name) || edges.len()>=128 {
            return Err(bad());
        }
        edges.push((kind.to_owned(),name.to_owned()));
    }
    if lines.next().is_some() {return Err(bad());}
    Ok(SavedReversePath {input,route,index,movement,sha:sha.into(),edges})
}

pub(super) fn recheck_reverse_path(text: &str) -> io::Result<String> {
    inspect_reverse_path(text).map(|(verdict,_)|verdict)
}

pub(super) fn inspect_reverse_path(text: &str) -> io::Result<(String,Vec<PrefixDeclaration>)> {
    let saved = parse_reverse_path(text)?;
    let current = fingerprint(&repo_root().join(ARTIFACT))?;
    if saved.sha!=current.sha {
        return Err(io::Error::other("Lean module digest differs from the reverse path receipt"));
    }
    let checked = check(saved.input,&AtomicBool::new(false),current)?;
    require_route(&saved.route,saved.input,&checked.outcome)?;
    let Outcome::Reached(steps) = &checked.outcome else {
        return Err(io::Error::other("The route did not reach the held result in Lean"));
    };
    let step = steps.get(saved.index).ok_or_else(||io::Error::other("The saved step is absent in the Lean run"))?;
    if step!=&saved.movement {
        return Err(io::Error::other(format!("Step {} differs: saved {}; Lean returned {}",saved.index+1,step_label(&saved.movement),step_label(step))));
    }
    let movement = step_label(step);
    // Recheck the live snapshot without writing a run receipt or a proof pin.
    let view = step_query(&checked.finish(saved.input,PathBuf::new(),true))()?;
    let path = exact_path(&view,&saved.edges)?;
    let verdict = format!("MATCHED IN LEAN: {} | {} | forward step {}: {movement}\n{}\nScope: checked forward declaration path, not a proof of invertibility.",
        input_label(saved.input),saved.route,saved.index+1,join_route(&view.root,&path[1..],&saved.edges));
    let declarations = path.into_iter().enumerate().map(|(i,name)| PrefixDeclaration {
        statement:view.nodes[&name].statement.clone(),
        incoming:i.checked_sub(1).map(|edge|saved.edges[edge].0.clone()),
        name,
    }).collect();
    Ok((verdict,declarations))
}

pub(super) fn archived_move_caption(input: &str) -> Option<String> {
    let receipt = parse_reverse_path(input).ok()?;
    Some(format!("B={} A={} | {} | step {}: {} -> {}",receipt.input.pin,receipt.input.source,
        receipt.route,receipt.index+1,receipt.movement.from,receipt.movement.to))
}

pub(super) fn archived_declaration_excerpt(
    input: &str, side: &str, edge: usize, declaration: &PrefixDeclaration,
) -> Option<String> {
    let saved = parse_reverse_path(input).ok()?;
    let index = edge.checked_sub(1)?;
    let (kind,to) = saved.edges.get(index)?;
    if declaration.name != *to || declaration.incoming.as_deref()!=Some(kind.as_str()) { return None; }
    let from = index.checked_sub(1).map_or(STEP, |i|saved.edges[i].1.as_str());
    let prefix = &saved.edges[..edge];
    let names: Vec<_> = prefix.iter().map(|(_,name)|name.clone()).collect();
    Some(format!(
        "Signal Y | Checked declaration excerpt\n\nArchived side: {side}\n{} | {} | forward step {}: {}\nLean artifact SHA-256: {}\nEdge {edge}: {from} -[{kind}]-> {to}\nPath address: {}\n\nLean declaration: {}\n{}\n\nScope: excerpt from one checked path, not a new proof or a replayable receipt.\n",
        input_label(saved.input),saved.route,saved.index+1,step_label(&saved.movement),saved.sha,
        join_route(STEP,&names,prefix),declaration.name,declaration.statement,
    ))
}

pub(super) struct ReversePathComparison {
    pub(super) summary: String,
    pub(super) report: String,
    pub(super) inputs: [String;2],
}

pub(super) fn compare_checked_reverse_paths(
    held: &str, pasted: &str, verdict: &io::Result<String>,
) -> Option<ReversePathComparison> {
    let checked_edges = match verdict {
        Ok(_) => None,
        Err(err) => Some(PathMismatch::from_error(err)?.index - 1),
    };
    let inputs = [held.to_owned(),pasted.to_owned()];
    let held = parse_reverse_path(held).ok()?;
    let pasted = parse_reverse_path(pasted).ok()?;
    let checked = &pasted.edges[..checked_edges.unwrap_or(pasted.edges.len())];
    let shared = held.edges.iter().zip(checked).take_while(|(a,b)| a == b).count();
    let same_step = held.input == pasted.input && held.route == pasted.route
        && held.index == pasted.index && held.movement == pasted.movement && held.sha == pasted.sha;
    let context = if same_step {"SAME ROUTE STEP"} else {"DIFFERENT ROUTE STEP"};
    let headline = format!("{context} | {shared} shared labeled Lean edge(s).");
    let mut summary = headline.clone();
    if !same_step {
        summary.push_str(&format!(
            "\nHeld: {} | {} | step {}: {}\nPasted: {} | {} | step {}: {}",
            input_label(held.input), held.route, held.index+1, step_label(&held.movement),
            input_label(pasted.input), pasted.route, pasted.index+1, step_label(&pasted.movement),
        ));
        if held.sha != pasted.sha { summary.push_str("\nLean module receipts differ."); }
    }
    let note = if let (Some((a,x)),Some((b,y))) = (held.edges.get(shared),checked.get(shared)) {
        format!("\nFirst different checked link: held [{a}] {x}; pasted [{b}] {y}.")
    } else if checked_edges.is_some() {
        "\nComparison stops at the last matched link; the pasted gate still holds.".into()
    } else if held.edges.len() != checked.len() {
        "\nOne declaration path ends before the other.".into()
    } else { String::new() };
    summary.push_str(&note);
    let address = |path: &SavedReversePath| format!(
        "{} | {} | step {}: {}\nLean artifact SHA-256: {}",
        input_label(path.input),path.route,path.index+1,step_label(&path.movement),path.sha);
    let trace = |edges: &[(String,String)]| {
        let names = edges.iter().map(|(_,name)|name.clone()).collect::<Vec<_>>();
        join_route(STEP,&names,edges)
    };
    let status = match verdict {
        Ok(_) => "MATCHED IN LEAN".to_owned(),
        Err(err) => format!("GATED: {err}\nLater pasted links were not checked."),
    };
    let report_text = format!(
        "Signal Y | Reverse-path comparison\n\n         Scope: report of an existing check; not a new proof, route receipt, or proof of invertibility.\n\n         HELD ROUTE\n{}\n{}\n\nPASTED ROUTE\n{}\nChecked path: {}\n\n         VERDICT\n{status}\n\nCOMPARISON\n{headline}{note}\n",
        address(&held),trace(&held.edges),address(&pasted),trace(checked),
    );
    Some(ReversePathComparison {summary,report:report_text,inputs})
}

fn checked_archive_prefix<'a>(path: &'a SavedReversePath, verdict: &io::Result<String>) -> Option<&'a [(String,String)]> {
    let count = match verdict {
        Ok(_) => path.edges.len(),
        Err(err) => PathMismatch::from_error(err)?.index.checked_sub(1)?,
    };
    path.edges.get(..count)
}

pub(super) struct ArchivedFocus {
    pub(super) index: Option<usize>,
    pub(super) title: String,
    pub(super) sides: [String;2],
    pub(super) gated: bool,
    pub(super) shared_edge: bool,
}

fn archived_edge_focus(
    shared: usize, checked: [&[(String,String)];2], gates: [Option<&PathMismatch>;2],
) -> Option<ArchivedFocus> {
    let edge = shared+1;
    let [a,b] = checked;
    let split = a.get(shared).zip(b.get(shared)).is_some();
    let gated = gates.iter().flatten().any(|gate|gate.index==edge);
    if !split && !gated && a.len()==b.len() { return None; }
    let title = if split {format!("FIRST DIFFERING CHECKED EDGE | {edge}")}
        else if gated {format!("COMPARISON GATED AT EDGE {edge}")}
        else {format!("ONE CHECKED PATH ENDS BEFORE EDGE {edge}")};
    let sides = std::array::from_fn(|i| {
        if let Some(gate) = gates[i].filter(|g|g.index==edge) {
            format!("GATED: [{}] {}\nFrom: {}\nLean: {}",gate.kind,gate.to,gate.from,gate.reason)
        } else if let Some((kind,to)) = checked[i].get(shared) {
            format!("CHECKED: [{kind}] {to}")
        } else {
            "No checked edge at this position.".into()
        }
    });
    Some(ArchivedFocus {index:Some(edge),title,sides,gated,shared_edge:false})
}

pub(super) fn compare_archived_verdicts(
    inputs: &[String;2], checks: &[Option<io::Result<String>>;2],
) -> (String,Option<ArchivedFocus>) {
    let [Some(left),Some(right)] = checks else {
        return ("Recheck both receipts to compare their fresh results.".into(),None);
    };
    let unavailable = |headline: &str| {
        (headline.into(),Some(ArchivedFocus {
            index:None,title:"NO CHECKED PATH COMPARISON".into(),gated:true,shared_edge:false,
            sides:[left,right].map(|result|match result {
                Ok(_) => "This receipt matched on its own.".into(),
                Err(err) => format!("GATED: {err}"),
            }),
        }))
    };
    let (Ok(held),Ok(pasted)) = (parse_reverse_path(&inputs[0]),parse_reverse_path(&inputs[1])) else {
        return unavailable("A receipt could not be read; no checked path comparison.");
    };
    let (Some(a),Some(b)) = (checked_archive_prefix(&held,left),checked_archive_prefix(&pasted,right)) else {
        return unavailable("A receipt gated before a Lean path was checked; no overlap claimed.");
    };
    if held.sha != pasted.sha {
        return unavailable("Different Lean artifact digests; no overlap claimed.");
    }
    let shared = a.iter().zip(b).take_while(|(x,y)| x==y).count();
    let same = held.input==pasted.input && held.route==pasted.route
        && held.index==pasted.index && held.movement==pasted.movement;
    let identity = if same {"SAME ROUTE STEP"} else {"DIFFERENT ROUTE STEPS"};
    let scope = if left.is_err() || right.is_err() {" | Before gate only"} else {""};
    let gates = [left,right].map(|r|r.as_ref().err().and_then(PathMismatch::from_error));
    let focus = archived_edge_focus(shared,[a,b],gates).or_else(|| {
        (!same && left.is_ok() && right.is_ok()).then(||ArchivedFocus {
            index:(shared>0).then_some(shared),title:"THE SAME LEAN PATH DOES NOT MAKE THE SAME MOVE".into(),gated:false,shared_edge:shared>0,
            sides:[held,pasted].map(|receipt|format!("B={} | forward step {}\n{}",receipt.input.pin,
                receipt.index+1,step_label(&receipt.movement))),
        })
    });
    (format!("{identity} | {shared} shared checked Lean edge(s){scope}"),focus)
}

#[test]
fn archive_focus_prefers_first_checked_split_and_never_counts_a_gated_edge() {
    let a = [("body".into(),"Demo.One".into()),("body".into(),"Demo.Two".into())];
    let b = [("body".into(),"Demo.One".into()),("type only".into(),"Demo.Two".into())];
    let gate = PathMismatch { index:2,from:"Demo.One".into(),kind:"type only".into(),
        to:"Demo.Two".into(),reason:"reference absent".into(),prefix:vec![] };
    let split = archived_edge_focus(1,[&a,&b],[None,None]).unwrap();
    assert_eq!(split.title,"FIRST DIFFERING CHECKED EDGE | 2");
    assert_eq!(split.sides,["CHECKED: [body] Demo.Two","CHECKED: [type only] Demo.Two"]);
    let focus = archived_edge_focus(1,[&a,&b[..1]],[None,Some(&gate)]).unwrap();
    assert!(focus.gated && focus.title=="COMPARISON GATED AT EDGE 2");
    assert!(focus.sides[0].starts_with("CHECKED:") && focus.sides[1].starts_with("GATED:"));
    let ended = archived_edge_focus(1,[&a,&b[..1]],[None,None]).unwrap();
    assert!(!ended.gated && ended.title=="ONE CHECKED PATH ENDS BEFORE EDGE 2");
    assert!(archived_edge_focus(2,[&a,&a],[None,None]).is_none());
}

fn join_route(root: &str, rest: &[String], edges: &[(String,String)]) -> String {
    let mut address = root.to_owned();
    for (name,(kind,_)) in rest.iter().zip(edges) { address.push_str(&format!(" <-[{kind}]- {name}")); }
    address
}

fn input_label(input: Inputs) -> String {
    format!("B={} A={} (width {}, budget {})",input.pin,input.source,input.width,input.budget)
}

fn step_label(step: &Step) -> String {
    format!("{} -> {} (width {} -> {})",step.from,step.to,step.from_width,step.to_width)
}

fn move_context(p: &PortableStep, err: io::Error) -> io::Error {
    io::Error::new(err.kind(),format!("{} step {}: {err}",input_label(p.selected),p.step+1))
}

fn verify_move(p: &PortableStep, outcome: &Outcome) -> io::Result<()> {
    let detail = match outcome {
        Outcome::Gated {projected} => Some(format!("Fresh Lean run stayed gated: projected {projected}, expected B={}",p.selected.pin)),
        Outcome::Reached(steps) => match steps.get(p.step) {
            Some(step) if step==&p.movement => None,
            Some(step) => Some(format!("The saved move does not match: saved {}; Lean returned {}",step_label(&p.movement),step_label(step))),
            None => Some(format!("The saved move does not match: saved {}; Lean reached B={} after {} step(s)",
                step_label(&p.movement),p.selected.pin,steps.len())),
        },
    };
    match detail {
        None => Ok(()),
        Some(detail) => Err(move_context(p,io::Error::other(detail))),
    }
}

fn verify_routes(p: &PortableStep, selected: &Run, other: &Run) -> io::Result<()> {
    if let Some([a,b]) = &p.routes {
        require_route(a,selected.input,&selected.outcome)?;
        require_route(b,other.input,&other.outcome)?;
    }
    Ok(())
}

pub(super) fn reopen_step(chosen: &str, cancel: &AtomicBool) -> io::Result<(Comparison,usize,StepProof)> {
    let bad = || io::Error::other("Enter a local portable step receipt name or regular .html path");
    if chosen.starts_with(r"\\") || chosen.starts_with("//") || chosen.matches(':').count()>1
        || (chosen.contains(':') && chosen.as_bytes().get(1)!=Some(&b':')) { return Err(bad()); }
    let name = Path::new(chosen);
    let base = repo_root().join(RECEIPTS);
    let path = if good_bundle_name(chosen) { base.join(format!("signal-y-step-{chosen}-receipt.html")) }
        else if name.components().count()==1 { base.join(name) } else { repo_root().join(name) };
    let limit = 64*1024;
    if !path.extension().and_then(|e|e.to_str()).is_some_and(|e|e.eq_ignore_ascii_case("html")) {return Err(bad());}
    let meta = path.metadata()?;
    if !meta.is_file() || meta.len() > limit { return Err(bad()); }
    let mut html = String::new();
    fs::File::open(&path)?.take(limit+1).read_to_string(&mut html)?;
    if html.len() as u64 > limit {return Err(bad());}
    let p = portable_step(&html)?;
    let current = fingerprint(&repo_root().join(ARTIFACT))?;
    if p.sha!=current.sha || p.server!=current.server || p.private!=current.private {
        return Err(io::Error::other("Build differs from portable step receipt; no result reused"));
    }
    let selected = check(p.selected,cancel,current.clone())?;
    verify_move(&p,&selected.outcome)?;
    let selected = selected.finish(p.selected,path.clone(),true);
    let view = step_query(&selected)()?;
    let route = exact_path(&view,&p.edges).map_err(|e|move_context(&p,e))?;
    let other = check(p.other,cancel,current)?.finish(p.other,path,true);
    verify_routes(&p,&selected,&other)?;
    let runs = if p.side==0 {[selected,other]}else{[other,selected]};
    Ok((Comparison {runs},p.side,StepProof {step:p.step,view:Box::new(view),path:route,selected:0}))
}

pub(super) const BUNDLE_HEADER: &str = "signal-y-checked-bundle-v1\n";
const STEP_MARK: &str = "\n--checked-step--\n";
const MAX_ATTACHMENTS: usize = 32;

fn require_build(p: &PortableStep, build: &Fingerprint) -> io::Result<()> {
    if p.sha != build.sha || p.server != build.server || p.private != build.private {
        return Err(io::Error::other("Build differs from saved checked step; no result reused"));
    }
    Ok(())
}

#[cfg(test)]
pub(super) fn match_walkthrough_pair(bundle: &str, inputs: &[String;2]) -> Result<(Vec<String>,String),String> {
    let held = parse_reverse_path(&inputs[0]).map_err(|e|format!("Invalid held receipt: {e}"))?;
    let pasted = parse_reverse_path(&inputs[1]).map_err(|e|format!("Invalid pasted receipt: {e}"))?;
    if pasted.sha!=held.sha || pasted.input.pin!=held.input.pin {
        return Err("Archived receipts must name the same held result and Lean artifact.".into());
    }
    let bad = || "Invalid starter bundle attachment table.".to_owned();
    let (count,payload) = bundle.strip_prefix(BUNDLE_HEADER).and_then(|t|t.split_once('\n')).ok_or_else(bad)?;
    let count = count.strip_prefix("attachments=").and_then(|n|n.parse::<usize>().ok())
        .filter(|n|(1..=MAX_ATTACHMENTS).contains(n)).ok_or_else(bad)?;
    let mut matched = None;
    let mut seen = 0;
    for raw in payload.split(STEP_MARK).skip(1) {
        seen += 1;
        if seen>count {return Err(bad());}
        let pin = parse_step_record(raw).map_err(|err|format!("Invalid starter move: {err}"))?;
        if pin.selected==held.input && pin.step==held.index && pin.movement==held.movement
            && pin.routes.as_ref().is_some_and(|routes|routes[0]==held.route)
            && pin.sha==held.sha && pin.edges==held.edges
        {
            matched.get_or_insert(raw);
        }
    }
    if seen!=count {return Err(bad());}
    let matched = matched.ok_or_else(||format!(
        "Starter and report do not match: no pinned move and exact path for held receipt {} | step {}. Regenerate the sample.",
        held.route,held.index+1))?;
    let names: Vec<_> = held.edges.iter().map(|(_,name)|name.clone()).collect();
    Ok((vec![
        format!("Held receipt: {}",input_label(held.input)),
        format!("Width route: {}",held.route),
        format!("Forward step {}: {}",held.index+1,step_label(&held.movement)),
        format!("Recorded Lean artifact SHA-256: {}",held.sha),
        format!("Exact labeled dependency path: {}",join_route(STEP,&names,&held.edges)),
        String::new(),
        "The two archived receipts name the same B and artifact. Their paths are not assumed equal.".into(),
        "Enter rechecks the starter only. The report still opens as historical; H and P check its receipts.".into(),
    ],matched.to_owned()))
}

pub(super) fn encode_bundle(tsv: &str, pins: &BTreeSet<StepAttachment>) -> io::Result<String> {
    if pins.is_empty() || pins.len() > MAX_ATTACHMENTS {
        return Err(io::Error::other("A saved checked bundle needs 1 to 32 attached moves"));
    }
    let build = fingerprint(&repo_root().join(ARTIFACT))?;
    let mut records = BTreeSet::new();
    for pin in pins {
        require_build(&parse_step_record(&pin.machine)?,&build)?;
        records.insert(&pin.machine);
    }
    Ok(format!("{BUNDLE_HEADER}attachments={}\n{tsv}{STEP_MARK}{}",records.len(),records.into_iter().map(String::as_str).collect::<Vec<_>>().join(STEP_MARK)))
}

pub(super) type CheckedInputs = BTreeMap<Inputs, Run>;

#[derive(Clone,Copy,PartialEq,Eq)]
pub(super) enum BundleCheck { SameBuild, NewCopy }

type RecheckedBundle = (View, Bundle, BTreeSet<StepAttachment>, CheckedInputs);

#[derive(Clone,Copy)]
pub(super) enum GateStage {
    Records, Artifact, BuildMatch, Graph, Edge, Table, Membership, WitnessRun, Move, Route, StableBuild,
}

impl GateStage {
    pub(super) fn next_evidence(self) -> &'static str {
        match self {
            Self::Records => "Supply one intact saved bundle with its original attachment records and a single recorded build. Do not fill missing rows by assumption.",
            Self::Artifact => "Supply the compiled Lean eventuality module and its companion files for the checkout being checked.",
            Self::BuildMatch => "Reopen with the recorded Lean build, or use Shift+L to rerun the bundle under the current build into a new copy.",
            Self::Graph => "Get a fresh dependency graph for the pinned Lean declaration from the current build.",
            Self::Edge => "Find the named declaration edge and its kind in the current Lean graph. If the path changed, preserve the old pin and pin the new path separately.",
            Self::Table | Self::Membership => "Supply the exact saved proof-pin path. An attachment must match a path in the bundle's proof-pin table.",
            Self::WitnessRun => "Get a complete Lean run for the specified witness input with the same B, A, width and step budget.",
            Self::Move => "Check the named witness at the saved step under the same B, width and budget. If Lean returns a different move or endpoint, keep the old record and pin the new observation separately.",
            Self::Route => "Compare both recorded width routes with the fresh Lean runs. Preserve a different route as a separate observation.",
            Self::StableBuild => "Finish the Lean build, then rerun the entire check against one stable artifact and its companions.",
        }
    }
}

pub(super) struct RecheckProgress {
    pub(super) stage: GateStage,
    pub(super) attachments: Option<usize>,
    pub(super) paths: usize,
    pub(super) pin_table: bool,
    pub(super) witness_runs: usize,
    pub(super) moves: usize,
}

impl Default for RecheckProgress {
    fn default() -> Self {
        Self {stage:GateStage::Records,attachments:None,paths:0,pin_table:false,witness_runs:0,moves:0}
    }
}

pub(super) struct RecheckGate {
    pub(super) error: io::Error,
    pub(super) progress: RecheckProgress,
}

pub(super) fn recheck_bundle(name: &str, text: &str, path: &Path, cancel: &AtomicBool, policy: BundleCheck)
    -> Result<RecheckedBundle,RecheckGate> {
    let mut progress = RecheckProgress::default();
    recheck_bundle_inner(name,text,path,cancel,policy,&mut progress)
        .map_err(|error|RecheckGate {error,progress})
}

fn recheck_bundle_inner(name: &str, text: &str, path: &Path, cancel: &AtomicBool, policy: BundleCheck, progress: &mut RecheckProgress)
    -> io::Result<RecheckedBundle> {
    let bad = || io::Error::other("Invalid checked bundle");
    let (count,payload) = text.strip_prefix(BUNDLE_HEADER).and_then(|t|t.split_once('\n')).ok_or_else(bad)?;
    let count = count.strip_prefix("attachments=").and_then(|n|n.parse::<usize>().ok())
        .filter(|n|(1..=MAX_ATTACHMENTS).contains(n)).ok_or_else(bad)?;
    let mut sections = payload.split(STEP_MARK);
    let tsv = sections.next().ok_or_else(bad)?;
    let mut records = Vec::new();
    let mut unique = BTreeSet::new();
    let mut saved_build = None;
    let artifact = repo_root().join(ARTIFACT);
    progress.stage = GateStage::Artifact;
    let build = fingerprint(&artifact)?;
    progress.stage = GateStage::Records;
    for raw in sections {
        if records.len() >= MAX_ATTACHMENTS || !unique.insert(raw) { return Err(bad()); }
        let p = parse_step_record(raw)?;
        let recorded = (p.sha.clone(),p.server.clone(),p.private.clone());
        if saved_build.as_ref().is_some_and(|first| first!=&recorded) {
            return Err(io::Error::other("Saved bundle mixes build fingerprints"));
        }
        saved_build = Some(recorded);
        if policy==BundleCheck::SameBuild && require_build(&p,&build).is_err() {
            progress.stage = GateStage::BuildMatch;
            return Err(io::Error::other("Build differs from saved bundle; no result reused. Shift+L can recheck into a new named copy"));
        }
        records.push(p);
    }
    if records.len()!=count { return Err(bad()); }
    progress.attachments = Some(count);
    progress.stage = GateStage::Graph;
    let view = load_view(STEP).map_err(|e|io::Error::other(e.to_string()))?;
    // Give an attached edge's witness before validating the plain proof-pin table.
    progress.stage = GateStage::Edge;
    let mut paths = Vec::with_capacity(records.len());
    for p in &records {
        paths.push(exact_path(&view,&p.edges).map_err(|e|move_context(p,e))?);
        progress.paths += 1;
    }
    progress.stage = GateStage::Table;
    let bundle = view.reopen(name,tsv).map_err(|e|io::Error::other(e.join("; ")))?;
    progress.pin_table = true;
    let mut inputs = BTreeMap::<Inputs,Run>::new();
    let mut pins = BTreeSet::new();
    for (p,route) in records.into_iter().zip(paths) {
        progress.stage = GateStage::Membership;
        let referent = route.last().ok_or_else(bad)?;
        if !bundle.get(referent).is_some_and(|routes|routes.contains(&p.edges)) {
            return Err(move_context(&p,io::Error::other(format!("No exact bundle path for {referent}"))));
        }
        progress.stage = GateStage::WitnessRun;
        for (role,input) in [("selected",p.selected),("other",p.other)] {
            if let std::collections::btree_map::Entry::Vacant(slot) = inputs.entry(input) {
                let run = check(input,cancel,build.clone()).map_err(|e|
                    io::Error::new(e.kind(),format!("{role} witness {} failed: {e}",input_label(input))))?;
                slot.insert(run.finish(input,path.to_path_buf(),true));
                progress.witness_runs += 1;
            }
        }
        let selected = &inputs[&p.selected];
        let other = &inputs[&p.other];
        progress.stage = GateStage::Move;
        verify_move(&p,&selected.outcome)?;
        progress.moves += 1;
        progress.stage = GateStage::Route;
        verify_routes(&p,selected,other)?;
        progress.stage = GateStage::Records;
        let evidence = format!("{} route; width {} trits; budget {}; step width {} to {} trits. Other input: A={}, width {}, budget {}. Target companion hashes: server {}, private {}. Both saved inputs rechecked from {}.",
            if p.side==0 {"Left"} else {"Right"},p.selected.width,p.selected.budget,p.movement.from_width,p.movement.to_width,
            p.other.source,p.other.width,p.other.budget,build.server.as_deref().unwrap_or("none"),build.private.as_deref().unwrap_or("none"),
            path.file_name().and_then(|n|n.to_str()).unwrap_or("checked bundle"));
        let evidence = format!("{evidence} Width routes: selected {}; other {}.",selected.route_id(),other.route_id());
        let Outcome::Reached(steps) = &selected.outcome else { return Err(bad()); };
        let pin = StepAttachment { held:p.selected.pin,side:p.side,witness:p.selected.source,other:p.other.source,
            from:p.movement.from,to:p.movement.to,step:p.step+1,referent:referent.clone(),width_route_id:selected.route_id(),
            machine:step_record(selected,other,p.side,p.step,&p.movement,p.edges.iter().map(|(k,n)|(k.as_str(),n.as_str()))),route:p.edges,sha:build.sha.clone(),evidence,checked_steps:steps.clone() };
        if !pins.insert(pin) { return Err(bad()); }
    }
    if cancel.load(Ordering::Relaxed) {
        return Err(io::Error::new(io::ErrorKind::Interrupted,"Bundle check cancelled"));
    }
    progress.stage = GateStage::StableBuild;
    if fingerprint(&artifact)? != build {
        return Err(io::Error::other("Build changed during checked bundle reopen"));
    }
    Ok((view,bundle,pins,inputs))
}

// The selected row identifies a numeric witness as well as a Lean path.
// Use already checked inputs from this bundle when possible, never a
// different run with the same endpoint or declaration name.
pub(super) fn enter_bundle_move(pin: StepAttachment, view: View, cached: Option<&CheckedInputs>, cancel: &AtomicBool)
    -> io::Result<(Comparison,usize,StepProof)> {
    let p = parse_step_record(&pin.machine)?;
    let path = exact_path(&view,&p.edges).map_err(|e|move_context(&p,e))?;
    let artifact = repo_root().join(ARTIFACT);
    let build = fingerprint(&artifact)?;
    require_build(&p,&build)?;
    let get = |input| -> io::Result<Run> {
        if let Some(run) = cached.and_then(|runs|runs.get(&input)).filter(|r|r.artifact==build) {
            return Ok(run.clone());
        }
        Ok(check(input,cancel,build.clone())?.finish(input,PathBuf::from("bundle move recheck"),true))
    };
    let selected = get(p.selected)?;
    let other = get(p.other)?;
    verify_move(&p,&selected.outcome)?;
    verify_routes(&p,&selected,&other)?;
    if cancel.load(Ordering::Relaxed) {
        return Err(io::Error::new(io::ErrorKind::Interrupted,"Bundle move cancelled"));
    }
    if fingerprint(&artifact)? != build {
        return Err(io::Error::other("Build changed while opening the attached move"));
    }
    let runs = if p.side==0 {[selected,other]} else {[other,selected]};
    Ok((Comparison {runs},p.side,StepProof {step:p.step,view:Box::new(view),path,selected:0}))
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn width_splits_group_only_matching_observations_and_exact_proof_paths() {
        let pin = |id: &str| StepAttachment { held:1,side:0,witness:202,other:205,from:202,to:40,
            step:1,referent:STEP.into(),width_route_id:id.into(),route:vec![],sha:"".into(),evidence:"".into(),machine:"".into(),checked_steps:vec![] };
        let common = Step {from:202,to:40,from_width:5,to_width:4};
        let long = StepAttachment {checked_steps:vec![common.clone(),Step {from:40,to:13,from_width:4,to_width:3},
            Step {from:13,to:1,from_width:3,to_width:1}],
            ..pin("width-v1:5-4-3-1")};
        let short = StepAttachment {checked_steps:vec![common,Step {from:40,to:1,from_width:4,to_width:1}],
            ..pin("width-v1:5-4-1")};
        let third = pin("width-v1:5-3-1");
        let gated = pin("width-v1:gated:5");
        let bare = pin("width-v1:5-4-1");
        let first = width_splits([&gated,&long,&short,&bare]);
        assert_eq!(first,[WidthSplit {held:1,witness:202,step:2,from:4,left:1,right:3,routes:2,proof_route:&long.route,
            sources:vec![SplitSource {number:2,id:&long.width_route_id,movement:Some(&long.checked_steps[1]),history:Some(&long.checked_steps)},
            SplitSource {number:3,id:&short.width_route_id,movement:Some(&short.checked_steps[1]),history:Some(&short.checked_steps)},
            SplitSource {number:4,id:&bare.width_route_id,movement:None,history:None}]}]);
        assert_eq!(first[0].shared_prefix(),None);
        let pair = width_splits([&long,&short]);
        let (prefix,text) = pair[0].shared_prefix().unwrap();
        assert_eq!((prefix,text.as_str()),(1,"202 -> 40"));
        assert_eq!(pair[0].sources[0].return_to_held(prefix).as_deref(),Some("40 -> 13 -> 1"));
        assert_eq!(pair[0].sources[1].return_to_held(prefix).as_deref(),Some("40 -> 1"));
        let mut earlier = short.clone();
        earlier.checked_steps[0].to = 10;
        earlier.checked_steps[1].from = 10;
        assert_eq!(width_splits([&long,&earlier])[0].shared_prefix(),Some((0,"202 (no shared move)".into())));
        let first = width_splits([&long,&short,&third]);
        assert_eq!((first[0].step,first[0].from,first[0].left,first[0].right,first[0].routes),(1,5,3,4,3));
        for excluded in [
            StepAttachment { witness:205,..short.clone() },
            StepAttachment { held:2,..short.clone() },
            StepAttachment { route:vec![("body".into(),SAME.into())],..short.clone() },
            pin("width-v1:4-2-1"),pin("width-v1:gated:5")
        ] {
            assert!(width_splits([&long,&excluded]).is_empty());
        }
    }

    #[test]
    fn route_identifier_names_the_full_width_sequence() {
        let input = inputs("1 202 3 5").unwrap();
        let route = |widths: &[(u8,u8)]| Outcome::Reached(widths.iter().map(|&(from_width,to_width)|
            Step { from:1,to:1,from_width,to_width }).collect());
        let standard = route(&[(5,4),(4,3),(3,1)]);
        let different = route(&[(5,4),(4,2),(2,1)]);
        assert_eq!(width_route(input,&standard),"width-v1:5-4-3-1");
        assert_eq!(width_route(input,&different),"width-v1:5-4-2-1");
        assert!(require_route("width-v1:5-4-2-1",input,&standard).is_err());
        assert_eq!(width_route(input,&Outcome::Gated { projected:2 }),"width-v1:gated:5");
        for bad in ["width-v1:5-4-4-1","width-v1:5-4-3-2-1","width-v1:5-03-1","width-v2:5-4-3-1"] {
            assert!(read_route(bad,input).is_err());
        }
    }

    #[test]
    fn rejects_broken_chains_and_wrong_stops_at_larger_width() {
        let a = inputs("1 202 3 5").unwrap();
        let artifact = repo_root().join(ARTIFACT);
        let s = format!("SYEVT|ARTIFACT|{}\nSYEVT|ADMITTED\nSYEVT|RUN|202|1|3|5\nSYEVT|STEP|5|4|202|40|{STEP}\nSYEVT|STEP|4|3|40|13|{STEP}\nSYEVT|STEP|3|1|13|1|{STEP}\nSYEVT|AT|1\nSYEVT|DONE",artifact.display());
        let (outcome, reported) = parse(&s,a).unwrap();
        assert_eq!(Path::new(reported),artifact);
        let Outcome::Reached(steps) = outcome else { panic!("not reached"); };
        assert_eq!(steps.len(),3);
        let changed = s.replace("4|3|40|13","4|2|40|4").replace("3|1|13","2|1|4");
        let err = parse(&changed,a).err().unwrap().to_string();
        assert_eq!(err,"Traversal width differs at step 2: expected 4 -> 3; Lean returned 4 -> 2");
        assert!(parse(&s.replace("4|3|40","4|3|22"),a).is_err());
        assert!(parse(&s.replace("AT|1","AT|2"),a).is_err());
        assert!(parse(&s.replace("SYEVT|DONE",""),a).is_err());
        assert!(inputs("1 6561 7 8").is_err());
        assert!(inputs("1 6560 7 8").is_ok());
        assert_eq!(inputs("1 22").unwrap().width,3);
    }
}

#[cfg(test)]
mod binding_tests {
    use super::*;

    #[test]
    fn binding_refuses_different_path_or_hash() {
        let path = repo_root().join("lean-toolchain");
        let other = repo_root().join("rust/Cargo.toml");
        let make = |sha: &str| Fingerprint { path: path.canonicalize().unwrap(), sha: sha.into(), server: None, private: None };
        assert!(bind(&make("one"),&path,&make("one")).is_ok());
        assert!(bind(&make("one"),&path,&make("two")).is_err());
        assert!(bind(&make("one"),&other,&make("one")).is_err());
        let mut changed = make("one");
        changed.private = Some("changed".into());
        assert!(bind(&make("one"),&path,&changed).is_err());
    }

    #[test]
    #[ignore = "requires a built, pinned Lean eventuality module"]
    fn terminal_eventuality_writes_bound_receipts() {
        let cancel = AtomicBool::new(false);
        for (spec,reached) in [("1 202 3 5",true),("2 202 3 5",false)] {
            let r = run(inputs(spec).unwrap(), &cancel).unwrap();
            assert_eq!(matches!(r.outcome, Outcome::Reached(_)),reached);
            let text = fs::read_to_string(&r.receipt).unwrap();
            assert!(text.contains(&format!("sha256={}",r.sha)));
            assert!(text.contains("no earlier replay PASS inherited"));
            assert!(!text.contains("SYEVT|ARTIFACT|"));
            assert_eq!(text.contains("SYEVT|AT|1"),reached);
            let route = if reached {"width-v1:5-4-3-1"} else {"width-v1:gated:5"};
            assert_eq!(r.route_id(),route);
            let field = format!("route_id={route}");
            assert!(text.contains(&field) && parse_saved(&text).is_ok());
            let wrong = if reached {"width-v1:5-4-2-1"} else {"width-v1:5-4-3-1"};
            let altered = text.replace(&field,&format!("route_id={wrong}"));
            assert!(parse_saved(&altered).err().unwrap().to_string().contains("does not match its recorded steps"));
            let legacy = text.replace(SCHEMA,LEGACY_SCHEMA).replace(&format!("{field}\n"),"");
            assert!(parse_saved(&legacy).is_ok());
            eprintln!("verified {}",r.receipt.display());
        }
    }
}

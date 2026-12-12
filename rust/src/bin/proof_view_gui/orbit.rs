
use super::*;

pub(super) const PROOFS: &[(&str, &str)] = &[
    ("EXACT  | witness membership", "SignalY.CylinderConnection.image_residue"),
    ("RESIDUE  | compatible under projection", "SignalY.CylinderConnection.hull_residue"),
    ("AFFINE  | projected hull", "SignalY.ThreeLatticeSequence.advance_alignment"),
    ("LOCK  | preserve held relation", "SignalY.ThreeLatticeSequence.advance_locked"),
    ("MEETING  | all three together", "SignalY.ThreeLatticeSequence.cycle"),
];

#[derive(Clone, Debug)]
pub(super) struct Orbit {
    pub(super) source: u8,
    pub(super) pin: u8,
    pub(super) admitted: bool,
    pub(super) candidates: Vec<u8>,
    pub(super) elapsed: Duration,
}
pub(super) fn cases() -> Vec<(u8,u8)> {
    let mut cases = vec![(4,1),(7,1),(4,2)];
    for pin in 0..3 {
        for source in 0..9 {
            if !cases.contains(&(source,pin)) { cases.push((source,pin)); }
        }
    }
    cases
}

fn parse(s: &str, source: u8, pin: u8, elapsed: Duration) -> io::Result<Orbit> {
    let err = || io::Error::other("Lean did not return a complete orbit receipt for this exact case");
    let mut admit = false;
    let mut row = None;
    let mut done = false;
    let mut candidates = Vec::new();
    for line in s.lines().filter_map(|line| line.split_once("SYORBIT|").map(|(_,r)|r.trim())) {
        let parts = line.split('|').collect::<Vec<_>>();
        match parts.as_slice() {
            ["ADMITTED"] if !admit => admit = true,
            ["CASE", a,b,prop] if row.is_none()
                && a.parse::<u8>() == Ok(source) && b.parse::<u8>() == Ok(pin) => {
                row = Some(match *prop { "true" => true, "false" => false, _ => return Err(err()) });
            }
            ["CANDIDATE", val] if row.is_some() && !done => {
                let n = val.parse::<u8>().map_err(|_| err())?;
                if n >= 9 || candidates.contains(&n) { return Err(err()); }
                candidates.push(n);
            }
            ["DONE"] if row.is_some() && !done => done = true,
            _ => return Err(err()),
        }
    }
    let admitted = row.ok_or_else(err)?;
    if !admit || !done || candidates.len() != 3 || candidates.contains(&source) != admitted {
        return Err(err());
    }
    Ok(Orbit { source,pin,admitted,candidates,elapsed })
}

pub(super) fn run(source: u8, pin: u8, cancel: &AtomicBool) -> io::Result<Orbit> {
    let vars = [("SIGNAL_Y_ORBIT_SOURCE", source.to_string()), ("SIGNAL_Y_ORBIT_RESULT", pin.to_string())];
    let (out,elapsed) = run_checker(&["lean", "--trust=0", "tools/proof-view/orbit_run.lean"],
        &[(vars[0].0, &vars[0].1), (vars[1].0, &vars[1].1)], cancel)?;
    let text = String::from_utf8_lossy(&out.stdout);
    if !out.status.success() {
        let detail = text.lines().find(|l| l.contains("error:")).unwrap_or("no Lean receipt");
        return Err(io::Error::other(format!("Orbit check failed: {detail}")));
    }
    parse(&text, source, pin, elapsed)
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn incomplete_orbit_receipt_never_counts_as_closed() {
        let body = "info: SYORBIT|ADMITTED\nSYORBIT|CASE|4|1|true\nSYORBIT|CANDIDATE|1\nSYORBIT|CANDIDATE|4\nSYORBIT|CANDIDATE|7\nSYORBIT|DONE\n";
        assert!(parse(body,4,1,Duration::ZERO).unwrap().admitted);
        assert!(parse(body,7,1,Duration::ZERO).is_err());
        assert!(parse(&body.replace("SYORBIT|ADMITTED",""),4,1,Duration::ZERO).is_err());
        assert!(parse(&body.replace("CANDIDATE|4","CANDIDATE|8"),4,1,Duration::ZERO).is_err());
    }
}

const MAGIC: &str = "Signal Y orbit container\t1";
const MODEL: &str = "two-trits-to-one\tSignalY.ProofView.Orbit.container\tSignalY.ProofView.Orbit.reverse_container";
const MAX_ARCHIVE_BYTES: u64 = 4096;

#[derive(Debug, PartialEq, Eq)]
struct Snapshot {
    source: u8,
    pin: u8,
    met: bool,
    candidates: Vec<u8>,
    focus: Option<u8>,
}
impl Snapshot {
    fn capture(orbit: &Orbit, focus: Option<u8>) -> io::Result<Self> {
        if focus.is_some_and(|n| !orbit.candidates.contains(&n)) {
            return Err(io::Error::other("selected reverse source is not in the checked container"));
        }
        Ok(Self { source: orbit.source, pin: orbit.pin, met: orbit.admitted,
            candidates: orbit.candidates.clone(), focus })
    }

    fn encode(&self) -> String {
        let candidates = self.candidates.iter().map(u8::to_string).collect::<Vec<_>>().join(",");
        let focus = self.focus.map_or_else(|| "none".into(), |n| n.to_string());
        format!("{MAGIC}\nmodel\t{MODEL}\nheld\t{}\nwitness\t{}\nmeeting\t{}\ncompatible\t{candidates}\ninspect\t{focus}\n",
            self.pin, self.source, if self.met { "met" } else { "excluded" })
    }

    fn decode(text: &str) -> io::Result<Self> {
        let bad = || io::Error::other("invalid orbit container format or unsupported version");
        let mut lines = text.lines();
        if lines.next() != Some(MAGIC) || lines.next().and_then(|l|l.strip_prefix("model\t")) != Some(MODEL) {
            return Err(bad());
        }
        let digit = |s: &str, limit:u8| -> io::Result<u8> {
            let b = s.as_bytes();
            if b.len() == 1 && b[0].is_ascii_digit() && b[0] - b'0' < limit {
                Ok(b[0] - b'0')
            } else { Err(bad()) }
        };
        let mut field = |key: &str| {
            let (k,v) = lines.next().and_then(|l|l.split_once('\t')).ok_or_else(bad)?;
            if k == key { Ok(v) } else { Err(bad()) }
        };
        let pin = digit(field("held")?,3)?;
        let source = digit(field("witness")?,9)?;
        let met = match field("meeting")? { "met" => true, "excluded" => false, _ => return Err(bad()) };
        let candidates = field("compatible")?.split(',').map(|s|digit(s,9)).collect::<io::Result<Vec<_>>>()?;
        let focus = match field("inspect")? { "none" => None, s => Some(digit(s,9)?) };
        if candidates.len() != 3 || candidates.windows(2).any(|p|p[0] >= p[1])
            || focus.is_some_and(|n|!candidates.contains(&n)) || lines.next().is_some() {
            return Err(bad());
        }
        Ok(Self { source,pin,met,candidates,focus })
    }

    fn verify(self, check: impl FnOnce(u8,u8) -> io::Result<Orbit>) -> io::Result<(Orbit, Option<u8>)> {
        let live = check(self.source,self.pin)?;
        if live.source != self.source || live.pin != self.pin {
            return Err(io::Error::other("current Lean check returned a different held result or witness"));
        }
        if live.admitted != self.met {
            return Err(io::Error::other("saved meeting status no longer matches Lean"));
        }
        if live.candidates != self.candidates {
            return Err(io::Error::other("saved compatible sources no longer match Lean"));
        }
        Ok((live,self.focus))
    }
}

fn archive_name(name: &str) -> io::Result<String> {
    if !good_bundle_name(name) {
        return Err(io::Error::other("Orbit name: 1-48 letters, digits, dashes or underscores."));
    }
    Ok(format!("signal-y-orbit-{name}.tsv"))
}

pub(super) fn save(name: &str, orbit: &Orbit, focus: Option<u8>) -> io::Result<String> {
    let file = archive_name(name)?;
    let text = Snapshot::capture(orbit,focus)?.encode();
    let mut w = OpenOptions::new().write(true).create_new(true).open(&file).map_err(|e| {
        if e.kind() == io::ErrorKind::AlreadyExists {
            io::Error::new(e.kind(), format!("Orbit already exists: {file}. Existing files are not overwritten."))
        } else { e }
    })?;
    w.write_all(text.as_bytes())?;
    w.sync_all()?;
    Ok(file)
}

fn read_snapshot(name: &str) -> io::Result<Snapshot> {
    let file = archive_name(name)?;
    let mut data = String::new();
    std::fs::File::open(&file)?.take(MAX_ARCHIVE_BYTES+1).read_to_string(&mut data)?;
    if data.len() as u64 > MAX_ARCHIVE_BYTES { return Err(io::Error::other("orbit container exceeds the size limit")); }
    Snapshot::decode(&data)
}

pub(super) fn reopen(name: &str, cancel: &AtomicBool) -> io::Result<(Orbit, Option<u8>)> {
    read_snapshot(name)?.verify(|source,pin|run(source,pin,cancel))
}

pub(super) struct Comparison {
    pub(super) names: [String; 2],
    pub(super) runs: [(Orbit, Option<u8>); 2],
    pub(super) receipt: Option<ComparisonReceipt>,
}
pub(super) struct ComparisonReceipt {
    pub(super) declarations: [String; 4],
    pub(super) elapsed: Duration,
    pub(super) toolchain: Option<String>,
    pub(super) checkout: Option<String>,
}
const PROOF_ROWS: [(&str, &str); 4] = [
    ("LEFT", "SignalY.ProofView.Orbit.checked_left"),
    ("RIGHT", "SignalY.ProofView.Orbit.checked_right"),
    ("IDENTITY", "SignalY.ProofView.Orbit.checked_identity"),
    ("PROJECTION", "SignalY.ProofView.Orbit.checked_projection"),
];

fn comparison_receipt(text: &str, pair: &Comparison, elapsed: Duration) -> io::Result<ComparisonReceipt> {
    let err = || io::Error::other("Lean comparison receipt is missing, incomplete, or does not match the saved orbits");
    let [left,right] = &pair.runs;
    let candidates = left.0.candidates.iter().map(u8::to_string).collect::<Vec<_>>().join(",");
    let expected_case = format!("CASE|{}|{}|{}|{}|{}|{}|{candidates}",
        left.0.source,right.0.source,left.0.pin,left.0.admitted,right.0.admitted,pair.same_witness());
    let mut rows = text.lines().filter_map(|l|l.split_once("SYCMP|").map(|(_,r)|r.trim()));
    for (kind,name) in PROOF_ROWS {
        if rows.next() != Some(format!("PROOF|{kind}|{name}").as_str()) { return Err(err()); }
    }
    if rows.next() != Some(expected_case.as_str()) || rows.next() != Some("DONE") || rows.next().is_some() {
        return Err(err());
    }
    Ok(ComparisonReceipt { declarations: PROOF_ROWS.map(|(_,n)|n.to_owned()), elapsed, toolchain: None, checkout: None })
}

impl Comparison {
    pub(super) fn same_witness(&self) -> bool { self.runs[0].0.source == self.runs[1].0.source }
    pub(super) fn both_met(&self) -> bool { self.runs.iter().all(|(o,_)|o.admitted) }
}
fn compare_snapshots(names: [String; 2], left: Snapshot, right: Snapshot,
                     mut check: impl FnMut(u8,u8) -> io::Result<Orbit>) -> io::Result<Comparison> {
    if left.pin != right.pin {
        return Err(io::Error::other(format!("held results differ: left B={}, right B={}; comparison is gated",left.pin,right.pin)));
    }
    let a = left.verify(&mut check)?;
    let b = right.verify(check)?;
    if a.0.candidates != b.0.candidates {
        return Err(io::Error::other("current Lean receipts disagree on the compatible sources under the same B"));
    }
    Ok(Comparison { names, runs: [a,b], receipt: None })
}
pub(super) fn compare(names: [String; 2], cancel: &AtomicBool) -> io::Result<Comparison> {
    let a = read_snapshot(&names[0]).map_err(|e|io::Error::new(e.kind(),format!("Left orbit: {e}")))?;
    let b = read_snapshot(&names[1]).map_err(|e|io::Error::new(e.kind(),format!("Right orbit: {e}")))?;
    let mut pair = compare_snapshots(names,a,b,|source,pin|run(source,pin,cancel))?;
    let [left,right] = &pair.runs;
    let a = left.0.source.to_string();
    let b = left.0.pin.to_string();
    let c = right.0.source.to_string();
    let toolchain = std::fs::read_to_string(repo_root().join("lean-toolchain")).ok().map(|s|s.trim().to_owned());
    let checkout = Command::new("git").args(["rev-parse","HEAD"]).current_dir(repo_root()).output().ok()
        .filter(|out|out.status.success()).and_then(|out|String::from_utf8(out.stdout).ok()).map(|s|s.trim().to_owned());
    let (out,elapsed) = run_checker(&["lean","--trust=0","tools/proof-view/orbit_run.lean"],
        &[("SIGNAL_Y_ORBIT_SOURCE",&a),("SIGNAL_Y_ORBIT_RESULT",&b),("SIGNAL_Y_COMPARE_RIGHT",&c)],cancel)?;
    let text = String::from_utf8_lossy(&out.stdout);
    if !out.status.success() {
        let detail = text.lines().find(|l| l.contains("error:")).unwrap_or("no Lean comparison receipt");
        return Err(io::Error::other(format!("Comparison proof failed: {detail}")));
    }
    let mut receipt = comparison_receipt(&text,&pair,elapsed)?;
    receipt.toolchain = toolchain;
    receipt.checkout = checkout;
    pair.receipt = Some(receipt);
    Ok(pair)
}

#[cfg(test)]
mod archive_tests {
    use super::*;
    fn orbit() -> Orbit {
        Orbit { source: 4, pin: 1, admitted: true, candidates: vec![1,4,7], elapsed: Duration::ZERO }
    }

    #[test]
    fn comparison_requires_one_b_and_keeps_both_witnesses() {
        let names = ["left".into(),"right".into()];
        let left = Snapshot::capture(&orbit(),Some(1)).unwrap();
        let other = Orbit { source: 7, ..orbit() };
        let right = Snapshot::capture(&other,Some(4)).unwrap();
        let mut calls = vec![];
        let result = compare_snapshots(names.clone(),left,right,|a,b| {
            calls.push((a,b));
            Ok(Orbit { source:a,..orbit() })
        }).unwrap();
        assert_eq!(calls,[(4,1),(7,1)]);
        let rows = PROOF_ROWS.map(|(k,n)|format!("SYCMP|PROOF|{k}|{n}")).join("\n");
        let text = format!("{rows}\nSYCMP|CASE|4|7|1|true|true|false|1,4,7\nSYCMP|DONE");
        assert!(comparison_receipt(&text,&result,Duration::ZERO).is_ok());
        assert!(comparison_receipt(&text.replace("4|7|1","4|8|1"),&result,Duration::ZERO).is_err());
        assert!(comparison_receipt(&text.replace("SYCMP|DONE",""),&result,Duration::ZERO).is_err());
        assert!(!result.same_witness() && result.both_met());
        assert_eq!((result.runs[0].1,result.runs[1].1),(Some(1),Some(4)));
        let left = Snapshot::capture(&orbit(),None).unwrap();
        let right = Snapshot::capture(&Orbit { pin:2,..orbit() },None).unwrap();
        assert!(compare_snapshots(names,left,right,|_,_|panic!("must not run a mismatched B")).is_err());
    }
    #[test]
    fn preserves_the_candidate_address_but_requires_fresh_matching_evidence() {
        let snapshot = Snapshot::capture(&orbit(),Some(7)).unwrap();
        let s = snapshot.encode();
        let decoded = Snapshot::decode(&s).unwrap();
        assert_eq!(snapshot,decoded);
        let (live,focus) = decoded.verify(|a,b| {
            assert_eq!((a,b),(4,1));
            Ok(orbit())
        }).unwrap();
        assert_eq!((live.source,live.pin,focus),(4,1,Some(7)));
        let bad = Snapshot::decode(&s.replace("1,4,7","1,4,8").replace("inspect\t7","inspect\t8")).unwrap();
        assert!(bad.verify(|_,_|Ok(orbit())).unwrap_err().to_string().contains("compatible sources"));
        let wrong = Snapshot::decode(&s.replace("meeting\tmet","meeting\texcluded")).unwrap();
        assert!(wrong.verify(|_,_|Ok(orbit())).unwrap_err().to_string().contains("meeting status"));
        assert!(Snapshot::decode(&s.replace("inspect\t7","inspect\t8")).is_err());
        assert!(Snapshot::decode(&s.replace("held\t1","held\t3")).is_err());
        assert!(Snapshot::decode(&(s+"other\t1\n")).is_err());
        assert!(archive_name("../secret").is_err());
    }
}

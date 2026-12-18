#[path = "witness_intake.rs"]
mod witness_intake;
#[path = "signed_window.rs"]
mod signed_window;
mod nested_outer;
mod chapter8;
mod chapter8_runs;
mod run_catalog;
#[path = "eventuality.rs"]
mod eventuality;
#[path = "orbit.rs"]
mod orbit;
#[path = "export.rs"]
mod export;
#[path = "batch.rs"]
mod batch;
#[path = "tracework_certificate.rs"]
mod tracework_certificate;
#[path = "registered_handoff.rs"]
mod registered_handoff;
#[path = "repo_container_archive.rs"]
mod repo_container_archive;
use batch::Batch;


use super::*;
use crossterm::{
    cursor::{Hide, MoveTo, Show}, event::{self, Event, KeyCode as K, KeyEventKind, KeyModifiers},
    execute, queue, style::{Color, Print, ResetColor, SetBackgroundColor, SetForegroundColor},
    terminal::{self, BeginSynchronizedUpdate, Clear, ClearType, EndSynchronizedUpdate, EnterAlternateScreen, LeaveAlternateScreen},
};
use std::{sync::{Arc, atomic::{AtomicBool, Ordering}, mpsc::{self, Receiver}}, thread, time::{Duration, Instant}};
use unicode_width::UnicodeWidthChar;

#[cfg(test)]
const WALKTHROUGH_BUNDLE: &str = "Signal Y starter.sybundle";
#[cfg(test)]
const WALKTHROUGH_REPORT: &str = "walkthrough-comparison.txt";

const INK: Color = Color::Rgb { r: 234, g: 235, b: 250 };
const DIM: Color = Color::Rgb { r: 154, g: 158, b: 187 };
const CYAN: Color = Color::Rgb { r: 100, g: 245, b: 226 };
const VIOLET: Color = Color::Rgb { r: 192, g: 156, b: 255 };
const BLUE: Color = Color::Rgb { r: 135, g: 184, b: 255 };
const GOLD: Color = Color::Rgb { r: 255, g: 199, b: 114 };
const RED: Color = Color::Rgb { r: 255, g: 125, b: 162 };
const GREEN: Color = Color::Rgb { r: 140, g: 245, b: 168 };
const BASE: Color = Color::Rgb { r: 14, g: 14, b: 26 };
const PANEL: Color = Color::Rgb { r: 34, g: 32, b: 60 };
const ACTIVE: Color = Color::Rgb { r: 48, g: 58, b: 93 };
const RULE: Color = Color::Rgb { r: 66, g: 67, b: 108 };
const CARD: Color = Color::Rgb { r: 23, g: 24, b: 43 };
const TOP: Color = Color::Rgb { r: 39, g: 30, b: 69 };

#[derive(Clone)]
enum Shelf { Start, Modules, Theorems(String), Bundle, Orbits, Preimages }
#[derive(Clone, Copy)]
enum Mode { Replay, Fresh, Source, ExactReplay }
impl Mode {
    fn label(self) -> &'static str {
        match self { Self::Replay => "Module replay", Self::Fresh => "Fresh replay", Self::Source => "Source recheck", Self::ExactReplay => "Exact module replay" }
    }
}
struct Receipt {
    module: String,
    referent: String,
    mode: Mode,
    exit: Option<i32>,
    passed: bool,
    elapsed: Duration,
    command: String,
    output: Vec<String>,
}

fn check_module(mode: Mode, module: &str, referent: &str, cancel: &AtomicBool) -> io::Result<Receipt> {
    if !lean_name(module) || !module_matches(module)?.iter().any(|m| m == module) {
        return Err(io::Error::other("no tracked source module for this exact referent"));
    }
    let source = format!("{}.lean", module.replace('.', "/"));
    let args = match mode {
        Mode::Replay => vec!["env", "leanchecker", "-v", module],
        Mode::Fresh => vec!["env", "leanchecker", "--fresh", "-v", module],
        Mode::Source => vec!["env", "lean", "--trust=0", &source],
        Mode::ExactReplay => vec!["env", "lean", "tools/proof-view/replay_exact.lean"],
    };
    let exact = matches!(mode, Mode::ExactReplay);
    let (out, elapsed) = run_checker(&args[1..], &if exact { vec![("SIGNAL_Y_EXACT_REPLAY", module)] } else { vec![] }, cancel)?;
    let decode = |b: &[u8]| String::from_utf8_lossy(b).lines().map(str::to_owned).collect::<Vec<_>>();
    let mut output = decode(&out.stdout);
    output.extend(decode(&out.stderr));
    let reported = |stage: &str| {
        let marker = format!("SYREPLAY|{stage}|{module}");
        output.iter().any(|l| l.ends_with(&marker))
    };
    if exact && !reported("READY") {
        return Err(io::Error::other(format!("No compiled module admitted for replay. {}", output.join("\n"))));
    }
    let passed = out.status.success() && (!exact || reported("PASSED"));
    Ok(Receipt {
        module: module.into(), referent: referent.into(), mode, exit: out.status.code(),
        passed, elapsed, command: if exact { format!("Exact kernel replay: {module}") }
            else { format!("lake {}", args.join(" ")) }, output,
    })
}

fn run_checker(args: &[&str], extra: &[(&str,&str)], cancel: &AtomicBool) -> io::Result<(std::process::Output, Duration)> {
    let lake_env = Command::new("lake").arg("env").current_dir(repo_root()).output()?;
    if !lake_env.status.success() {
        return Err(io::Error::other(format!("Lake environment: {}", String::from_utf8_lossy(&lake_env.stderr))));
    }
    let values = String::from_utf8(lake_env.stdout).map_err(io::Error::other)?;
    let vars: BTreeMap<_, _> = values.lines().filter_map(|l| l.split_once('=')).collect();
    let sysroot = vars.get("LEAN_SYSROOT").ok_or_else(|| io::Error::other("Lake did not report a Lean toolchain"))?;
    let path = Path::new(sysroot).join("bin").join(format!("{}{}", args[0], env::consts::EXE_SUFFIX));
    let cancelled = || io::Error::new(io::ErrorKind::Interrupted, "check cancelled; no result recorded");
    if cancel.load(Ordering::Relaxed) { return Err(cancelled()); }
    let t = Instant::now();
    let mut cmd = Command::new(path);
    cmd.args(&args[1..]).envs(vars);
    for key in ["SIGNAL_Y_EXACT_REPLAY","SIGNAL_Y_ORBIT_SOURCE","SIGNAL_Y_ORBIT_RESULT","SIGNAL_Y_COMPARE_RIGHT","SIGNAL_Y_EVENTUAL_WITNESS","SIGNAL_Y_EVENTUAL_RESULT","SIGNAL_Y_EVENTUAL_BUDGET","SIGNAL_Y_EVENTUAL_WIDTH","SIGNAL_Y_INTAKE_MODE","SIGNAL_Y_INTAKE_B","SIGNAL_Y_INTAKE_W","SIGNAL_Y_INTAKE_CAP"] { cmd.env_remove(key); }
    cmd.envs(extra.iter().copied());
    let mut child = cmd.current_dir(repo_root()).stdin(Stdio::null())
        .stdout(Stdio::piped()).stderr(Stdio::piped()).spawn()?;
    let read = |mut pipe: Box<dyn Read + Send>| {
        thread::spawn(move || -> io::Result<Vec<u8>> {
            let mut data = Vec::new();
            (&mut pipe).take(512 * 1024).read_to_end(&mut data)?;
            io::copy(&mut pipe, &mut io::sink())?;
            Ok(data)
        })
    };
    let stdout = read(Box::new(child.stdout.take().unwrap()));
    let stderr = read(Box::new(child.stderr.take().unwrap()));
    let exit = loop {
        if cancel.load(Ordering::Relaxed) {
            let _ = child.kill();
            let _ = child.wait();
            return Err(cancelled());
        }
        if let Some(status) = child.try_wait()? { break status; }
        thread::sleep(Duration::from_millis(40));
    };
    let elapsed = t.elapsed();
    let finish = |t: thread::JoinHandle<io::Result<Vec<u8>>>| t.join().map_err(|_| io::Error::other("check output reader failed"))?;
    Ok((std::process::Output { status: exit, stdout: finish(stdout)?, stderr: finish(stderr)? }, elapsed))
}

type Outcome = Result<Reply, String>;
enum Reply { Trace(Box<View>), Modules(Vec<String>), Theorems(String, Vec<String>), Check(Receipt), Batch(Box<Batch>), Progress(String), Orbit(orbit::Orbit), OpenedOrbit(orbit::Orbit, Option<u8>), Compared(orbit::Comparison), ComparedRuns(Box<eventuality::Comparison>), StepProof(usize, Box<View>), CheckedBundle(Box<View>,Bundle,BTreeSet<eventuality::StepAttachment>,eventuality::CheckedInputs), CheckedBundleCopy(String,usize), BundleGate(export::GateReport), BundleMove(Box<eventuality::Comparison>,usize,StepProof), ReverseMove(eventuality::Run, Option<usize>), ReverseDeclaration(usize, Box<View>), ReverseCandidate(std::path::PathBuf,usize,u16,eventuality::CandidateVerdict), ReverseNested(std::path::PathBuf,usize,Option<u16>,bool), ReverseWithheld(std::path::PathBuf,usize,String), ReverseReceiptVerdict(io::Result<String>, Option<eventuality::ReversePathComparison>), HistoricalReceiptVerdict(usize,io::Result<(String,Vec<eventuality::PrefixDeclaration>)>), HistoricalExcerptPaste(io::Result<String>), ReopenedStep(Box<eventuality::Comparison>, usize, StepProof), Ran(eventuality::Run, Option<String>), RepoCertificate(tracework_certificate::Verdict), RegisteredHandoff(registered_handoff::Verdict), RepositoryFormation(registered_handoff::FormationReceipt), RepositoryHistoryCheck(Result<(),String>), WitnessIntake(witness_intake::Receipt, Option<String>), SignedIntake(signed_window::Display, Option<String>), ReopenedSignedParent(signed_window::ParentReceipt, Option<String>), ReopenedIntake(witness_intake::Receipt, Option<String>), ReopenedNestedOuter(nested_outer::Observation), AttachedNestedInner(nested_outer::Observation,nested_outer::Attached), ReopenedNestedJoin(nested_outer::Observation,nested_outer::Attached) }
#[derive(Clone, Copy)]
enum BundleFile { Save, Load, RecheckCopy, ExportGate, ExportGateText, Export, SaveOrbit, OpenOrbit, CompareOrbits, ExportComparison, ExportStep, OpenStep, RunEventuality, OpenEventuality, CompareEventualities, CheckWitness, ExportWitness, OpenWitnessReceipt, OpenReverseComparison, RecheckReverseCandidate, RecheckNested, AttachNestedInner }
impl BundleFile {
    fn label(self) -> &'static str {
        match self {
            Self::Save => "Save bundle",
            Self::Load => "Load bundle: saved name or local .sybundle path",
            Self::RecheckCopy => "Recheck bundle into new copy (old-name | new-name)",
            Self::Export => "Export receipt for bundle",
            Self::ExportGate => "Export last bundle gate report",
            Self::ExportGateText => "Export last bundle gate as plain text",
            Self::SaveOrbit => "Save orbit container",
            Self::OpenOrbit => "Reopen orbit container",
            Self::CompareOrbits => "Compare orbit containers (left-name right-name)",
            Self::ExportComparison => "Export checked comparison receipt",
            Self::ExportStep => "Export pinned step receipt",
            Self::OpenStep => "Recheck portable step receipt",
            Self::OpenReverseComparison => "Open saved comparison .txt",
            Self::RunEventuality => "Eventuality intake",
            Self::OpenEventuality => "Reopen eventuality: local TXT path or receipt filename",
            Self::CompareEventualities => "Compare eventuality receipts",
            Self::CheckWitness => "Finite witness intake",
            Self::ExportWitness => "Export finite intake receipt",
            Self::AttachNestedInner => "Attach a separate .txt receipt for the exact first move",
            Self::RecheckNested => "Intermediate word or missing for the held pair",
            Self::RecheckReverseCandidate => "Candidate word for the held move",
            Self::OpenWitnessReceipt => "Reopen finite intake: local HTML path or receipt name",
        }
    }
}
struct StepProof {
    step: usize,
    view: Box<View>,
    path: Vec<String>,
    selected: usize,
}

#[derive(Clone,Copy)]
enum MoveEntry { Detail, FromResult, AtPin }

struct AddedLayers {
    pins: Vec<eventuality::StepAttachment>,
    cursor: usize,
    offset: usize,
    manifest: Option<String>,
    intake: Option<RepoIntake>,
}

#[derive(Default)]
struct RepoIntake {
    result: String,
    checkout: String,
    edit_checkout: bool,
}

// The first bounded repository container follows the viewer's own
// documented entry point to the exact Lean obligation used by a move.
const PROOF_VIEW_LAYERS: [(&str,&str,&str);5] = [
    ("Repository documentation","tools/proof-view/LAYER-EVIDENCE.md","--bin proof_view -- --gui"),
    ("Rust entry point","rust/src/bin/proof_view.rs","return gui::run(target);"),
    ("Rust to Lean boundary","rust/src/bin/proof_view_gui/eventuality.rs","let (out,elapsed) = run_checker(&[\"lean\",\"--trust=0\",\"tools/proof-view/eventuality_run.lean\"]"),
    ("Lean execution","tools/proof-view/eventuality_run.lean","tape.extend (current.formHop next drop h (index != withhold))"),
    ("Lean declaration","SignalY/ProofViewEventuality.lean","theorem step_from"),
];

fn repo_layer_text(root: &Path, path: &str) -> Result<String,String> {
    let source = root.join(path);
    let bad = || format!("Missing or unreadable source: {path}");
    if !std::fs::symlink_metadata(&source).is_ok_and(|meta|meta.is_file()) { return Err(bad()); }
    let source = source.canonicalize().map_err(|_|bad())?;
    if !source.starts_with(root) { return Err(format!("Source leaves repository: {path}")); }
    let mut text = String::new();
    std::fs::File::open(&source).map_err(|_|bad())?.take(2_000_001)
        .read_to_string(&mut text).map_err(|_|bad())?;
    if text.len()>2_000_000 { return Err(format!("Source exceeds bound: {path}")); }
    Ok(text)
}

fn repo_layer_witness(root: &Path, path: &str, anchor: &str) -> Result<(usize,String),String> {
    let text = repo_layer_text(root,path)?;
    let mut hits = text.lines().enumerate().filter(|(_,row)| row.contains(anchor));
    match (hits.next(),hits.next()) {
        (Some((i,row)),None) if !row.chars().any(|ch|ch.is_control() && ch!='\t') => Ok((i+1,row.trim().to_owned())),
        _ => Err(format!("Expected one exact source anchor: {path}")),
    }
}

struct RepoLayers {
    pin: Option<eventuality::StepAttachment>,
    tracework_certificate: bool,
    generated: bool,
    reopened: bool,
    has_prior_check: bool,
    discovery_gate: Option<&'static str>,
    registered: Option<registered_handoff::Handoff>,
    registered_verdict: Option<registered_handoff::Verdict>,
    formation: Option<registered_handoff::FormationReceipt>,
    formation_history: Option<registered_handoff::FormationReceipt>,
    formation_history_check: Option<Result<(),String>>,
    certificate_verdict: Option<tracework_certificate::Verdict>,
    certificate_receipt_path: Option<String>,
    certificate_history: Option<tracework_certificate::HistoricalReceipt>,
    root: std::path::PathBuf,
    result: String,
    sources: Vec<(String,String,String)>,
    witness: Vec<Result<(usize,String),String>>,
    cursor: usize,
}

impl RepoLayers {
    fn new(root: &Path,pin: eventuality::StepAttachment) -> Self {
        Self::build(root.canonicalize().unwrap_or_else(|_|root.to_owned()),Some(pin),
            "Trace a retained move from the proof viewer into Lean.".into(),
            PROOF_VIEW_LAYERS.iter().map(|(label,path,anchor)|(label.to_string(),path.to_string(),anchor.to_string())).collect())
    }

    fn build(root: std::path::PathBuf,pin: Option<eventuality::StepAttachment>,result: String,sources: Vec<(String,String,String)>) -> Self {
        let witness = sources.iter().map(|(_,path,anchor)|repo_layer_witness(&root,path,anchor)).collect();
        Self {pin,root,result,sources,witness,cursor:0,tracework_certificate:false,generated:false,reopened:false,has_prior_check:false,discovery_gate:None,registered:None,registered_verdict:None,formation:None,formation_history:None,formation_history_check:None,certificate_verdict:None,
            certificate_receipt_path:None,certificate_history:None}
    }

    fn from_result(intake: &RepoIntake) -> Result<Self,String> {
        let result = &intake.result;
        if result.trim().is_empty() || result.len()>120 || result.chars().any(char::is_control) {
            return Err("Enter a held result up to 120 bytes.".into());
        }
        let chosen = intake.checkout.trim().trim_matches('"');
        let checkout = if chosen.is_empty() { repo_root() } else { Path::new(chosen) };
        if !checkout.is_absolute() || chosen.starts_with("//") || chosen.starts_with(r"\\") || !checkout.is_dir() {
            return Err("Use an absolute local checkout folder, or leave it blank.".into());
        }
        let root = checkout.canonicalize().map_err(|e|format!("Could not open checkout: {e}"))?;
        let mut handoff = registered_handoff::for_result(result);
        let docs = ["README.md","SIGNAL-Y.md","ARCHITECTURE.md","VERIFICATION.md"];
        let mut sources = Vec::new();
        for doc in docs {
            let mut anchors = vec![result.clone()];
            if let Some(check) = handoff {
                anchors.push(format!("`{}`",check.theorem.rsplit('.').next().unwrap_or_default()));
            }
            if let Some(anchor) = anchors.into_iter().find(|anchor|repo_layer_witness(&root,doc,anchor).is_ok()) {
                let label = if anchor==*result {"Exact wording match (not a proof)"} else {"Documentation names the declaration"};
                sources.push((label.into(),doc.into(),anchor));
            }
        }
        let mut gate = "No approved Lean handoff for the exact held wording.";
        if let Some(check) = handoff {
            let (path,anchor) = (check.source(),check.anchor());
            if repo_layer_witness(&root,&path,&anchor).is_ok() {
                sources.push(("Candidate Lean declaration".into(),path,anchor));
            } else {
                handoff = None;
                gate = "Registered declaration is missing or ambiguous in this checkout.";
            }
        }
        let mut model = Self::build(root,None,result.clone(),sources);
        model.generated = true;
        model.discovery_gate = handoff.is_none().then_some(gate);
        model.registered = handoff;
        Ok(model)
    }

    fn from_manifest(chosen: &str,pin: Option<eventuality::StepAttachment>) -> Result<Self,String> {
        let saved = repo_container_archive::saved_path(chosen);
        let path = saved.as_deref().unwrap_or_else(||Path::new(chosen));
        if !path.is_absolute() || chosen.starts_with("//") || chosen.starts_with(r"\\") ||
            path.extension().and_then(|ext|ext.to_str())!=Some("tsv") ||
            !std::fs::symlink_metadata(path).is_ok_and(|meta|meta.is_file())
        { return Err("Use an absolute path to a regular local .tsv manifest.".into()); }
        let mut text = String::new();
        std::fs::File::open(path).map_err(|e|e.to_string())?.take(repo_container_archive::LIMIT+1)
            .read_to_string(&mut text).map_err(|e|e.to_string())?;
        if matches!(text.lines().next(), Some(repo_container_archive::SCHEMA | repo_container_archive::FORMATION_SCHEMA)) {
            return repo_container_archive::open(&text);
        }
        if text.len()>16_384 { return Err("Manifest exceeds 16 KiB.".into()); }
        let root = path.parent().ok_or("Manifest must sit in the repository root.")?
            .canonicalize().map_err(|e|format!("Could not open repository: {e}"))?;
        let mut lines = text.lines();
        if lines.next()!=Some("signal-y-repo-layers-v1") { return Err("Unrecognized repository manifest.".into()); }
        let result = lines.next().and_then(|line|line.strip_prefix("result="))
            .filter(|s|!s.trim().is_empty() && s.len()<=120 && !s.chars().any(char::is_control))
            .ok_or("A bounded result= statement is required.")?.to_owned();
        let math = lines.next().and_then(|line|line.strip_prefix("math="));
        let linked = math == Some(eventuality::STEP);
        if math == Some(tracework_certificate::NAME) {
            return Err("Tracework certificates are outside this finite replay release.".into());
        }
        let certificate = false;
        let registered = math.and_then(|s|s.strip_prefix("registered:")).and_then(registered_handoff::find);
        if !linked && !certificate && registered.is_none() && math != Some("gated") {
            return Err("Set math=gated or name a supported exact Lean handoff.".into());
        }
        if certificate && lines.next().and_then(|line|line.strip_prefix("table_sha256=")) != Some(tracework_certificate::TABLE_SHA) {
            return Err("The Tracework handoff must name the exact exported table digest.".into());
        }
        let mut sources = Vec::new();
        for row in lines {
            let cells: Vec<_> = row.split('\t').collect();
            let [label,file,anchor] = cells.as_slice() else { return Err("Expected label, relative source path and anchor separated by tabs.".into()); };
            if [label,file,anchor].iter().any(|s|s.trim().is_empty() || s.len()>240 || s.chars().any(char::is_control))
                || file.contains([':', '\\']) || file.split('/').any(|part|matches!(part,""|"."|".."))
                || sources.len()>=6
            { return Err("Invalid source row or too many pins (limit: six).".into()); }
            sources.push((label.to_string(),file.to_string(),anchor.to_string()));
        }
        if sources.is_empty() { return Err("At least one source pin is required.".into()); }
        if linked && sources.last().is_none_or(|(_,_,anchor)|!anchor.contains(eventuality::STEP)) {
            return Err("The last source pin must point to the exact Lean step theorem.".into());
        }
        if certificate && !tracework_certificate::SOURCE_HASHES.iter()
            .all(|(file,_)|sources.iter().any(|(_,path,_)|path==file)) {
            return Err("The certificate requires the Tracework constructor and positive test source pins.".into());
        }
        if let Some(check) = registered {
            if result!=check.result ||
                sources.last().is_none_or(|(_,path,anchor)|*path!=check.source() || *anchor!=check.anchor())
            { return Err("The registered handoff requires its approved result and exact Lean source pin.".into()); }
            if check.linked_evidence_paths().any(|required|!sources.iter().any(|(_,file,_)|file==required)) {
                return Err("The registered handoff requires all of its separate evidence pins.".into());
            }
        }
        let pin = if linked { pin } else { None };
        let mut model = Self::build(root,pin,result,sources);
        model.tracework_certificate = certificate;
        model.registered = registered;
        Ok(model)
    }

    fn gate(&self) -> Option<String> {
        if self.reopened && self.root.canonicalize().ok().as_ref()!=Some(&self.root) {
            return Some("Saved checkout is unavailable or has moved.".into());
        }
        for (index,(_,path,anchor)) in self.sources.iter().take(self.cursor+1).enumerate() {
            match (&self.witness[index],repo_layer_witness(&self.root,path,anchor)) {
                (Ok(saved),Ok(now)) if saved==&now => {}
                (Err(message),_) => return Some(message.clone()),
                (_,Err(message)) => return Some(message),
                _ => return Some(format!("Source pin changed: {path}. Reopen the container.")),
            }
        }
        None
    }
}

enum BundleRow {
    Proof(String,Route),
    Move(eventuality::StepAttachment),
}

struct DeclarationFrame {
    name: String,
    edge: Option<String>,
    selected: usize,
    offset: usize,
}
impl DeclarationFrame {
    fn new(name: String, edge: Option<String>) -> Self {
        Self {name,edge,selected:0,offset:0}
    }
}

struct ReverseDeclaration {
    view: Box<View>,
    path: Vec<DeclarationFrame>,
    path_offset: Option<usize>,
}
impl ReverseDeclaration {
    fn new(view: Box<View>) -> Self {
        let start = DeclarationFrame::new(view.root.clone(),None);
        Self {view,path:vec![start],path_offset:None}
    }

    fn path_lines(&self, width: usize) -> Vec<String> {
        self.path.iter().enumerate().flat_map(|(i,frame)|{
            let via = frame.edge.as_deref().unwrap_or("step theorem");
            wrap(&format!("  {i}. [{via}] {}",frame.name),width)
        }).collect()
    }

    fn follow(&mut self) -> Result<bool,&'static str> {
        let frame = self.path.last().expect("declaration path starts at the checked root");
        let Some((kind,name)) = self.view.nodes[&frame.name].refs.get(frame.selected) else {
            return Ok(false);
        };
        if !self.view.nodes.get(name).is_some_and(|node| !node.kind.is_empty()) {
            return Err("GATED: Lean did not expand this reference within the query boundary.");
        }
        if self.path.iter().any(|f| &f.name==name) {
            return Err("GATED: This declaration is already on the current path.");
        }
        self.path.push(DeclarationFrame::new(name.clone(),Some(kind.clone())));
        Ok(true)
    }
}

#[derive(Clone,Copy,Debug,PartialEq,Eq)]
enum SourcePosition { Match, Gate, Row(usize) }

struct WalkthroughVerdict {
    passed: bool,
    detail: String,
    offset: usize,
}

struct WalkthroughReview {
    name: String,
    bundle: std::path::PathBuf,
    data: String,
    report: String,
    inputs: [String;2],
    details: Vec<String>,
    matched_move: String,
    offset: usize,
}

struct HistoricalComparison {
    saved: export::SavedReverseComparison,
    offset: usize,
    checks: [Option<io::Result<String>>;2],
    declarations: [Vec<eventuality::PrefixDeclaration>;2],
    opened: Option<(usize,usize,usize)>,
    source: Option<(usize,usize,SourcePosition)>,
}
impl HistoricalComparison {
    fn highlighted(&self,side: usize,index: usize) -> Option<&eventuality::PrefixDeclaration> {
        let checked = match self.checks[side].as_ref()? {
            Ok(_) => &self.declarations[side],
            Err(err) => &eventuality::PathMismatch::from_error(err)?.prefix,
        };
        checked.get(index).filter(|decl|decl.incoming.is_some())
    }

    fn copy_selected(&self) -> Option<String> {
        let (side,edge,_) = self.opened?;
        self.excerpt(side,edge)
    }

    fn excerpt(&self,side: usize,edge: usize) -> Option<String> {
        let label = if side==0 {"held"} else {"pasted"};
        let input = &self.saved.inputs.as_ref()?[side];
        eventuality::archived_declaration_excerpt(input,label,edge,self.highlighted(side,edge)?)
    }

    fn source_boundary(&self,side: usize) -> (usize,Option<&eventuality::PathMismatch>) {
        match &self.checks[side] {
            Some(Ok(_)) => (self.declarations[side].len().saturating_sub(1),None),
            Some(Err(err)) => eventuality::PathMismatch::from_error(err)
                .map_or((0,None),|gate|(gate.prefix.len().saturating_sub(1),Some(gate))),
            None => (0,None),
        }
    }

    fn match_excerpt(&self,text: &str) -> Result<(usize,usize), &'static str> {
        if text.len()>REVERSE_PATH_LIMIT { return Err("Excerpt is too large."); }
        if self.saved.inputs.is_none() { return Err("This report has no archived receipts."); }
        // Windows clipboard transports the same text as either LF or CRLF.
        let normal = |s: &str| s.strip_prefix('\u{feff}').unwrap_or(s).replace("\r\n","\n");
        let text = normal(text);
        let mut lines = text.lines();
        if lines.next()!=Some("Signal Y | Checked declaration excerpt") {
            return Err("Paste a copied checked declaration excerpt, not a receipt.");
        }
        let side = match lines.nth(1) {
            Some("Archived side: held") => 0,
            Some("Archived side: pasted") => 1,
            _ => return Err("Excerpt does not name an archived side."),
        };
        let edge = lines.nth(2).and_then(|s|s.strip_prefix("Edge "))
            .and_then(|s|s.split_once(": ")).and_then(|(n,_)|n.parse::<usize>().ok())
            .ok_or("Excerpt does not name an exact edge.")?;
        if self.checks[side].is_none() { return Err("Recheck this archived receipt first with H or P."); }
        let expected = self.excerpt(side,edge).ok_or("That edge is not checked on this archived receipt.")?;
        if normal(&expected)!=text { return Err("Excerpt differs from the checked receipt in this report."); }
        Ok((side,edge))
    }

    fn focus(&self) -> (String,Option<eventuality::ArchivedFocus>) {
        self.saved.inputs.as_ref().map_or_else(
            ||(String::new(),None),|inputs|eventuality::compare_archived_verdicts(inputs,&self.checks))
    }
}
struct ReverseTrace {
    run: eventuality::Run,
    position: usize,
    declaration: Option<ReverseDeclaration>,
}

impl ReverseTrace {
    fn steps(&self) -> &[eventuality::Step] {
        match &self.run.outcome {
            eventuality::Outcome::Reached(steps) => steps,
            eventuality::Outcome::Gated {..} => &[],
        }
    }

    fn back_step(&self) -> Option<(usize,&eventuality::Step)> {
        let index = self.position.checked_sub(1)?;
        Some((index,self.steps().get(index)?))
    }

    fn path_receipt(&self) -> Option<String> {
        let browser = self.declaration.as_ref()?;
        let (i,step) = self.back_step()?;
        let input = self.run.input;
        let mut receipt = format!(
            "{}\nroute_id={}\nheld_b={}\nretained_a={}\ninput_width={}\nbudget={}\nforward_step={}\nforward_move={} -> {}\nforward_width={} -> {}\nread_backward={} -> {}\nlean_artifact_sha256={}\nroot={}\n",
            eventuality::REVERSE_PATH_SCHEMA,self.run.route_id(),input.pin,input.source,input.width,input.budget,i+1,
            step.from,step.to,step.from_width,step.to_width,step.to,step.from,self.run.sha,browser.view.root);
        for frame in browser.path.iter().skip(1) {
            if let Some(kind) = &frame.edge { receipt.push_str(&format!("edge=[{kind}] {}\n",frame.name)); }
        }
        receipt.push_str(eventuality::REVERSE_PATH_SCOPE);
        receipt.push('\n');
        Some(receipt)
    }

    fn current(&self) -> (u16,u8) {
        self.position.checked_sub(1).and_then(|i|self.steps().get(i))
            .map_or((self.run.input.source,self.run.input.width),|s|(s.to,s.to_width))
    }
}

#[cfg(windows)]
fn write_path_clipboard(text: &str) -> io::Result<()> {
    use std::os::windows::process::CommandExt;
    use std::process::Stdio;
    let root = std::env::var_os("SystemRoot").ok_or_else(||io::Error::other("Windows system directory unavailable"))?;
    let clip = std::path::PathBuf::from(root).join("System32").join("clip.exe");
    // Explicit UTF-16LE BOM so Lean identifiers are not interpreted in the console code page.
    let bytes: Vec<u8> = std::iter::once(0xfeff).chain(text.encode_utf16()).flat_map(u16::to_le_bytes).collect();
    let mut child = Command::new(clip).creation_flags(0x08000000) // CREATE_NO_WINDOW
        .stdin(Stdio::piped()).stdout(Stdio::null()).stderr(Stdio::null()).spawn()?;
    let sent = child.stdin.take().expect("clipboard stdin was piped").write_all(&bytes);
    let exit = child.wait()?;
    sent?;
    if exit.success() { Ok(()) } else { Err(io::Error::other(format!("Windows clipboard returned {exit}"))) }
}

#[cfg(not(windows))]
fn write_path_clipboard(_: &str) -> io::Result<()> {
    Err(io::Error::new(io::ErrorKind::Unsupported,"Clipboard copy is available in the Windows viewer"))
}

const REVERSE_PATH_LIMIT: usize = 16*1024;

#[cfg(windows)]
fn read_path_clipboard() -> io::Result<String> {
    use std::os::windows::process::CommandExt;
    let root = std::env::var_os("SystemRoot").ok_or_else(||io::Error::other("Windows system directory unavailable"))?;
    let exe = std::path::PathBuf::from(root).join("System32/WindowsPowerShell/v1.0/powershell.exe");
    let script = "$ErrorActionPreference='Stop'; [Console]::OutputEncoding=[Text.UTF8Encoding]::new($false); $t=Get-Clipboard -Raw -Format Text; if ([string]::IsNullOrWhiteSpace($t)) {exit 2}; if ([Text.Encoding]::UTF8.GetByteCount($t) -gt 16384) {exit 3}; [Console]::Write($t)";
    let output = Command::new(exe).creation_flags(0x08000000)
        .args(["-NoProfile","-NonInteractive","-Command",script]).stdin(Stdio::null()).output()?;
    match output.status.code() {
        Some(0) => String::from_utf8(output.stdout).map_err(io::Error::other),
        Some(2) => Err(io::Error::other("Clipboard contains no receipt text")),
        Some(3) => Err(io::Error::other("Reverse path receipt is too large")),
        _ => Err(io::Error::other("Could not read text from the Windows clipboard")),
    }
}

#[cfg(not(windows))]
fn read_path_clipboard() -> io::Result<String> {
    Err(io::Error::new(io::ErrorKind::Unsupported,"Clipboard paste is available in the Windows viewer"))
}

struct BundleAnchor {
    pair: Option<Box<eventuality::Comparison>>,
    side: Option<usize>,
    step: usize,
    proof: Option<StepProof>,
    step_bundle_open: bool,
    focus: usize,
    cursor: [usize;3],
    offset: [usize;3],
}

#[path = "referent_ball.rs"]
mod referent_ball;

include!("flats.rs"); struct App { flats: Flats,
    referent_ball: referent_ball::Ball,
    integrated_runs: bool,
    runs_open: bool,
    runs: Option<chapter8_runs::Runs>,
    runs_error: Option<String>,
    catalog_open: bool,
    catalog_selected: Option<String>,
    catalog_row: usize,
    catalog_scroll: usize,
    catalog_detail: bool,
    catalog_compare_first: Option<String>,
    catalog_compare: Option<(String,String)>,
    catalog_saved: Vec<run_catalog::Row>,
    catalog_refresh: Option<Instant>,
    shelf: Shelf,
    well: Vec<String>,
    filter: String,
    searching: bool,
    file_prompt: Option<(BundleFile, String)>,
    focus: usize,
    cursor: [usize; 3],
    offset: [usize; 3],
    view: Option<View>,
    route: Vec<String>,
    bundles: BTreeMap<String, Bundle>,
    step_pins: BTreeMap<String, BTreeSet<eventuality::StepAttachment>>,
    step_bundle_open: bool,
    bundle_anchor: Option<BundleAnchor>,
    reverse_trace: Option<ReverseTrace>,
    path_clipboard: fn(&str) -> io::Result<()>,
    path_paste: Arc<dyn Fn() -> io::Result<String> + Send + Sync>,
    path_verdict: Option<(io::Result<String>,usize,Option<eventuality::ReversePathComparison>)>,
    prefix_cursor: Option<(usize,usize)>,
    historical_comparison: Option<HistoricalComparison>,
    pinned_receipt: Option<(eventuality::StepAttachment,usize)>,
    marked_pin: Option<eventuality::StepAttachment>,
    pin_comparison: Option<[eventuality::StepAttachment;2]>,
    added_layers: Option<AddedLayers>,
    repo_layers: Option<RepoLayers>,
    walkthrough_report: Option<(String,[String;2])>,
    walkthrough_review: Option<WalkthroughReview>,
    // Do not make the historical report available until the starter passes.
    walkthrough_check: Option<(String,[String;2])>,
    walkthrough_verdict: Option<WalkthroughVerdict>,
    walkthrough_move: Option<String>,
    checked_bundle_inputs: Option<Arc<eventuality::CheckedInputs>>,
    gate_report: Option<export::GateReport>,
    pending: Option<Receiver<Outcome>>,
    cancellation: Option<Arc<AtomicBool>>,
    receipts: Vec<Receipt>,
    last_batch: Option<Batch>,
    orbit: Option<orbit::Orbit>,
    orbit_active: bool,
    preimage: Option<u8>,
    comparison: Option<orbit::Comparison>,
    parked_comparison: Option<orbit::Comparison>,
    show_comparison_proofs: bool,
    eventual_run: Option<eventuality::Run>,
    eventual_pair: Option<Box<eventuality::Comparison>>,
    eventual_side: Option<usize>,
    eventual_step: usize,
    step_proof: Option<StepProof>,
    run_visible: bool,
    run_note: Option<String>,
    witness_receipt: Option<(witness_intake::Receipt, Option<String>)>,
    witness_visible: bool,
    signed_visible: Option<(signed_window::Display,Option<String>)>,
    nested_outer_visible: Option<nested_outer::Observation>,
    nested_inner_attached: Option<nested_outer::Attached>,
    status: String,
    fault: bool,
}
impl App {
    fn new() -> Self {

        Self { flats:Flats::default(), referent_ball: referent_ball::Ball::default(), integrated_runs:false, runs_open:false, runs:None, runs_error:None, catalog_open:false,catalog_selected:None,catalog_row:0,catalog_scroll:0,catalog_detail:false,catalog_compare_first:None,catalog_compare:None,catalog_saved:vec![],catalog_refresh:None, shelf: Shelf::Start, well: vec![], filter: String::new(), searching: false,
            file_prompt: None, focus: 0, cursor: [0; 3], offset: [0; 3], view: None, route: vec![],
            bundles: BTreeMap::new(), step_pins: BTreeMap::new(), step_bundle_open: false, bundle_anchor: None, reverse_trace: None, path_clipboard: write_path_clipboard, path_paste: Arc::new(read_path_clipboard), path_verdict: None, prefix_cursor: None, historical_comparison: None, pinned_receipt: None, marked_pin: None, pin_comparison: None, added_layers: None, repo_layers: None, walkthrough_report: None, walkthrough_review: None, walkthrough_check: None, walkthrough_verdict: None, walkthrough_move: None, checked_bundle_inputs: None, gate_report: None, pending: None, cancellation: None, receipts: vec![], last_batch: None, orbit: None, orbit_active: false, preimage: None, comparison: None, parked_comparison: None, show_comparison_proofs: false, eventual_run: None, eventual_pair: None, eventual_side: None, eventual_step: 0, step_proof: None, run_visible: false, run_note: None, witness_receipt: None, witness_visible: false, signed_visible:None, nested_outer_visible:None, nested_inner_attached:None,
            status: "Select a theorem to pin its result.".into(), fault: false }
    }
    fn begin(&mut self, text: String, f: impl FnOnce() -> Outcome + Send + 'static) {
        let (tx, rx) = mpsc::channel();
        self.note(text, false);
        self.pending = Some(rx);
        thread::spawn(move || { let _ = tx.send(f()); });
    }
    fn note(&mut self, s: impl Into<String>, fault: bool) {
        self.status = s.into();
        self.fault = fault;
        if fault { self.offset[2] = 0; }
    }
    fn pin(&mut self, target: String) {
        self.begin(format!("Reading Lean proof: {target}"), move || {
            load_view(&target).map(|v| Reply::Trace(Box::new(v))).map_err(|e| e.to_string())
        });
    }
    fn set_walkthrough_verdict(&mut self, passed: bool, detail: String) {
        self.walkthrough_verdict = Some(WalkthroughVerdict { passed, detail, offset: 0 });
    }
    fn accept(&mut self, reply: Outcome) {
        let starter = if matches!(&reply, Ok(Reply::Progress(_))) { None }
            else { self.walkthrough_check.take() };
        let mut starter_passed = false;
        match reply {
            Ok(Reply::CheckedBundle(view,bundle,pins,inputs)) => {
                let root = view.root.clone();
                let records = |set: &BTreeSet<eventuality::StepAttachment>| set.iter()
                    .map(|p|p.machine.clone()).collect::<BTreeSet<_>>();
                // A deliberate reopen may change the viewed theorem. Keep
                // the previously viewed bundle, and protect any pins for
                // the incoming result from replacement by different pins.
                if self.bundles.get(&root).is_some_and(|old|old!=&bundle)
                    || self.step_pins.get(&root).is_some_and(|old|records(old)!=records(&pins)) {
                    self.note("GATED: Existing result or session pins differ. Nothing replaced.",true);
                    if starter.is_some() {
                        self.set_walkthrough_verdict(false,self.status.clone());
                    }
                    return;
                }
                let count = pins.len();
                self.route = vec![root.clone()];
                self.bundles.insert(root.clone(),bundle);
                self.step_pins.insert(root,pins);
                self.checked_bundle_inputs = Some(Arc::new(inputs));
                self.run_visible = false;
                self.witness_visible = false;
                self.orbit_active = false;
                self.comparison = None;
                self.parked_comparison = None;
                self.step_bundle_open = false;
                self.bundle_anchor = None;
                self.eventual_pair = None;
                self.eventual_side = None;
                self.step_proof = None;
                self.view = Some(*view);
                self.last_batch = None;
                self.switch(Shelf::Bundle,vec![]);
                if starter.is_some() {
                    if let Some(row) = self.walkthrough_move_row() { self.cursor[0] = row; }
                } else {
                    self.walkthrough_move = None;
                }
                self.note(format!("Loaded checked bundle: exact paths and {count} attached moves rechecked in Lean"),false);
                starter_passed = true;
            }
            Ok(Reply::BundleGate(report)) => {
                self.note(format!("GATED: {}. {} Press h for HTML or Shift+H for plain text.",report.reason,
                    if report.requested_copy.is_some() {"No copy created."} else {"Existing pins unchanged."}),true);
                self.gate_report = Some(report);
            }
            Ok(Reply::CheckedBundleCopy(name,count)) => {
                self.note(format!("Lean rechecked {count} attached moves. Saved {name}; source and session unchanged."),false);
            }
            Ok(Reply::RepositoryHistoryCheck(outcome)) => {
                if let Some(repo) = self.repo_layers.as_mut().filter(|repo|repo.formation_history.is_some()) {
                    let outcome = match repo.gate() {
                        Some(reason) if outcome.is_ok() => Err(reason),
                        _ => outcome,
                    };
                    let passed = outcome.is_ok();
                    repo.formation_history_check = Some(outcome);
                    self.note(if passed {"Fresh Lean verdict matched the historical formation receipt."}
                        else {"Formation receipt recheck gated."},!passed);
                }
            }
            Ok(Reply::RepositoryFormation(formation)) => {
                if let Some(repo) = self.repo_layers.as_mut().filter(|repo|repo.registered_verdict.is_some()) {
                    if let Some(reason) = repo.gate() { self.note(format!("GATED: {reason}"),true); }
                    else {
                        repo.formation = Some(formation);
                        self.note("Lean checked the formation gate for this exact source.",false);
                    }
                }
            }
            Ok(Reply::RegisteredHandoff(verdict)) => {
                if let Some(repo) = self.repo_layers.as_mut().filter(|repo|repo.registered.is_some_and(|h|h.theorem==verdict.handoff.theorem)) {
                    if let Some(reason) = repo.gate() { self.note(format!("GATED: {reason}"),true); }
                    else {
                        repo.has_prior_check = true;
                        repo.reopened = false;
                        repo.registered_verdict = Some(verdict);
                        self.note("Lean accepted the exact registered declaration.",false);
                    }
                }
            }
            Ok(Reply::RepoCertificate(verdict)) => {
                if let Some(repo) = self.repo_layers.as_mut().filter(|repo|repo.tracework_certificate) {
                    repo.certificate_verdict = Some(verdict);
                    self.note("Lean rechecked the exact finite table certificate.",false);
                }
            }
            Ok(Reply::Trace(v)) => {
                self.witness_visible = false;
                self.run_visible = false;
                self.comparison = None;
                self.orbit_active = false;
                if self.last_batch.as_ref().is_some_and(|batch| batch.root != v.root) { self.last_batch = None; }
                self.route = vec![v.root.clone()];
                self.view = Some(*v);
                self.focus = 1;
                self.cursor[1] = 0; self.offset[1] = 0;
                self.note("Result pinned. Follow exact proof references in the middle pane.", false);
            }
            Ok(Reply::Modules(rows)) => self.switch(Shelf::Modules, rows),
            Ok(Reply::Theorems(module, rows)) => self.switch(Shelf::Theorems(module), rows),
            Ok(Reply::Check(receipt)) => {
                let label = format!("{} {} for {} ({:.2}s)", receipt.mode.label(),
                    if receipt.passed { "passed" } else { "failed" }, receipt.module,
                    receipt.elapsed.as_secs_f32());
                self.note(label, !receipt.passed);
                self.last_batch = None;
                self.receipts.push(receipt);
                if self.receipts.len() > 24 { self.receipts.remove(0); }
                self.offset[2] = 0;
                self.focus = 2;
            }
            Ok(Reply::Orbit(receipt)) => {
                self.witness_visible = false;
                self.run_visible = false;
                self.comparison = None;
                self.note(if receipt.admitted { "Orbit met under the lock. Reverse container ready." }
                    else { "Lean excluded this source for the pinned result. Reverse candidates remain distinct." }, false);
                self.orbit = Some(receipt);
                self.preimage = None;
                self.orbit_active = true;
                self.focus = 1;
                self.cursor[1] = 0; self.offset[1] = 0; self.offset[2] = 0;
            }
            Ok(Reply::OpenedOrbit(receipt,focus)) => {
                self.accept(Ok(Reply::Orbit(receipt)));
                if let Some(candidate) = focus {
                    self.switch(Shelf::Preimages, vec![]);
                    self.preimage = Some(candidate);
                    self.cursor[0] = self.orbit.as_ref().and_then(|o| o.candidates.iter().position(|n|*n==candidate)).unwrap_or(0);
                    self.focus = 2;
                } else {
                    self.switch(Shelf::Orbits, vec![]);
                    self.focus = 1;
                }
                self.note("Reopened orbit: fresh Lean check matches the held result, witness and compatible sources.", false);
            }
            Ok(Reply::Compared(pair)) => {
                self.witness_visible = false;
                self.run_visible = false;
                self.parked_comparison = None;
                self.show_comparison_proofs = false;
                self.note(if !pair.both_met() {
                    "Both files rechecked under one B; at least one witness is excluded."
                } else if pair.same_witness() {
                    "Both files rechecked under one B; the retained witness is the same."
                } else {
                    "Both orbits met under one B; their retained witnesses are distinct."
                }, false);
                self.comparison = Some(pair);
                self.focus = 2;
                self.offset = [0;3];
                self.cursor = [0;3];
            }
            Ok(Reply::ComparedRuns(pair)) => {
                self.note("Both saved routes independently rechecked in Lean.",false);
                self.eventual_side = None;
                self.step_proof = None;
                self.eventual_pair = Some(pair);
            }
            Ok(Reply::BundleMove(pair,side,proof)) => {
                self.bundle_anchor = Some(BundleAnchor { pair:self.eventual_pair.take(),side:self.eventual_side,
                    step:self.eventual_step,proof:self.step_proof.take(),step_bundle_open:self.step_bundle_open,
                    focus:self.focus,cursor:self.cursor,offset:self.offset });
                self.step_bundle_open = false;
                self.eventual_side = Some(side);
                self.eventual_step = proof.step;
                self.eventual_pair = Some(pair);
                self.step_proof = Some(proof);
                self.cursor = [0;3];
                self.offset = [0;3];
                self.focus = 2;
                self.note("Opened this exact move; the other witness stays in the comparison. b returns to the bundle.",false);
            }
            Ok(Reply::ReverseMove(run,at_pin)) => {
                if let eventuality::Outcome::Reached(steps) = &run.outcome {
                    let position = at_pin.unwrap_or(steps.len());
                    if (1..=steps.len()).contains(&position) {
                        self.reverse_trace = Some(ReverseTrace {position,run,declaration:None});
                        self.note("Tracing only the selected checked route. The bundle stays unchanged.",false);
                        return;
                    }
                }
                self.note("GATED: A complete checked route to B is required for reverse tracing.",true);
            }
            Ok(Reply::HistoricalExcerptPaste(paste)) => {
                if let Some(history) = &mut self.historical_comparison {
                    let result = paste.map_err(|err|err.to_string())
                        .and_then(|text|history.match_excerpt(&text).map_err(str::to_owned));
                    match result {
                        Ok((side,edge)) => {
                            history.source = Some((side,edge,SourcePosition::Match));
                            self.note("Excerpt matched a checked edge in this report.",false);
                        }
                        Err(err) => self.note(format!("Excerpt lookup gated: {err}"),true),
                    }
                }
            }
            Ok(Reply::HistoricalReceiptVerdict(side,verdict)) => {
                if let Some(history) = &mut self.historical_comparison {
                    let fault = verdict.is_err();
                    history.checks[side] = Some(verdict.map(|(message,declarations)| {
                        history.declarations[side] = declarations;
                        message
                    }));
                    history.offset = 0;
                    self.note("Historical receipt recheck finished.",fault);
                }
            }
            Ok(Reply::ReverseReceiptVerdict(verdict,comparison)) => {
                self.path_verdict = Some((verdict,0,comparison));
                self.prefix_cursor = None;
                self.note("Read-only receipt check finished.",false);
            }
            Ok(Reply::ReverseWithheld(receipt,index,prefix)) => {
                let same = self.reverse_trace.as_ref().is_some_and(|t|
                    t.run.receipt==receipt && t.back_step().map(|(i,_)|i)==Some(index));
                if same {
                    self.note(format!("GATED at move {} (withheld). Checked prefix: {prefix}.",index+1),true);
                } else {
                    self.note("GATED: Held move changed during prefix recheck.",true);
                }
            }
            Ok(Reply::ReverseNested(receipt,index,candidate,closed)) => {
                let pair = self.reverse_trace.as_ref().and_then(|t| {
                    if t.run.receipt != receipt || t.back_step().map(|(i,_)|i)!=Some(index) { return None; }
                    t.steps().get(index.checked_sub(1)?..=index)
                });
                if let Some(pair) = pair {
                    if closed {
                        self.note(format!("PROVED: Nested finite flat {} -> {} -> {}.",pair[0].from,pair[0].to,pair[1].to),false);
                    } else if let Some(candidate) = candidate {
                        self.note(format!("GATED: {candidate} cannot replace retained {}. No nested flat formed.",pair[0].to),true);
                    } else {
                        self.note(format!("GATED: {} -> {} lacks the inner witness. No flat formed.",pair[0].to,pair[1].to),true);
                    }
                } else {
                    self.note("GATED: Reverse pair changed while Lean was running.",true);
                }
            }
            Ok(Reply::ReverseCandidate(receipt,index,candidate,verdict)) => {
                let step = self.reverse_trace.as_ref().and_then(|t| {
                    if t.run.receipt != receipt { return None; }
                    t.back_step().filter(|(i,_)|*i==index).map(|(_,step)|step)
                });
                if let Some(step) = step {
                    use eventuality::CandidateVerdict::*;
                    let (line,gated) = match verdict {
                        Formed => (format!("PROVED: Retained {candidate} -> {} forms this finite flat.",step.to),false),
                        NotRetained => (format!("GATED: {candidate} is not the retained source {}. No flat formed.",step.from),true),
                        WrongParent => (format!("GATED: {candidate} does not project to {}. No flat formed.",step.to),true),
                    };
                    self.note(line,gated);
                } else {
                    self.note("GATED: Reverse step changed while Lean was running.",true);
                }
            }
            Ok(Reply::ReverseDeclaration(index,view)) => {
                if let Some(trace) = &mut self.reverse_trace {
                    if trace.back_step().map(|(i,_)|i) == Some(index)
                        && view.done && view.root == eventuality::STEP && view.nodes.contains_key(&view.root) {
                        trace.declaration = Some(ReverseDeclaration::new(view));
                        self.note("Read the Lean declaration for this forward step.",false);
                        return;
                    }
                }
                self.note("GATED: The checked declaration did not match the current reverse step.",true);
            }
            Ok(Reply::ReopenedStep(pair,side,proof)) => {
                self.eventual_side = Some(side);
                self.eventual_step = proof.step;
                self.eventual_pair = Some(pair);
                self.step_proof = Some(proof);
                self.cursor = [0;3];
                self.offset = [0;3];
                self.note("Fresh Lean recheck matched the portable move and reference path.",false);
            }
            Ok(Reply::StepProof(step,view)) => {
                let path = vec![view.root.clone()];
                self.step_proof = Some(StepProof {step,view,path,selected:0});
                self.note("Step pinned. Follow exact Lean references; z returns to this route.",false);
            }
            Ok(Reply::Ran(run,note)) => {
                self.witness_visible = false;
                let fresh = if run.reopened { "Fresh recheck: " } else { "" };
                match &run.outcome {
                    eventuality::Outcome::Reached(steps) => self.note(format!("{fresh}PROVED: reached held eventuality B={} in {} checked step(s).",run.input.pin,steps.len()),false),
                    eventuality::Outcome::Gated { projected } => self.note(format!("{fresh}GATED: B={} stays fixed; this witness projects to {projected}. No steps taken.",run.input.pin),true),
                }
                self.eventual_run = Some(run);
                self.run_note = note;
                self.run_visible = true;
                self.focus = 2;
                self.offset = [0;3];
                self.cursor = [0;3];
            }
            Ok(Reply::ReopenedNestedOuter(pair)) => {
                self.nested_outer_visible=Some(pair);
                self.nested_inner_attached=None;
                self.note("Rechecked in Lean. No original source was supplied.",true);
            }
            Ok(Reply::ReopenedNestedJoin(pair,attached)) => {
                self.nested_outer_visible=Some(pair);
                self.nested_inner_attached=Some(attached);
                self.note("Saved join rechecked against both exact receipt addresses.",false);
            }
            Ok(Reply::AttachedNestedInner(pair,attached)) => {
                if self.nested_outer_visible.as_ref()==Some(&pair) {
                    self.note("Lean checked the nested pair with its separate inner receipt.",false);
                    self.nested_inner_attached=Some(attached);
                } else {
                    self.note("GATED: Held outer receipt changed during attachment.",true);
                }
            }
            Ok(Reply::ReopenedSignedParent(receipt,note)) => {
                self.signed_visible=Some((signed_window::Display::ParentOnly(receipt),note));
                self.note("Reopened and rechecked in Lean: no witness. Saved file unchanged.",false);
            }
            Ok(Reply::SignedIntake(receipt,note)) => {
                self.signed_visible=Some((receipt,note));
                self.note("Signed window checked in Lean.",false);
            }
            Ok(Reply::WitnessIntake(receipt,note)) => {
                let status = match receipt.matches.as_slice() {
                    [] => "NO MATCH: there is no source in the selected carrier.",
                    [_] => "ONE MATCH: recovered the unique source in the selected carrier.",
                    _ => "MULTIPLE MATCHES: original source remains gated.",
                };
                self.note(status,false);
                self.witness_receipt = Some((receipt,note));
                self.witness_visible = true;
            }
            Ok(Reply::ReopenedIntake(receipt,note)) => {
                let verdict = receipt.label();
                self.accept(Ok(Reply::WitnessIntake(receipt,note)));
                self.note(format!("Rechecked in Lean: {verdict}. Saved inputs and result match."),false);
            }
            Ok(Reply::Progress(text)) => self.note(text, false),
            Ok(Reply::Batch(batch)) => {
                let failed = batch.passed() != batch.pins.len();
                self.note(format!("Bundle check{}: {}/{} pins covered by passing module replay; {} module result(s).",
                    if batch.cancelled { " cancelled" } else { "" }, batch.passed(), batch.pins.len(), batch.modules.len()), failed);
                self.last_batch = Some(*batch);
                self.offset[2] = 0;
                self.focus = 2;
            }
            Err(s) if s.starts_with("check cancelled") => self.note(s, false),
            Err(s) => {
                let main = s.lines().find(|l| !l.trim().is_empty()).unwrap_or("No checker output");
                self.note(format!("GATED: {main}"), true);
            }
        }
        if let Some(report) = starter {
            let detail = self.gate_report.as_ref().filter(|_|!starter_passed)
                .map(|gate|format!("{}\nNo starter pins loaded.",gate.reason))
                .unwrap_or_else(||self.status.clone());
            if starter_passed { self.walkthrough_report = Some(report); }
            self.set_walkthrough_verdict(starter_passed,detail);
        }
    }
    fn switch(&mut self, shelf: Shelf, rows: Vec<String>) {
        self.marked_pin = None;
        self.shelf = shelf;
        self.well = rows;
        self.filter.clear();
        self.cursor[0] = 0; self.offset[0] = 0;
        self.focus = 0;
        self.note("Choose a row with Enter. Use / to filter this list.", false);
    }
    fn node(&self) -> Option<&Node> { self.view.as_ref()?.nodes.get(self.route.last()?) }
    fn bundle_rows(&self) -> Vec<BundleRow> {
        let Some(view) = &self.view else { return vec![]; };
        let Some(bundle) = self.bundles.get(&view.root) else { return vec![]; };
        let mut rows = Vec::new();
        let moves = self.step_pins.get(&view.root);
        for (name,routes) in bundle {
            for route in routes {
                rows.push(BundleRow::Proof(name.clone(),route.clone()));
                for pin in moves.into_iter().flatten().filter(|p|p.referent==*name && p.route==*route) {
                    rows.push(BundleRow::Move(pin.clone()));
                }
            }
        }
        rows
    }

    fn selected_move_pin(&self) -> Option<eventuality::StepAttachment> {
        if self.focus != 0 || !matches!(self.shelf,Shelf::Bundle) { return None; }
        let index = self.rows().get(self.cursor[0])?.0;
        match self.bundle_rows().into_iter().nth(index)? {
            BundleRow::Move(pin) => Some(pin),
            BundleRow::Proof(..) => None,
        }
    }

    fn enter_bundle_move(&mut self, pin: eventuality::StepAttachment, entry: MoveEntry) {
        let Some(view) = self.view.clone() else { return; };
        let cached = self.checked_bundle_inputs.clone();
        let cancel = Arc::new(AtomicBool::new(false));
        self.cancellation = Some(cancel.clone());
        self.begin(format!("Matching saved move for B={}, A={} to the checked build | Esc cancels",pin.held,pin.witness), move || {
            eventuality::enter_bundle_move(pin,view,cached.as_deref(),&cancel)
                .map(|(pair,side,proof)| {
                    match entry {
                        MoveEntry::Detail => Reply::BundleMove(Box::new(pair),side,proof),
                        MoveEntry::FromResult => Reply::ReverseMove(pair.runs[side].clone(),None),
                        MoveEntry::AtPin => Reply::ReverseMove(pair.runs[side].clone(),Some(proof.step+1)),
                    }
                })
                .map_err(|e|format!("{e}. Bundle unchanged."))
        });
    }

    fn return_to_bundle_move(&mut self) {
        let Some(anchor) = self.bundle_anchor.take() else { return; };
        self.eventual_pair = anchor.pair;
        self.eventual_side = anchor.side;
        self.eventual_step = anchor.step;
        self.step_proof = anchor.proof;
        self.step_bundle_open = anchor.step_bundle_open;
        self.focus = anchor.focus;
        self.cursor = anchor.cursor;
        self.offset = anchor.offset;
        self.note("Returned to the same bundle row. Both witness records are unchanged.",false);
    }

    // Find the exact paired move among the checked, visible rows. Labels
    // alone cannot distinguish routes with the same B and A.
    fn walkthrough_move_row(&self) -> Option<usize> {
        if !matches!(self.shelf,Shelf::Bundle) { return None; }
        let matched = self.walkthrough_move.as_deref()?;
        let rows = self.bundle_rows();
        self.rows().iter().position(|(index,_)|matches!(rows.get(*index),
            Some(BundleRow::Move(pin)) if pin.machine.lines().eq(matched.lines())))
    }
    fn walkthrough_bundle_hint(&self) -> Option<&'static str> {
        self.walkthrough_report.as_ref()?;
        let Some(row) = self.walkthrough_move_row() else {
            return (self.walkthrough_move.is_some() && !self.filter.is_empty())
                .then_some("  NEXT: / to clear the filter, then Enter");
        };
        if self.focus != 0 {
            Some("  NEXT: Tab to the bundle pins")
        } else if self.cursor[0] < row {
            Some("  NEXT: Down to the paired MOVE")
        } else if self.cursor[0] > row {
            Some("  NEXT: Up to the paired MOVE")
        } else {
            Some("  NEXT: Shift+R to trace the paired MOVE backward from B")
        }
    }
    fn rows(&self) -> Vec<(usize, String)> {
        let list: Vec<_> = match &self.shelf {
            Shelf::Start => CATALOG.iter().map(|p| format!("{}  /  {}", p.key, p.label)).collect(),
            Shelf::Modules | Shelf::Theorems(_) => self.well.clone(),
            Shelf::Preimages => self.orbit.as_ref().map(|o| o.candidates.iter().map(|n|
                format!("A={n}  |  {}", if *n == o.source { "retained witness" } else { "compatible only" })).collect()).unwrap_or_default(),
            Shelf::Orbits => orbit::cases().iter().map(|(source,pin)| format!("B={pin}  |  witness A={source}")).collect(),
            Shelf::Bundle => {
                let mut previous = String::new();
                let mut number = 0;
                self.bundle_rows().into_iter().map(|row| match row {
                    BundleRow::Move(pin) => format!("MOVE {}",pin.label()),
                    BundleRow::Proof(n,_) if n != previous => { number=1; previous=n.clone(); format!("PIN  {}",short(&n)) }
                    BundleRow::Proof(_,r) => { number+=1; format!("     route {number} via {}",r.first().map(|(_,name)|short(name)).unwrap_or("result")) }
                }).collect()
            }
        };
        let needle = self.filter.to_lowercase();
        list.into_iter().enumerate().filter(|(_, n)| n.to_lowercase().contains(&needle)).collect()
    }
    fn enter(&mut self) {
        if self.run_visible {
            self.note("The run is stopped. Use u to pin another eventuality.",false);
            return;
        }
        if self.comparison.is_some() {
            if self.focus == 0 { self.enter_compared_side(self.cursor[0]); }
            else { self.note("Press 1 or 2 to enter the checked left or right orbit.", false); }
            return;
        }
        if self.focus == 1 {
            if self.orbit_active {
                if let Some((_, theorem)) = orbit::PROOFS.get(self.cursor[1]) { self.pin((*theorem).into()); }
                return;
            }
            let Some((kind, to)) = self.node().and_then(|n| n.refs.get(self.cursor[1])).cloned() else { return; };
            if self.view.as_ref().is_none_or(|v| !v.nodes.contains_key(&to)) {
                self.note("GATED: Lean saw this reference, but it was not expanded in this trace.", true);
            } else if self.route.contains(&to) {
                self.note("Already on this route.", false);
            } else {
                self.route.push(to);
                self.cursor[1] = 0; self.offset[1] = 0;
                self.note(format!("Followed a {kind} reference. Backspace returns to the preceding pin."), false);
            }
            return;
        }
        if self.focus != 0 { return; }
        let Some((index,_)) = self.rows().get(self.cursor[0]).cloned() else { return; };
        match &self.shelf {
            Shelf::Start => self.pin(CATALOG[index].theorem.into()),
            Shelf::Modules => {
                let module = self.well[index].clone();
                self.begin(format!("Reading theorems in {module}"), move || {
                    module_theorems(&module).map(|rows| Reply::Theorems(module, rows)).map_err(|e| e.to_string())
                });
            }
            Shelf::Theorems(m) => self.pin(format!("{m}:{}", self.well[index])),
            Shelf::Preimages => {
                if let Some(c) = self.orbit.as_ref().and_then(|o| o.candidates.get(index)).copied() {
                    self.preimage = Some(c);
                    self.orbit_active = true;
                    self.focus = 2;
                    self.offset[2] = 0;
                    self.note(format!("Entered compatible source A={c} without changing the held result or witness."), false);
                }
            }
            Shelf::Orbits => {
                if let Some((source,pin)) = orbit::cases().get(index).copied() {
                    let cancel = Arc::new(AtomicBool::new(false));
                    self.cancellation = Some(cancel.clone());
                    self.begin(format!("Running Lean orbit: B={pin}, witness A={source} | Esc cancels"), move || {
                        orbit::run(source,pin,&cancel).map(Reply::Orbit).map_err(|e| e.to_string())
                    });
                }
            }
            Shelf::Bundle => {
                let Some(v) = &self.view else { return; };
                let Some(row) = self.bundle_rows().into_iter().nth(index) else { return; };
                let (name,route) = match row {
                    BundleRow::Proof(name,route) => (name,route),
                    BundleRow::Move(pin) => { self.enter_bundle_move(pin,MoveEntry::Detail); return; }
                };
                let saved = route_text(&v.root, &route);
                let mut trail = vec![v.root.clone()];
                trail.extend(route.into_iter().map(|(_, n)| n));
                if let Err(e) = v.check_saved_route(&name, &saved) {
                    self.note(format!("GATED: {e}"), true);
                    return;
                }
                self.route = trail; self.focus = 1; self.cursor[1] = 0; self.offset[1] = 0;
                self.note("Reopened the exact route in the current trace.", false);
            }
        }
    }
    fn record(&mut self) {
        let Some(v) = &self.view else { return; };
        let n = self.route.last().unwrap().clone();
        let route = v.route(&self.route);
        let pins = self.bundles.entry(v.root.clone()).or_default().entry(n.clone()).or_default();
        let fresh = pins.insert(route);
        let count = pins.len();
        self.note(format!("{} {} | {count} route(s)", if fresh { "Bundle pin:" } else { "Already in bundle:" }, short(&n)), false);
    }
    fn verify(&mut self, mode: Mode) {
        let Some(node) = self.node() else { self.note("Choose a pin before checking.", true); return; };
        let module = node.module.clone();
        let n = self.route.last().unwrap().clone();
        if module.is_empty() { self.note("GATED: Lean did not report a source module for this referent.", true); return; }
        self.focus = 2;
        let cancel = Arc::new(AtomicBool::new(false));
        self.cancellation = Some(cancel.clone());
        self.begin(format!("{} running on {module} | Esc cancels", mode.label()), move || {
            check_module(mode, &module, &n, &cancel).map(Reply::Check).map_err(|e| e.to_string())
        });
    }
    fn verify_bundle(&mut self) {
        let Some(v) = &self.view else { self.note("Pin a result before checking a bundle.", true); return; };
        let Some(bundle) = self.bundles.get(&v.root).filter(|b| !b.is_empty()) else {
            self.note("No bundle pins for this result. Press p on a referent first.", true);
            return;
        };
        let mut batch = Batch::plan(v, bundle);
        batch.steps = self.step_pins.get(&v.root).cloned().unwrap_or_default();
        let cancel = Arc::new(AtomicBool::new(false));
        let (tx, rx) = mpsc::channel();
        self.pending = Some(rx);
        self.cancellation = Some(cancel.clone());
        self.focus = 2;
        self.note("Checking exact routes and grouping modules | Esc cancels", false);
        thread::spawn(move || {
            let result = batch.stamp().run(&cancel, |s| { let _ = tx.send(Ok(Reply::Progress(s))); },
                |module| check_module(Mode::ExactReplay, module, "", &cancel));
            let _ = tx.send(Ok(Reply::Batch(Box::new(result))));
        });
    }
    fn open_orbit_archive(&mut self, name: &str) -> Result<(), String> {
        if !good_bundle_name(name) { return Err("Orbit name: 1-48 letters, digits, dashes or underscores.".into()); }
        let file = name.to_owned();
        let cancel = Arc::new(AtomicBool::new(false));
        self.cancellation = Some(cancel.clone());
        self.begin(format!("Rechecking saved orbit {name} in Lean | Esc cancels"), move || {
            orbit::reopen(&file, &cancel).map(|(live,focus)|Reply::OpenedOrbit(live,focus))
                .map_err(|e| if e.kind() == io::ErrorKind::Interrupted { e.to_string() }
                    else { format!("{}. Current container unchanged.",e) })
        });
        Ok(())
    }
    fn compare_archives(&mut self, text: &str) -> Result<(), String> {
        let names: Vec<_> = text.split_whitespace().collect();
        if names.len() != 2 || names.iter().any(|n| !good_bundle_name(n)) {
            return Err("Enter two saved orbit names separated by a space.".into());
        }
        let pair = [names[0].to_owned(), names[1].to_owned()];
        let cancel = Arc::new(AtomicBool::new(false));
        self.cancellation = Some(cancel.clone());
        self.begin(format!("Comparing {} with {} | Esc cancels", pair[0],pair[1]),move || {
            orbit::compare(pair,&cancel).map(Reply::Compared).map_err(|e|e.to_string())
        });
        Ok(())
    }
    fn enter_compared_side(&mut self, side: usize) {
        let Some(pair) = self.comparison.take() else { return; };
        let Some((orbit, preimage)) = pair.runs.get(side).cloned() else {
            self.comparison = Some(pair);
            return;
        };
        let name = pair.names[side].clone();
        self.accept(Ok(Reply::OpenedOrbit(orbit, preimage)));
        self.parked_comparison = Some(pair);
        self.note(format!("Entered {} orbit {name} using its checked receipt. z returns to both.", if side==0 {"left"} else {"right"}), false);
    }

    fn return_to_comparison(&mut self) {
        let Some(pair) = self.parked_comparison.take() else {
            self.note("No parked comparison. Press x to compare two saved orbits.", false);
            return;
        };
        self.comparison = Some(pair);
        self.focus = 0;
        self.cursor = [0;3];
        self.offset = [0;3];
        self.note("Returned to both checked orbits. 1 opens left; 2 opens right.", false);
    }

    fn run_to_eventuality(&mut self, text: &str) -> Result<(), String> {
        let (numeric,note) = text.split_once('|').map_or((text,None), |(left,right)| {
            (left, (!right.trim().is_empty()).then(||right.to_owned()))
        });
        let input = eventuality::inputs(numeric)?;
        self.run_visible = false;
        self.step_bundle_open = false;
        self.eventual_run = None;
        self.eventual_pair = None;
        self.eventual_side = None;
        self.step_proof = None;
        self.run_note = None;
        let cancel = Arc::new(AtomicBool::new(false));
        self.cancellation = Some(cancel.clone());
        self.begin(format!("Holding eventuality B={}; advancing from A={} in Lean | Esc cancels",input.pin,input.source),move || {
            eventuality::run(input,&cancel).map(|run|Reply::Ran(run,note)).map_err(|e| e.to_string())
        });
        Ok(())
    }
    fn reopen_eventuality(&mut self, text: &str) -> Result<(),String> {
        let path = text.trim().trim_matches('"').to_owned();
        if path.is_empty() { return Err("Enter a saved eventuality receipt filename or path.".into()); }
        self.run_visible = false;
        self.step_bundle_open = false;
        self.eventual_run = None;
        self.eventual_pair = None;
        self.eventual_side = None;
        self.step_proof = None;
        self.run_note = None;
        self.witness_visible = false;
        let cancel = Arc::new(AtomicBool::new(false));
        self.cancellation = Some(cancel.clone());
        self.begin("Matching the saved build, then rerunning Lean | Esc cancels".into(),move || {
            eventuality::reopen(Path::new(&path),&cancel).map(|run|Reply::Ran(run,None)).map_err(|e|e.to_string())
        });
        Ok(())
    }
    fn compare_eventualities(&mut self, text: &str) -> Result<(),String> {
        let (left,right) = text.split_once('|').ok_or("Enter left.txt | right.txt")?;
        let pair = [left,right].map(|p|p.trim().trim_matches('"').to_owned());
        if pair.iter().any(|p|p.is_empty() || p.contains('|')) {
            return Err("Enter exactly two local eventuality receipt paths separated by |".into());
        }
        self.run_visible = false;
        self.step_bundle_open = false;
        self.eventual_run = None;
        self.eventual_pair = None;
        self.eventual_side = None;
        self.step_proof = None;
        self.run_note = None;
        self.witness_visible = false;
        self.comparison = None;
        self.orbit_active = false;
        let cancel = Arc::new(AtomicBool::new(false));
        self.cancellation = Some(cancel.clone());
        self.begin("Holding one B and build; rechecking both routes in Lean | Esc cancels".into(),move|| {
            eventuality::compare(Path::new(&pair[0]),Path::new(&pair[1]),&cancel)
                .map(|c|Reply::ComparedRuns(Box::new(c))).map_err(|e|e.to_string())
        });
        Ok(())
    }
    fn reopen_step_receipt(&mut self, text: &str) -> Result<(),String> {
        let path = text.trim().trim_matches('"').to_owned();
        if path.is_empty() {return Err("Enter a portable step receipt name or local HTML path.".into());}
        self.step_proof = None;
        self.eventual_side = None;
        self.eventual_pair = None;
        self.step_bundle_open = false;
        self.eventual_run = None;
        self.run_visible = false;
        self.run_note = None;
        self.witness_visible = false;
        self.comparison = None;
        self.orbit_active = false;
        let cancel = Arc::new(AtomicBool::new(false));
        self.cancellation = Some(cancel.clone());
        self.begin("Checking the saved build, move and exact Lean references | Esc cancels".into(),move|| {
            eventuality::reopen_step(&path,&cancel).map(|(pair,side,proof)|Reply::ReopenedStep(Box::new(pair),side,proof)).map_err(|e|e.to_string())
        });
        Ok(())
    }
    fn check_withheld(&mut self) -> Result<(),String> {
        let trace = self.reverse_trace.as_ref().ok_or("No current reverse trace.")?;
        let (index,_) = trace.back_step().ok_or("No earlier move to withhold.")?;
        let run = trace.run.clone();
        let receipt = run.receipt.clone();
        let cancel = Arc::new(AtomicBool::new(false));
        self.cancellation = Some(cancel.clone());
        self.begin("Withholding the selected witness and replaying the prefix | Esc cancels".into(),move|| {
            eventuality::recheck_withheld(&run,index,&cancel)
                .map(|prefix|Reply::ReverseWithheld(receipt,index,prefix))
                .map_err(|err|err.to_string())
        });
        Ok(())
    }
    fn check_nested(&mut self, text: &str) -> Result<(),String> {
        let candidate = if text.eq_ignore_ascii_case("missing") { None } else {
            Some(text.parse::<u16>().map_err(|_|"Enter an intermediate word or type missing.".to_owned())?)
        };
        let trace = self.reverse_trace.as_ref().ok_or("No current reverse trace.")?;
        let (index,_) = trace.back_step().filter(|(i,_)|*i>0).ok_or("Hold the second of two moves.")?;
        let run = trace.run.clone();
        let receipt = run.receipt.clone();
        let cancel = Arc::new(AtomicBool::new(false));
        self.cancellation = Some(cancel.clone());
        self.begin("Checking the joint flat in Lean | Esc cancels".into(),move|| {
            eventuality::recheck_nested(&run,index,candidate,&cancel)
                .map(|closed|Reply::ReverseNested(receipt,index,candidate,closed))
                .map_err(|err|err.to_string())
        });
        Ok(())
    }
    fn check_reverse_candidate(&mut self, text: &str) -> Result<(),String> {
        let candidate: u16 = text.parse().map_err(|_|"Enter a nonnegative candidate word.".to_owned())?;
        let trace = self.reverse_trace.as_ref().ok_or("No current reverse trace.")?;
        let (index,_) = trace.back_step().ok_or("No earlier step to recheck.")?;
        let run = trace.run.clone();
        let receipt = run.receipt.clone();
        let cancel = Arc::new(AtomicBool::new(false));
        self.cancellation = Some(cancel.clone());
        self.begin("Checking candidate against the held move in Lean | Esc cancels".into(),move|| {
            eventuality::recheck_candidate(&run,index,candidate,&cancel)
                .map(|verdict|Reply::ReverseCandidate(receipt,index,candidate,verdict))
                .map_err(|err|err.to_string())
        });
        Ok(())
    }
    fn check_witness(&mut self, text: &str) -> Result<(),String> {
        let (query,note) = text.split_once('|').map_or((text,None), |(left,right)| {
            (left,(!right.trim().is_empty()).then(||right.to_owned()))
        });
        if query.split_whitespace().next()==Some("signed-parent") {
            let parent=signed_window::parent_input(query)?;
            let cancel=Arc::new(AtomicBool::new(false));
            self.cancellation=Some(cancel.clone());
            self.begin("Checking compatible signed sources without a witness | Esc cancels".into(),move || {
                signed_window::run_parent(parent,&cancel)
                    .map(|r|Reply::SignedIntake(signed_window::Display::ParentOnly(r),note))
                    .map_err(|e|e.to_string())
            });
            return Ok(());
        }
        if query.split_whitespace().next()==Some("signed") {
            let input=signed_window::inputs(query)?;
            let cancel=Arc::new(AtomicBool::new(false));
            self.cancellation=Some(cancel.clone());
            self.begin("Checking the signed source and held parent in Lean | Esc cancels".into(), move || {
                signed_window::run(input,&cancel).map(|r|Reply::SignedIntake(signed_window::Display::Witness(r),note)).map_err(|e|e.to_string())
            });
            return Ok(());
        }
        self.signed_visible=None;
        let input = witness_intake::inputs(query)?;
        let cancel = Arc::new(AtomicBool::new(false));
        self.cancellation = Some(cancel.clone());
        self.begin(format!("Checking all finite matches under B={} in Lean | Esc cancels",input.b),move || {
            witness_intake::run(input,&cancel).map(|receipt|Reply::WitnessIntake(receipt,note)).map_err(|e|e.to_string())
        });
        Ok(())
    }
    fn attach_nested_inner(&mut self, path: &str) -> Result<(),String> {
        let pair=self.nested_outer_visible.clone().ok_or("Open the outer receipt first.")?;
        self.nested_inner_attached=None;
        if path.trim().is_empty() { return Err("Enter a separate inner receipt .txt path.".into()); }
        let path=path.to_owned();
        let cancel=Arc::new(AtomicBool::new(false));
        self.cancellation=Some(cancel.clone());
        self.begin("Rechecking the separate inner receipt and nested pair | Esc cancels".into(),move || {
            nested_outer::attach(&pair,&path,&cancel)
                .map(|attached|Reply::AttachedNestedInner(pair,attached))
                .map_err(|e|e.to_string())
        });
        Ok(())
    }
    fn reopen_witness(&mut self, path: &str) -> Result<(),String> {
        if path.trim().is_empty() { return Err("Enter a local HTML receipt path or saved receipt name.".into()); }
        let path = path.trim().to_owned();
        let cancel = Arc::new(AtomicBool::new(false));
        self.cancellation = Some(cancel.clone());
        if nested_outer::is_join(&path) {
            self.begin("Recovering both saved addresses and rechecking the join | Esc cancels".into(),move || {
                nested_outer::reopen_join(&path,&cancel)
                    .map(|(o,i)|Reply::ReopenedNestedJoin(o,i))
                    .map_err(|e|e.to_string())
            });
            return Ok(());
        }
        if nested_outer::is_file(&path) {
            self.begin("Rechecking the outer pair without an inner witness | Esc cancels".into(),move || {
                nested_outer::reopen(&path,&cancel).map(Reply::ReopenedNestedOuter).map_err(|e|e.to_string())
            });
            return Ok(());
        }
        if signed_window::is_parent_file(&path) {
            self.begin("Rechecking saved signed parent without a witness | Esc cancels".into(),move || {
                signed_window::reopen_parent(&path,&cancel)
                    .map(|(r,n)|Reply::ReopenedSignedParent(r,n))
                    .map_err(|e|e.to_string())
            });
            return Ok(());
        }
        self.begin("Rechecking saved finite intake in Lean | Esc cancels".into(),move || {
            witness_intake::reopen(&path,&cancel)
                .map(|(r,n)|Reply::ReopenedIntake(r,n))
                .map_err(|e|if e.kind()==io::ErrorKind::Interrupted {e.to_string()}
                    else {format!("{e}. Current result unchanged.")})
        });
        Ok(())
    }
    fn checked_bundle_text(file: std::fs::File) -> Result<String,String> {
        if !file.metadata().map_err(|e|e.to_string())?.is_file() { return Err("Expected a regular checked bundle file.".into()); }
        let mut data = String::new();
        file.take(MAX_BUNDLE_BYTES + 1).read_to_string(&mut data).map_err(|e|e.to_string())?;
        if data.len() as u64 > MAX_BUNDLE_BYTES { return Err("Bundle exceeds the size limit.".into()); }
        Ok(data)
    }

    fn start_repo_container(&mut self,manifest: &str) -> Result<(),String> {
        self.repo_layers = Some(RepoLayers::from_manifest(manifest,None)?);
        self.note("Opened repository container directly, with no move pins loaded.",false);
        Ok(())
    }

    #[cfg(test)]
    fn start_walkthrough(&mut self,folder: &Path) -> Result<(),String> {
        let bundle = folder.join(WALKTHROUGH_BUNDLE);
        let bundle_path = Self::local_checked_bundle_path(bundle.to_str().ok_or("Expected a UTF-8 starter bundle path.")?)
            .map_err(|err|format!("Sample folder needs {WALKTHROUGH_BUNDLE}: {err}"))?;
        let report = bundle_path.with_file_name(WALKTHROUGH_REPORT);
        if !std::fs::symlink_metadata(&report).is_ok_and(|info|info.is_file()) {
            return Err(format!("Sample folder needs a regular {WALKTHROUGH_REPORT} beside the starter bundle."));
        }
        let report = report.to_str().ok_or("Expected a UTF-8 comparison report path.")?.to_owned();
        let file = std::fs::File::open(&bundle_path).map_err(|err|format!("Could not read starter bundle: {err}"))?;
        let data = Self::checked_bundle_text(file)?;
        let name = Self::embedded_checked_bundle_name(&data).ok_or("Invalid checked starter bundle name or header.")?.to_owned();
        let read = export::open_reverse_comparison(&report).map_err(|err|format!("Invalid walkthrough report: {err}"))?;
        let inputs = read.inputs.ok_or("Walkthrough report has no archived receipts. Regenerate the sample.")?;
        let (details,matched_move) = eventuality::match_walkthrough_pair(&data,&inputs)?;
        // Opening this screen does not start Lean or install any pins.
        self.walkthrough_review = Some(WalkthroughReview {
            name,bundle:bundle_path,data,report,inputs,details,matched_move,offset:0,
        });
        Ok(())
    }

    fn open_comparison_prompt(&mut self) {
        let path = self.walkthrough_report.as_ref().map(|(path,_)|path.clone()).unwrap_or_default();
        self.file_prompt = Some((BundleFile::OpenReverseComparison,path));
    }

    fn read_comparison_report(&self,path: &str) -> Result<export::SavedReverseComparison,String> {
        let report = export::open_reverse_comparison(path)?;
        if let Some((paired,inputs)) = &self.walkthrough_report {
            let candidate = path.strip_prefix('"').and_then(|s|s.strip_suffix('"')).unwrap_or(path);
            if (candidate==paired || Path::new(candidate).canonicalize().ok().as_deref()==Some(Path::new(paired)))
                && report.inputs.as_ref()!=Some(inputs)
            {
                return Err("Walkthrough report receipts changed after startup. Restart with the matching pair.".into());
            }
        }
        Ok(report)
    }

    fn load_bundle(&mut self, input: &str) -> Result<Option<String>,String> {
        self.gate_report = None;
        let named = good_bundle_name(input);
        let path = if named {std::path::PathBuf::from(format!("signal-y-bundle-{input}.sybundle"))}
            else {Self::local_checked_bundle_path(input)?};
        let file = match std::fs::File::open(&path) {
            Ok(file) => file,
            Err(e) if named && e.kind()==io::ErrorKind::NotFound =>
                return self.bundle_file(BundleFile::Load,input).map(Some),
            Err(e) => return Err(format!("Could not read {}: {e}",path.display())),
        };
        let data = Self::checked_bundle_text(file)?;
        let name = if named {input.to_owned()} else {
            Self::embedded_checked_bundle_name(&data).ok_or("Invalid checked bundle name or header.")?.to_owned()
        };
        self.queue_checked_bundle(name,path,data);
        Ok(None)
    }

    fn queue_checked_bundle(&mut self,name: String,path: std::path::PathBuf,data: String) {
        self.gate_report = None;
        let cancel = Arc::new(AtomicBool::new(false));
        self.cancellation = Some(cancel.clone());
        self.begin("Rechecking saved paths and witness inputs in Lean | Esc cancels".into(),move|| {
            match eventuality::recheck_bundle(&name,&data,&path,&cancel,eventuality::BundleCheck::SameBuild) {
                Ok((v,b,p,inputs)) => Ok(Reply::CheckedBundle(Box::new(v),b,p,inputs)),
                Err(e) if cancel.load(Ordering::Relaxed) || e.error.kind()==io::ErrorKind::Interrupted =>
                    Err("check cancelled; existing pins unchanged".into()),
                Err(e) => Ok(Reply::BundleGate(export::GateReport {
                    source:name, requested_copy:None, reason:e.error.to_string(), progress:e.progress
                })),
            }
        });
    }

    fn embedded_checked_bundle_name(data: &str) -> Option<&str> {
        let mut lines = data.strip_prefix(eventuality::BUNDLE_HEADER)?.lines();
        lines.next()?.strip_prefix("attachments=")?;
        if lines.next()? != "bundle\tpinned_result\treferent\troute" { return None; }
        let (name,_) = lines.next()?.split_once('\t')?;
        good_bundle_name(name).then_some(name)
    }

    fn local_checked_bundle_path(input: &str) -> Result<std::path::PathBuf,String> {
        let clean = input.strip_prefix('"').and_then(|s|s.strip_suffix('"')).unwrap_or(input);
        let path = Path::new(clean);
        if !path.extension().is_some_and(|ext|ext.eq_ignore_ascii_case("sybundle")) {
            return Err("Enter a saved bundle name or a local .sybundle file path.".into());
        }
        #[cfg(windows)]
        fn local(path: &Path) -> bool {
            use std::path::{Component,Prefix};
            match path.components().next() {
                Some(Component::Prefix(p)) => matches!(p.kind(),Prefix::Disk(_)|Prefix::VerbatimDisk(_)),
                _ => true,
            }
        }
        #[cfg(not(windows))]
        fn local(_: &Path) -> bool {true}
        if !local(path) { return Err("Choose a local file, not a network or device path.".into()); }
        let path = path.canonicalize().map_err(|err|format!("Cannot open checked bundle: {err}"))?;
        if !local(&path) || !path.is_file() {
            return Err("Expected a regular local checked bundle file.".into());
        }
        Ok(path)
    }

    fn recheck_bundle_copy(&mut self, names: &str) -> Result<(),String> {
        self.gate_report = None;
        let (source,target) = names.split_once('|').map(|(a,b)|(a.trim(),b.trim()))
            .ok_or("Enter the saved name and a new name: old-name | new-name.")?;
        if !good_bundle_name(source) || !good_bundle_name(target) || source.eq_ignore_ascii_case(target) {
            return Err("Use two different bundle names (1-48 letters, digits, dashes or underscores).".into());
        }
        let source = source.to_owned();
        let target = target.to_owned();
        let source_path = std::path::PathBuf::from(format!("signal-y-bundle-{source}.sybundle"));
        let target_path = std::path::PathBuf::from(format!("signal-y-bundle-{target}.sybundle"));
        let target_tsv = std::path::PathBuf::from(format!("signal-y-bundle-{target}.tsv"));
        let available = |checked:&Path, tsv:&Path| -> Result<(),String> {
            if checked.try_exists().map_err(|e|e.to_string())? || tsv.try_exists().map_err(|e|e.to_string())? {
                return Err("The new bundle name already exists; nothing overwritten.".into());
            }
            Ok(())
        };
        available(&target_path,&target_tsv)?;
        let file = std::fs::File::open(&source_path).map_err(|e|format!("Could not read {}: {e}",source_path.display()))?;
        let data = Self::checked_bundle_text(file)?;
        let cancel = Arc::new(AtomicBool::new(false));
        self.cancellation = Some(cancel.clone());
        self.begin("Checking saved moves and paths against this Lean build | Esc cancels".into(),move || {
            let (view,bundle,pins,_) = match eventuality::recheck_bundle(&source,&data,&source_path,&cancel,eventuality::BundleCheck::NewCopy) {
                Ok(checked) => checked,
                Err(e) if cancel.load(Ordering::Relaxed) || e.error.kind()==io::ErrorKind::Interrupted =>
                    return Err("check cancelled; no copy created".into()),
                Err(e) => return Ok(Reply::BundleGate(export::GateReport {
                    source, requested_copy:Some(target), reason:e.error.to_string(), progress:e.progress
                })),
            };
            let content = eventuality::encode_bundle(&bundle_tsv(&target,&view.root,&bundle),&pins).map_err(|e|e.to_string())?;
            if content.len() as u64 > MAX_BUNDLE_BYTES { return Err("Bundle exceeds the size limit.".into()); }
            if cancel.load(Ordering::Relaxed) { return Err("Cancelled; no copy created.".into()); }
            available(&target_path,&target_tsv)?;
            let file = OpenOptions::new().write(true).create_new(true).open(&target_path)
                .map_err(|e|format!("Could not create {}: {e}",target_path.display()))?;
            let mut file = file;
            let written = file.write_all(content.as_bytes()).and_then(|_|file.sync_all());
            drop(file);
            if let Err(e) = written {
                let cleanup = std::fs::remove_file(&target_path);
                return Err(format!("Could not finish writing the new copy: {e}.{}",if cleanup.is_err() {" An incomplete copy may remain."} else {""}));
            }
            Ok(Reply::CheckedBundleCopy(target,pins.len()))
        });
        Ok(())
    }

    fn bundle_file(&mut self, action: BundleFile, name: &str) -> Result<String, String> {
        if !good_bundle_name(name) { return Err("Bundle name: 1-48 letters, digits, dashes or underscores.".into()); }
        let v = self.view.as_ref().ok_or("No result pinned.")?;
        if matches!(action, BundleFile::Export) {
            let batch = self.last_batch.as_ref().ok_or("No bundle check to export. Press g first.")?;
            let bundle = self.bundles.get(&v.root).ok_or("No bundle pins for this result.")?;
            if self.step_pins.get(&v.root).map_or(!batch.steps.is_empty(),|steps|steps!=&batch.steps) {
                return Err("Step evidence changed after the check. Press g to check the current bundle.".into());
            }
            let file = export::save(batch, name, &v.root, bundle)?;
            return Ok(format!("Exported {file}"));
        }
        let legacy = format!("signal-y-bundle-{name}.tsv");
        let checked = format!("signal-y-bundle-{name}.sybundle");
        if matches!(action, BundleFile::Save) {
            let bundle = self.bundles.get(&v.root).ok_or("No bundle pins for this result. Press p on a referent.")?;
            let tsv = bundle_tsv(name, &v.root, bundle);
            let (file, other, data) = if let Some(pins) = self.step_pins.get(&v.root).filter(|p|!p.is_empty()) {
                (checked,legacy,eventuality::encode_bundle(&tsv,pins).map_err(|e|e.to_string())?)
            } else {
                (legacy,checked,tsv)
            };
            if Path::new(&other).try_exists().map_err(|e|e.to_string())? {
                return Err(format!("Name is already used by {other}; choose another name."));
            }
            if data.len() as u64 > MAX_BUNDLE_BYTES { return Err("Bundle exceeds the size limit.".into()); }
            OpenOptions::new().write(true).create_new(true).open(&file)
                .and_then(|mut f| f.write_all(data.as_bytes()))
                .map_err(|e| format!("Could not save {file}: {e}. Existing files are not overwritten."))?;
            Ok(format!("Saved {file}"))
        } else {
            let file = legacy;
            let mut data = String::new();
            std::fs::File::open(&file).and_then(|f| f.take(MAX_BUNDLE_BYTES + 1).read_to_string(&mut data))
                .map_err(|e| format!("Could not read {file}: {e}"))?;
            if data.len() as u64 > MAX_BUNDLE_BYTES { return Err("Bundle exceeds the size limit.".into()); }
            let bundle = v.reopen(name, &data).map_err(|e| e.join("; "))?;
            if self.bundles.get(&v.root).is_some_and(|old| old != &bundle) {
                return Err("This result already has different session pins. Nothing replaced.".into());
            }
            self.bundles.insert(v.root.clone(), bundle);
            self.switch(Shelf::Bundle, vec![]);
            Ok(format!("Loaded {file}: exact routes match this Lean trace"))
        }
    }
    fn add_step_pin(&mut self) -> Result<bool,String> {
        let (pair,side) = self.eventual_pair.as_ref().zip(self.eventual_side).ok_or("No checked route selected.")?;
        let proof = self.step_proof.as_ref().ok_or("No step proof selected.")?;
        let pin = eventuality::attach_step(pair,side,proof).map_err(|e|e.to_string())?;
        let root = proof.view.root.clone();
        let bundle = self.bundles.entry(root.clone()).or_default();
        bundle.entry(root.clone()).or_default().insert(Vec::new());
        bundle.entry(pin.referent.clone()).or_default().insert(pin.route.clone());
        let records = self.step_pins.entry(root).or_default();
        if records.iter().any(|saved|saved.machine==pin.machine) { return Ok(false); }
        Ok(records.insert(pin))
    }
    fn open_step_bundle(&mut self) {
        let Some(proof) = &self.step_proof else { return; };
        if self.step_pins.get(&proof.view.root).is_none_or(BTreeSet::is_empty) {
            self.note("Press p to attach this checked move before opening its bundle.",false);
            return;
        }
        if self.last_batch.as_ref().is_some_and(|batch| batch.root != proof.view.root) { self.last_batch = None; }
        self.view = Some((*proof.view).clone());
        self.route = proof.path.clone();
        self.step_bundle_open = true;
        self.switch(Shelf::Bundle,vec![]);
        self.note("Proof bundle includes the held result and both witnesses. z returns to the step.",false);
    }
    fn step_proof_key(&mut self, code: K) -> bool {
        let Some(proof) = self.step_proof.as_mut() else {return false;};
        let Some(node) = proof.path.last().and_then(|n|proof.view.nodes.get(n)) else {return false;};
        match code {
            K::Up => proof.selected = proof.selected.saturating_sub(1),
            K::Down => proof.selected = (proof.selected+1).min(node.refs.len().saturating_sub(1)),
            K::Enter => {
                if let Some((_,name)) = node.refs.get(proof.selected) {
                    if !proof.view.nodes.contains_key(name) {
                        self.note("GATED: this reference was not expanded by the bounded Lean query.",true);
                    } else if proof.path.contains(name) {
                        self.note("That declaration is already on this proof path.",false);
                    } else {
                        proof.path.push(name.clone());
                        proof.selected = 0;
                        self.note("Followed the exact declaration reference.",false);
                    }
                }
            }
            K::Backspace if proof.path.len()>1 => { proof.path.pop(); proof.selected = 0; self.note("Back one declaration.",false); }
            K::Esc | K::Char('z') | K::Backspace => {
                self.step_proof = None;
                self.note("Returned to the selected route; both originals remain held.",false);
            }
            K::Char('p') => match self.add_step_pin() {
                Ok(true) => self.note("Added this move and its exact Lean path to the proof bundle. b opens it.",false),
                Ok(false) => self.note("This move and witness are already in the bundle.",false),
                Err(e) => self.note(format!("GATED: {e}"),true),
            },
            K::Char('b') => self.open_step_bundle(),
            K::Char('e') => self.file_prompt = Some((BundleFile::ExportStep,String::new())),
            K::Char('1') | K::Char('2') => return false,
            _ => {}
        }
        true
    }
    fn eventuality_pair_key(&mut self, code: K) {
        if self.step_proof_key(code) { return; }
        match code {
            K::Char('1') | K::Char('2') => {
                let side = usize::from(code == K::Char('2'));
                self.eventual_side = Some(side);
                self.eventual_step = 0;
                self.step_proof = None;
                self.cursor = [0;3];
                self.offset = [0;3];
                self.focus = 2;
                let pair = self.eventual_pair.as_ref().expect("open pair");
                let r = &pair.runs[side];
                let parked = &pair.runs[1-side];
                self.note(format!("{} route: B={} held; other witness A={} remains in the comparison.",
                    if side == 0 { "Left" } else { "Right" }, r.input.pin, parked.input.source),
                    matches!(r.outcome,eventuality::Outcome::Gated{..}));
            }
            K::Esc | K::Char('z') | K::Backspace if self.eventual_side.is_some() => {
                self.eventual_side = None;
                self.note("Returned to both freshly rechecked routes.",false);
            }
            K::Esc => { self.eventual_pair = None; }
            K::Char('t') => { self.eventual_pair = None; self.eventual_side = None; self.switch(Shelf::Start,vec![]); }
            K::Char('X') => self.file_prompt = Some((BundleFile::CompareEventualities,String::new())),
            K::Char('u') if !self.integrated_runs => self.file_prompt = Some((BundleFile::RunEventuality,String::new())),
            K::Char('U') if !self.integrated_runs => self.file_prompt = Some((BundleFile::OpenEventuality,String::new())),
            K::Up if self.eventual_side.is_some() =>
                self.eventual_step = self.eventual_step.saturating_sub(1),
            K::Down | K::Enter if self.eventual_side.is_some() => {
                let r = &self.eventual_pair.as_ref().unwrap().runs[self.eventual_side.unwrap()];
                if let eventuality::Outcome::Reached(steps) = &r.outcome {
                    if code == K::Down {
                        self.eventual_step = (self.eventual_step+1).min(steps.len()-1);
                    } else {
                        let index = self.eventual_step;
                        let m = &steps[index];
                        let query = eventuality::step_query(r);
                        self.begin(format!("Reading exact Lean references for step {}: {} -> {}",index+1,m.from,m.to),move || {
                            query().map(|v|Reply::StepProof(index,Box::new(v))).map_err(|e|e.to_string())
                        });
                    }
                } else if code == K::Enter {
                    self.note("GATED: this route took no step, so there is no step proof to pin.",true);
                }
            }
            K::PageUp if self.eventual_side.is_some() => self.offset[2] = self.offset[2].saturating_sub(8),
            K::PageDown if self.eventual_side.is_some() => self.offset[2] = self.offset[2].saturating_add(8),
            _ => {}
        }
    }
    fn archive_runs(&mut self) {
        if self.runs.is_some() {return;}
        let result=std::env::var_os("LOCALAPPDATA").map(std::path::PathBuf::from)
            .ok_or_else(||io::Error::other("Windows local data folder unavailable"))
            .and_then(|p|chapter8_runs::Runs::load(p.join("Signal Y").join("Chapter 8 Runs")));
        match result {Ok(r)=>{self.runs=Some(r);self.runs_error=None;}
            Err(e)=>self.runs_error=Some(e.to_string())}
    }
    fn show_catalog(&mut self,start:bool) {
        self.archive_runs();
        self.catalog_open=true; self.focus=2;
        if let Some(r)=&mut self.runs {if start {r.enqueue();}}
        self.refresh_catalog(Instant::now(),true);
    }
    fn refresh_catalog(&mut self,now:Instant,force:bool)->bool {
        if !force && self.catalog_refresh.is_some_and(|t|now.duration_since(t)<Duration::from_secs(4)){return false;}
        self.catalog_refresh=Some(now);
        let root=repo_root();
        let current=root.join(".lake/build/proof-view");
        self.catalog_saved=run_catalog::existing_receipts(&[current]);
        true
    }
    fn catalog_rows(&self)->Vec<run_catalog::Row> {
        let mut rows=self.runs.as_ref().map_or_else(Vec::new,|r|r.catalog_rows());
        rows.extend(self.catalog_saved.iter().map(|r|run_catalog::Row{
            key:r.key.clone(),title:r.title.clone(),state:r.state.clone(),progress:r.progress.clone(),rail:r.rail.clone(),checked_ascii:r.checked_ascii,group:r.group,orbit:false,claims:r.claims.clone(),detail:r.detail.clone()}));
        if self.pending.is_some() && self.status.starts_with("Holding eventuality B=") {
            rows.insert(0,run_catalog::Row{key:"current-eventuality".into(),title:self.status.split(" in Lean").next().unwrap_or(&self.status).into(),
                state:"RUNNING".into(),progress:None,rail:None,checked_ascii:None,group:0,orbit:true,claims:run_catalog::eventual_claims(true),detail:vec!["Planned checker; no current result yet.".into()]});
        }
        rows.sort_by_key(|r|r.group);
        rows
    }
    fn catalog_key(&mut self,code:K)->bool {
        if !self.catalog_open || self.focus!=2 {return false;}
        if self.catalog_compare.is_some() && matches!(code,K::Enter|K::Esc|K::Char('c'|'C')) {
            self.catalog_compare=None;
            return true;
        }
        if self.catalog_detail && matches!(code,K::Left|K::Right|K::Tab|K::Char('1'..='3')) {
            if let (Some(key),Some(runs))=(&self.catalog_selected,&mut self.runs) {
                if runs.catalog_review(key,code) {self.catalog_scroll=0;return true;}
            }
        }
        match code {
            K::Esc|K::F(7)=>{self.catalog_open=false; self.catalog_detail=false;}
            K::Char('n'|'N')=>{
                self.archive_runs();
                if let Some(r)=&mut self.runs {r.enqueue();}
                self.catalog_detail=false;
            }
            K::Char('u'|'U')=>{
                let rows=self.catalog_rows();
                let selected=self.catalog_selected.as_ref().and_then(|key|rows.iter().find(|r|&r.key==key))
                    .or_else(||rows.get(self.catalog_row));
                let retry=selected.and_then(|row|self.runs.as_mut().and_then(|r|r.retry_unfinished(&row.key)));
                if let Some(key)=retry {
                    self.catalog_selected=Some(key);
                    self.catalog_detail=false;
                    self.catalog_scroll=0;
                    self.runs_error=None;
                } else {
                    self.runs_error=Some("U retries an unfinished Chapter 8 recording only.".into());
                }
            }
            K::F(2)=>{}
            K::Char('c'|'C') if !self.catalog_detail=>{
                let rows=self.catalog_rows();
                if let Some(key)=self.catalog_selected.clone().or_else(||rows.get(self.catalog_row).map(|r|r.key.clone())) {
                    if let Some(first)=self.catalog_compare_first.take() {
                        if first!=key {self.catalog_compare=Some((first,key));}
                    } else {self.catalog_compare_first=Some(key);}
                }
            }
            K::Enter=>{
                self.catalog_detail=!self.catalog_detail;
                self.catalog_scroll=0;
            }
            K::Up|K::Down|K::PageUp|K::PageDown=>{
                let up=matches!(code,K::Up|K::PageUp);
                let step=if matches!(code,K::PageUp|K::PageDown){6}else{1};
                if self.catalog_detail {
                    self.catalog_scroll=if up {self.catalog_scroll.saturating_sub(step)} else {self.catalog_scroll.saturating_add(step)};
                } else {
                    let rows=self.catalog_rows();
                    let pos=self.catalog_selected.as_ref().and_then(|key|rows.iter().position(|r|&r.key==key)).unwrap_or(self.catalog_row);
                    self.catalog_row=(if up{pos.saturating_sub(step)}else{pos.saturating_add(step)}).min(rows.len().saturating_sub(1));
                    self.catalog_selected=rows.get(self.catalog_row).map(|r|r.key.clone());
                }
            }
            _=>return false,
        }
        true
    }
    fn open_runs(&mut self) {
        self.runs_open=true;
        if let Some(r)=&mut self.runs {r.show_list();return;}
        let result=std::env::var_os("LOCALAPPDATA").map(std::path::PathBuf::from)
            .ok_or_else(||io::Error::other("Windows local data folder unavailable"))
            .and_then(|p|chapter8_runs::Runs::open(p.join("Signal Y").join("Chapter 8 Runs")));
        match result {Ok(r)=>{self.runs=Some(r);self.runs_error=None;}
            Err(e)=>self.runs_error=Some(e.to_string())}
    }
    fn key(&mut self, code: K, modifiers: KeyModifiers) -> bool {
        if self.referent_ball.visible {
            if matches!(code,K::Char('c'|'C')) && modifiers.contains(KeyModifiers::CONTROL) {return false;}
            match code {
                K::Esc => self.referent_ball.visible=false,
                K::Enter if self.referent_ball.stated.is_none() => {
                    if let Err(e)=referent_ball::Ball::folders().and_then(|p|self.referent_ball.state_in(&p)) {
                        self.referent_ball.status=e.to_string();
                    }
                }
                K::Enter if self.referent_ball.pending.is_none() => {
                    if let Err(e)=self.referent_ball.check() {
                        self.referent_ball.status=e.to_string();
                    }
                }
                K::Backspace if self.referent_ball.stated.is_none() => {self.referent_ball.input.pop();}
                K::Backspace if self.referent_ball.pending.is_none() => {
                    if self.referent_ball.move_input.pop().is_some() { self.referent_ball.mark_move_edited(); }
                }
                K::Char(c) if self.referent_ball.stated.is_some()
                    && self.referent_ball.pending.is_none()
                    && !modifiers.contains(KeyModifiers::CONTROL)
                    && (c.is_ascii_digit() || matches!(c,'-'|'+'|' '))
                    && self.referent_ball.move_input.len() < 60 => {
                    self.referent_ball.move_input.push(c);
                    self.referent_ball.mark_move_edited();
                }
                K::Char(c) if self.referent_ball.stated.is_none()
                    && !c.is_control() && !modifiers.contains(KeyModifiers::CONTROL)
                    && self.referent_ball.input.len()+c.len_utf8() <= 480 => {
                    self.referent_ball.input.push(c);
                }
                _ => {}
            }
            return true;
        }
        if code == K::F(6) && !self.searching && self.file_prompt.is_none() {
            if self.referent_ball.pending.is_some() { self.referent_ball.visible = true; }
            else { self.referent_ball.start(); }
return true; }
        if matches!(code,K::Char('c'|'C')) && modifiers.contains(KeyModifiers::CONTROL) {return false;}
        if self.runs_open {
            if let Some(r)=&mut self.runs {
                if r.at_list() && matches!(code,K::Esc|K::F(7)) {self.runs_open=false;}
                else if !r.input(code,modifiers) {r.show_list();}
            } else if matches!(code,K::Esc|K::F(7)) {self.runs_open=false;}
            return true;
        }
        if !self.searching && self.file_prompt.is_none() && self.flat_key(code,modifiers) {return true;} if self.catalog_key(code) {return true;}
        if code==K::F(7) && self.integrated_runs && self.file_prompt.is_none() && !self.searching && self.pending.is_none() {
            self.show_catalog(false);
            return true;
        }
        if let Some((_,offset)) = &mut self.pinned_receipt {
            match code {
                K::Esc => self.pinned_receipt = None,
                K::Up | K::PageUp => *offset = offset.saturating_sub(if code==K::Up {1} else {6}),
                K::Down | K::PageDown => *offset = offset.saturating_add(if code==K::Down {1} else {6}),
                K::Home => *offset = 0,
                K::End => *offset = usize::MAX,
                K::Char('q') => return false,
                K::Char('c') if modifiers.contains(KeyModifiers::CONTROL) => return false,
                _ => {}
            }
            return true;
        }
        if let Some(pins) = &self.pin_comparison {
            match code {
                K::Esc => self.pin_comparison = None,
                K::Left | K::Right => {
                    let side = usize::from(code==K::Right);
                    self.pinned_receipt = Some((pins[side].clone(),0));
                }
                K::Char('q') => return false,
                K::Char('c') if modifiers.contains(KeyModifiers::CONTROL) => return false,
                _ => {}
            }
            return true;
        }
        if let Some(verdict) = &mut self.walkthrough_verdict {
            match code {
                K::Enter | K::Esc => self.walkthrough_verdict = None,
                K::Up | K::PageUp => verdict.offset = verdict.offset.saturating_sub(if code==K::Up {1} else {6}),
                K::Down | K::PageDown => verdict.offset = verdict.offset.saturating_add(if code==K::Down {1} else {6}),
                K::Home => verdict.offset = 0,
                K::End => verdict.offset = usize::MAX,
                K::Char('q') => return false,
                K::Char('c') if modifiers.contains(KeyModifiers::CONTROL) => return false,
                _ => {}
            }
            return true;
        }
        if let Some(review) = &mut self.walkthrough_review {
            match code {
                K::Enter => {
                    let review = self.walkthrough_review.take().unwrap();
                    self.walkthrough_move = Some(review.matched_move);
                    self.walkthrough_check = Some((review.report,review.inputs));
                    self.queue_checked_bundle(review.name,review.bundle,review.data);
                }
                K::Esc => {
                    self.walkthrough_review = None;
                    self.note("Walkthrough cancelled before running Lean.",false);
                }
                K::Up | K::PageUp => review.offset = review.offset.saturating_sub(if code==K::Up {1} else {6}),
                K::Down | K::PageDown => review.offset = review.offset.saturating_add(if code==K::Down {1} else {6}),
                K::Home => review.offset = 0,
                K::End => review.offset = usize::MAX,
                K::Char('q') => return false,
                K::Char('c') if modifiers.contains(KeyModifiers::CONTROL) => return false,
                _ => {}
            }
            return true;
        }
        if let Some((action, mut name)) = self.file_prompt.take() {
            match code {
                K::Enter => {
                    let n = name.trim();
                    let outcome = match action {
                        BundleFile::SaveOrbit => self.orbit.as_ref().filter(|_|self.orbit_active)
                            .ok_or_else(||"No checked orbit open. Run one with o or reopen one first.".to_owned())
                            .and_then(|o| orbit::save(n,o,self.preimage).map(|file|Some(format!("Saved {file}"))).map_err(|e| e.to_string())),
                        BundleFile::OpenOrbit => self.open_orbit_archive(n).map(|()| None),
                        BundleFile::CompareOrbits => self.compare_archives(n).map(|()| None),
                        BundleFile::RunEventuality => self.run_to_eventuality(n).map(|()|None),
                        BundleFile::OpenEventuality => self.reopen_eventuality(n).map(|()|None),
                        BundleFile::Load => self.load_bundle(n),
                        BundleFile::RecheckCopy => self.recheck_bundle_copy(n).map(|()|None),
                        BundleFile::ExportGate => self.gate_report.as_ref().ok_or_else(||"No current bundle gate report.".to_owned())
                            .and_then(|report|export::save_gate_report(report,n)).map(|file|Some(format!("Exported {file}"))),
                        BundleFile::ExportGateText => self.gate_report.as_ref().ok_or_else(||"No current bundle gate report.".to_owned())
                            .and_then(|report|export::save_gate_text(report,n)).map(|file|Some(format!("Exported {file}"))),
                        BundleFile::OpenStep => self.reopen_step_receipt(n).map(|()|None),
                        BundleFile::OpenReverseComparison => self.read_comparison_report(n).map(|report| {
                            self.historical_comparison = Some(HistoricalComparison {saved:report,offset:0,checks:[None,None],declarations:[vec![],vec![]],opened:None,source:None});
                            self.note("Opened saved comparison without rechecking.",false);
                            None
                        }),
                        BundleFile::CompareEventualities => self.compare_eventualities(n).map(|()|None),
                        BundleFile::CheckWitness => self.check_witness(&name).map(|()|None),
                        BundleFile::RecheckNested => self.check_nested(n).map(|()|None),
                        BundleFile::RecheckReverseCandidate => self.check_reverse_candidate(n).map(|()|None),
                        BundleFile::OpenWitnessReceipt => self.reopen_witness(&name).map(|()|None),
                        BundleFile::AttachNestedInner => self.attach_nested_inner(&name).map(|()|None),
                        BundleFile::ExportWitness => self.witness_receipt.as_ref().filter(|_|self.witness_visible)
                            .ok_or_else(||"No checked finite intake result is open.".to_owned())
                            .and_then(|(receipt,note)|export::save_witness_intake(receipt,note.as_deref(),n))
                            .map(|file|Some(format!("Exported {file}"))),
                        BundleFile::ExportStep => self.step_proof.as_ref()
                            .zip(self.eventual_pair.as_ref()).zip(self.eventual_side)
                            .ok_or_else(||"No checked step proof open.".to_owned())
                            .and_then(|((proof,pair),side)|export::save_step(pair,side,proof,n))
                            .map(|file|Some(format!("Exported {file}"))),
                        BundleFile::ExportComparison => self.comparison.as_ref().ok_or_else(||"No checked comparison open.".to_owned())
                            .and_then(|pair|export::save_comparison(pair,n)).map(|file|Some(format!("Exported {file}"))),
                        _ => self.bundle_file(action,n).map(Some),
                    };
                    match outcome {
                        Ok(Some(message)) => self.note(message, false),
                        Ok(None) => {}
                        Err(e) => self.note(format!("GATED: {e}"), true),
                    }
                }
                K::Esc => self.note("Bundle command cancelled.", false),
                K::Backspace => { name.pop(); self.file_prompt = Some((action,name)); }
                K::Char(c) if !c.is_control() && name.len() < if matches!(action, BundleFile::CompareEventualities) {1040} else if matches!(action, BundleFile::AttachNestedInner | BundleFile::OpenWitnessReceipt | BundleFile::OpenEventuality | BundleFile::OpenStep | BundleFile::OpenReverseComparison | BundleFile::Load) {512} else if matches!(action, BundleFile::RunEventuality | BundleFile::CheckWitness) {240} else if matches!(action, BundleFile::CompareOrbits) {97} else if matches!(action, BundleFile::RecheckCopy) {99} else {48} => { name.push(c); self.file_prompt = Some((action,name)); }
                _ => self.file_prompt = Some((action,name)),
            }
            return true;
        }
        if self.nested_outer_visible.is_some() && self.pending.is_none() {
            match code {
                K::Esc => {self.nested_outer_visible=None; self.nested_inner_attached=None; return true;}
                K::Char('s') => {
                    if let (Some(outer),Some(inner))=(&self.nested_outer_visible,&self.nested_inner_attached) {
                        match nested_outer::save_join(outer,inner) {
                            Ok(name)=>self.note(format!("Saved {name}"),false),
                            Err(e)=>self.note(format!("GATED: {e}"),true),
                        }
                    }
                    return true;
                }
                K::Char('i') => {
                    self.file_prompt=Some((BundleFile::AttachNestedInner,String::new()));
                    return true;
                }
                K::Char('q') => return false,
                _ => return true,
            }
        }
        if self.signed_visible.is_some() && self.pending.is_none() {
            match code {
                K::Esc => {self.signed_visible=None; return true;}
                K::Char('d') => {
                    self.file_prompt=Some((BundleFile::CheckWitness,String::new()));
                    return true;
                }
                K::Char('y') => {
                    self.file_prompt=Some((BundleFile::OpenWitnessReceipt,String::new()));
                    return true;
                }
                K::Char('s') => {
                    if let Some((signed_window::Display::ParentOnly(r),note))=&self.signed_visible {
                        match signed_window::save_parent(r,note.as_deref()) {
                            Ok(name)=>self.note(format!("Saved {name}"),false),
                            Err(e)=>self.note(format!("GATED: {e}"),true),
                        }
                    }
                    return true;
                }
                K::Char('q') => return false,
                _ => return true,
            }
        }
        if !self.searching && (code == K::Char('q') || (code == K::Char('c') && modifiers.contains(KeyModifiers::CONTROL))) {
            if self.pending.is_none() { return false; }
            self.note("A Lean job is still running. Quit is available after it returns.", false);
            return true;
        }
        if self.pending.is_some() {
            if code == K::Esc {
                if let Some(cancel) = &self.cancellation {
                    cancel.store(true, Ordering::Relaxed);
                    self.note("Cancelling Lean check.", false);
                }
            }
            return true;
        }
        if self.searching {
            match code {
                K::Enter | K::Esc => self.searching = false,
                K::Backspace => { self.filter.pop(); }
                K::Char(c) if !c.is_control() && self.filter.len() < 200 => self.filter.push(c),
                _ => {}
            }
            self.cursor[0] = 0; self.offset[0] = 0;
            return true;
        }
        if self.reverse_trace.is_none() {
            if let Some(repo) = &mut self.repo_layers {
                if let Some(history) = &repo.formation_history {
                    match code {
                        K::Esc => {
                            repo.formation_history = None;
                            repo.formation_history_check = None;
                            self.note("Returned to the saved source pins.",false);
                        }
                        K::Enter => {
                            repo.formation_history_check = None;
                            if let Some(reason) = repo.gate() {
                                repo.formation_history_check = Some(Err(format!("{reason} Lean was not run.")));
                                self.note("Formation source pin gated.",true);
                                return true;
                            }
                            let Some(handoff) = repo.registered else {return true;};
                            let root = repo.root.clone();
                            let pins = repo.sources.iter().map(|(_,path,_)|path.clone()).collect::<Vec<_>>();
                            let saved = history.clone();
                            let cancel = Arc::new(AtomicBool::new(false));
                            self.cancellation = Some(cancel.clone());
                            self.begin("Matching recorded inputs before the Lean recheck | Esc cancels".into(),move || {
                                let verified = handoff.formation(&root,&pins,saved.reverse,Some(&saved),&cancel).map(|_|());
                                Ok(Reply::RepositoryHistoryCheck(verified))
                            });
                        }
                        _ => {}
                    }
                    return true;
                }
                if let Some(receipt) = &mut repo.certificate_history {
                    match code {
                        K::Esc => { repo.certificate_history = None; self.note("Returned to the same math handoff.",false); }
                        K::Up | K::PageUp => receipt.offset = receipt.offset.saturating_sub(if code==K::Up {1} else {6}),
                        K::Down | K::PageDown => receipt.offset = receipt.offset.saturating_add(if code==K::Down {1} else {6}),
                        K::Home => receipt.offset = 0,
                        K::End => receipt.offset = usize::MAX,
                        _ => {}
                    }
                    return true;
                }
                if let Some(mut draft) = repo.certificate_receipt_path.take() {
                    match code {
                        K::Esc => self.note("Receipt opening cancelled.",false),
                        K::Enter => match tracework_certificate::open_history(&draft) {
                            Ok(receipt) => {
                                repo.certificate_history = Some(receipt);
                                self.note("Opened a historical receipt. Lean was not run.",false);
                            }
                            Err(reason) => {
                                repo.certificate_receipt_path = Some(draft);
                                self.note(format!("Receipt not opened: {reason}"),true);
                            }
                        },
                        K::Backspace => {draft.pop(); repo.certificate_receipt_path = Some(draft);}
                        K::Char(ch) if !ch.is_control() && draft.len()<640 => {
                            draft.push(ch); repo.certificate_receipt_path = Some(draft);
                        }
                        _ => repo.certificate_receipt_path = Some(draft),
                    }
                    return true;
                }
                if (repo.generated || repo.formation.is_some() ||
                    repo.registered_verdict.as_ref().is_some_and(|v|v.handoff.archives_linked_evidence()))
                    && matches!(code,K::Char('e'|'E')) {
                    let saved = repo_container_archive::save(repo);
                    match saved {
                        Ok(file) => self.note(format!("Saved container: {}",file.file_name().unwrap_or_default().to_string_lossy()),false),
                        Err(err) => self.note(format!("Container not saved: {err}"),true),
                    }
                    return true;
                }
                if let Some(verdict) = &repo.registered_verdict {
                    let supported = verdict.handoff.has_formation();
                    if code==K::Esc && repo.formation.take().is_some() {
                        self.note("Returned to the same source declaration.",false);
                        return true;
                    }
                    if supported && matches!(code,K::Char('g'|'G'|'r'|'R')) {
                        let handoff = verdict.handoff;
                        let reverse = matches!(code,K::Char('r'|'R'));
                        if reverse && repo.formation.is_none() { return true; }
                        repo.formation = None;
                        if let Some(reason) = repo.gate() {
                            self.note(format!("GATED: {reason}"),true);
                            return true;
                        }
                        let root = repo.root.clone();
                        let cancel = Arc::new(AtomicBool::new(false));
                        self.cancellation = Some(cancel.clone());
                        let pins = repo.sources.iter().map(|(_,path,_)|path.clone()).collect::<Vec<_>>();
                        self.begin("Rechecking the exact source and three-lattice gate | Esc cancels".into(),move || {
                            handoff.formation(&root,&pins,reverse,None,&cancel).map(Reply::RepositoryFormation)
                        });
                        return true;
                    }
                    if code==K::Esc {
                        repo.registered_verdict = None;
                        self.note("Returned to the same math handoff.",false);
                    }
                    return true;
                }
                if let Some(verdict) = &repo.certificate_verdict {
                    match code {
                        K::Esc => { repo.certificate_verdict = None; self.note("Returned to the same math handoff.",false); }
                        K::Char('e'|'E') => match verdict.save() {
                            Ok(path) => self.note(format!("Receipt saved: {}",path.file_name().unwrap_or_default().to_string_lossy()),false),
                            Err(err) => self.note(format!("Receipt not saved: {err}"),true),
                        },
                        _ => {}
                    }
                    return true;
                }
                match code {
                    K::Esc => {
                        self.repo_layers = None;
                        let text = if self.added_layers.is_some() {"Returned to the same added flat."}
                            else {"Closed the repository container."};
                        self.note(text,false);
                    }
                    K::Backspace => { repo.cursor = repo.cursor.saturating_sub(1); self.note("Returned to the previous source pin.",false); }
                    K::Char('o'|'O') if repo.tracework_certificate && repo.cursor==repo.sources.len() => {
                        repo.certificate_receipt_path = Some(String::new());
                        self.note("Enter a saved receipt filename or path.",false);
                    }
                    K::Enter => {
                        if let Some(reason) = repo.gate() {
                            self.note(format!("GATED: {reason}"),true);
                        } else if repo.cursor < repo.sources.len() {
                            repo.cursor += 1;
                            self.note("Source pin matched. Continue toward the stored move.",false);
                        } else if let Some(pin) = repo.pin.clone() {
                            self.enter_bundle_move(pin,MoveEntry::AtPin);
                        } else if let Some(check) = repo.registered {
                            let root = repo.root.clone();
                            let cancel = Arc::new(AtomicBool::new(false));
                            self.cancellation = Some(cancel.clone());
                            self.begin("Rechecking the registered declaration in Lean | Esc cancels".into(),move || {
                                check.check(&root,&cancel).map(Reply::RegisteredHandoff)
                            });
                        } else if repo.tracework_certificate {
                            let root = repo.root.clone();
                            let cancel = Arc::new(AtomicBool::new(false));
                            self.cancellation = Some(cancel.clone());
                            self.begin("Matching source receipt and rechecking finite tables in Lean | Esc cancels".into(),move || {
                                tracework_certificate::check(&root,&cancel).map(Reply::RepoCertificate)
                            });
                        } else {
                            let reason = repo.discovery_gate.unwrap_or("No checked Lean move is attached to this repository container.");
                            self.note(format!("GATED: {reason}"),true);
                        }
                    }
                    _ => {}
                }
                return true;
            }
            if let Some(layers) = &mut self.added_layers {
                if let Some(mut draft) = layers.intake.take() {
                    match code {
                        K::Esc => self.note("Result intake cancelled.",false),
                        K::Enter => match RepoLayers::from_result(&draft) {
                            Ok(repo) => {
                                self.repo_layers = Some(repo);
                                self.note("Built a container from the held result; Lean has not run.",false);
                            }
                            Err(reason) => {
                                layers.intake = Some(draft);
                                self.note(format!("GATED: {reason}"),true);
                            }
                        },
                        _ => {
                            let (field,limit) = if draft.edit_checkout {(&mut draft.checkout,640)} else {(&mut draft.result,120)};
                            match code {
                                K::Tab | K::BackTab => draft.edit_checkout = !draft.edit_checkout,
                                K::Backspace => {field.pop();}
                                K::Char(ch) if !ch.is_control() && field.len()+ch.len_utf8()<=limit => field.push(ch),
                                _ => {}
                            }
                            layers.intake = Some(draft);
                        }
                    }
                    return true;
                }
                if let Some(mut draft) = layers.manifest.take() {
                    match code {
                        K::Esc => { self.note("Manifest opening cancelled.",false); }
                        K::Enter => {
                            let pin = layers.pins.get(layers.cursor).cloned();
                            let chosen = draft.trim().trim_matches('"');
                            match RepoLayers::from_manifest(chosen,pin) {
                                Ok(repo) => {
                                    self.repo_layers = Some(repo);
                                    let reopened = self.repo_layers.as_ref().is_some_and(|repo|repo.reopened);
                            self.note(if reopened {"Opened saved container. Lean has not run."} else {"Opened repository manifest."},false);
                                }
                                Err(reason) => {
                                    layers.manifest = Some(draft);
                                    self.note(format!("GATED: {reason}"),true);
                                }
                            }
                        }
                        K::Backspace => { draft.pop(); layers.manifest = Some(draft); }
                        K::Char(ch) if !ch.is_control() && draft.len()<640 => {
                            draft.push(ch); layers.manifest = Some(draft);
                        }
                        _ => { layers.manifest = Some(draft); }
                    }
                    return true;
                }
                match code {
                    K::Esc => self.added_layers = None,
                    K::Up => layers.cursor = layers.cursor.saturating_sub(1),
                    K::Down => layers.cursor = (layers.cursor+1).min(layers.pins.len().saturating_sub(1)),
                    K::Enter => {
                        if let Some(pin) = layers.pins.get(layers.cursor).cloned() {
                            self.enter_bundle_move(pin,MoveEntry::AtPin);
                        }
                    }
                    K::Char('o'|'O') => layers.manifest = Some(String::new()),
                    K::Char('n'|'N') => layers.intake = Some(RepoIntake::default()),
                    K::Char('c'|'C') => {
                        if let Some(pin) = layers.pins.get(layers.cursor).cloned() {
                            self.repo_layers = Some(RepoLayers::new(&repo_root(),pin));
                            self.note("Opened bounded proof-view repository container.",false);
                        }
                    }
                    _ => {}
                }
                return true;
            }
        }
        if let Some(history) = &mut self.historical_comparison {
            if let Some((side,edge,position)) = history.source {
                let go = |pos| Some((side,edge,pos));
                match code {
                    K::Esc => history.source = None,
                    K::Up | K::PageUp => if let SourcePosition::Row(row) = position {
                        history.source = go(SourcePosition::Row(row.saturating_sub(if code==K::Up {1} else {6})));
                    },
                    K::Down | K::PageDown => if let SourcePosition::Row(row) = position {
                        history.source = go(SourcePosition::Row(row.saturating_add(if code==K::Down {1} else {6})));
                    },
                    K::Home => history.source = go(SourcePosition::Row(0)),
                    K::End => history.source = go(SourcePosition::Row(usize::MAX)),
                    K::Char('j'|'J') => history.source = go(SourcePosition::Match),
                    K::Char('g'|'G') if history.source_boundary(side).1.is_some() => history.source = go(SourcePosition::Gate),
                    _ => {}
                }
                return true;
            }
            if let Some((side,edge,offset)) = history.opened.as_mut() {
                match code {
                    K::Char('r'|'R') => {
                        let (side,edge) = (*side,*edge);
                        if history.excerpt(side,edge).is_some() {
                            history.source = Some((side,edge,SourcePosition::Match));
                            self.note("Opened the original receipt at its checked edge.",false);
                        } else {
                            self.note("No checked declaration address to open.",true);
                        }
                    }
                    K::Char('c'|'C') => match history.copy_selected().map(|text|(self.path_clipboard)(&text)) {
                        Some(Ok(())) => self.note("Copied checked declaration and exact edge address.",false),
                        Some(Err(err)) => self.note(format!("Declaration copy failed: {err}"),true),
                        None => self.note("No checked declaration address to copy.",true),
                    },
                    K::Esc => history.opened = None,
                    K::Up | K::PageUp => *offset = offset.saturating_sub(if code==K::Up {1} else {6}),
                    K::Down | K::PageDown => *offset = offset.saturating_add(if code==K::Down {1} else {6}),
                    K::Home => *offset = 0,
                    K::End => *offset = usize::MAX,
                    _ => {}
                }
                return true;
            }
            let offset = &mut history.offset;
            match code {
                K::Left | K::Right => {
                    let side = usize::from(code==K::Right);
                    if let Some(edge) = history.focus().1.and_then(|focus|focus.index) {
                        if history.highlighted(side,edge).is_some() {
                            history.opened = Some((side,edge,0));
                            self.note("Opened the selected checked declaration.",false);
                        } else {
                            self.note("No checked declaration on that side of the highlight.",true);
                        }
                    }
                }
                K::Char('v'|'V') => {
                    if history.checks.iter().all(Option::is_none) {
                        self.note("Excerpt lookup gated: Recheck an archived receipt first with H or P.",true);
                        return true;
                    }
                    let paste = Arc::clone(&self.path_paste);
                    self.begin("Matching copied excerpt to the checked archived receipt...".into(),move || {
                        Ok(Reply::HistoricalExcerptPaste(paste()))
                    });
                }
                K::Char('h'|'p') => {
                    let side = usize::from(code == K::Char('p'));
                    if let Some(inputs) = &history.saved.inputs {
                        let chosen = inputs[side].clone();
                        history.checks[side] = None;
                        history.declarations[side].clear();
                        self.begin(if side == 0 {"Rechecking archived held receipt in Lean..."} else {"Rechecking archived pasted receipt in Lean..."}.into(),move || {
                            let result = if chosen.len()>REVERSE_PATH_LIMIT {
                                Err(io::Error::other("Reverse path receipt is too large"))
                            } else { eventuality::inspect_reverse_path(&chosen) };
                            Ok(Reply::HistoricalReceiptVerdict(side,result))
                        });
                    }
                }
                K::Esc => self.historical_comparison = None,
                K::Up | K::PageUp => *offset = offset.saturating_sub(if code==K::Up {1} else {6}),
                K::Down | K::PageDown => *offset = offset.saturating_add(if code==K::Down {1} else {6}),
                K::Home => *offset = 0,
                K::End => *offset = usize::MAX,
                _ => {}
            }
            return true;
        }
        if let Some((verdict,offset,comparison)) = &mut self.path_verdict {
            let prefix = verdict.as_ref().err().and_then(eventuality::PathMismatch::from_error)
                .filter(|e|e.prefix.len()>1);
            if let (Some((index,page)),Some(edge)) = (&mut self.prefix_cursor,prefix) {
                match code {
                    K::Esc => self.prefix_cursor = None,
                    K::Left if *index>0 => { *index-=1; *page=0; }
                    K::Right if *index+1<edge.prefix.len() => { *index+=1; *page=0; }
                    K::Up | K::PageUp => *page = page.saturating_sub(if code==K::Up {1} else {6}),
                    K::Down | K::PageDown => *page = page.saturating_add(if code==K::Down {1} else {6}),
                    _ => {}
                }
                return true;
            }
            match code {
                K::Char('o') => self.open_comparison_prompt(),
                K::Char('m') if prefix.is_some() => self.prefix_cursor = Some((0,0)),
                K::Char('e') if comparison.is_some() => {
                    let comparison = comparison.as_ref().unwrap();
                    match export::save_reverse_comparison(comparison) {
                        Ok(file) => self.note(format!("Saved {file}"),false),
                        Err(err) => self.note(err,true),
                    }
                }
                K::Esc => self.path_verdict = None,
                K::Up | K::PageUp => *offset = offset.saturating_sub(if code==K::Up {1} else {6}),
                K::Down | K::PageDown => *offset = offset.saturating_add(if code==K::Down {1} else {6}),
                K::Home => *offset = 0,
                K::End => *offset = usize::MAX,
                _ => {}
            }
            return true;
        }
        if let Some(trace) = &mut self.reverse_trace {
            if let Some(browser) = &mut trace.declaration {
                if let Some(offset) = &mut browser.path_offset {
                    match code {
                        K::Char('o') => self.open_comparison_prompt(),
                        K::Char('v') => {
                            let paste = Arc::clone(&self.path_paste);
                            let held = trace.path_receipt();
                            self.begin("Reading pasted receipt and checking it in Lean...".into(),move || {
                                let (verdict,comparison) = match paste() {
                                    Ok(text) => {
                                        let verdict = recheck_receipt_text(&text);
                                        let comparison = held.as_deref().and_then(|held|
                                            eventuality::compare_checked_reverse_paths(held,&text,&verdict));
                                        (verdict,comparison)
                                    }
                                    Err(err) => (Err(err),None),
                                };
                                Ok(Reply::ReverseReceiptVerdict(verdict,comparison))
                            });
                        }
                        K::Char('c') => match trace.path_receipt().map(|text|(self.path_clipboard)(&text)) {
                            Some(Ok(())) => self.note("Copied exact Lean path. No pins changed.",false),
                            Some(Err(err)) => self.note(format!("Clipboard copy failed: {err}"),true),
                            None => self.note("GATED: No checked move and declaration path to copy.",true),
                        },
                        K::Tab => browser.path_offset = None,
                        K::Up | K::PageUp => *offset = offset.saturating_sub(if code==K::Up {1} else {8}),
                        K::Down | K::PageDown => *offset = offset.saturating_add(if code==K::Down {1} else {8}),
                        K::Home => *offset = 0,
                        K::End => *offset = usize::MAX,
                        K::Char('b'|'z') | K::Esc => {
                            trace.declaration = None;
                            self.note("Returned to the same step of the same route.",false);
                        }
                        _ => {}
                    }
                    return true;
                }
                let has_parent = browser.path.len()>1;
                let frame = browser.path.last_mut().unwrap();
                let node = &browser.view.nodes[&frame.name];
                match code {
                    K::Char('b'|'z') | K::Esc => {
                        trace.declaration = None;
                        self.note("Returned to the same step of the same route.",false);
                    }
                    K::Up | K::Down => {
                        frame.selected = if code==K::Up {frame.selected.saturating_sub(1)}
                            else {(frame.selected+1).min(node.refs.len().saturating_sub(1))};
                        self.note("Select a Lean reference to inspect.",false);
                    }
                    K::Enter => match browser.follow() {
                        Ok(true) => self.note("Followed the exact Lean reference.",false),
                        Ok(false) => self.note("No references listed for this declaration.",false),
                        Err(reason) => self.note(reason,true),
                    },
                    K::Backspace if has_parent => {
                        browser.path.pop();
                        self.note("Returned to the parent declaration.",false);
                    }
                    K::Tab => browser.path_offset = Some(0),
                    K::PageUp => frame.offset = frame.offset.saturating_sub(3),
                    K::PageDown => frame.offset = frame.offset.saturating_add(3).min(node.statement.len()),
                    _ => {}
                }
                return true;
            }
            let previous = trace.position;
            match code {
                K::Char('g') if trace.back_step().is_some() => {
                    if let Err(err) = self.check_withheld() { self.note(format!("GATED: {err}"),true); }
                }
                K::Char('n') if trace.back_step().is_some_and(|(i,_)|i>0) => {
                    self.file_prompt = Some((BundleFile::RecheckNested,String::new()));
                }
                K::Char('x') if trace.back_step().is_some() => {
                    self.file_prompt = Some((BundleFile::RecheckReverseCandidate,String::new()));
                }
                K::Char('k') => {
                    if let Some((index,step)) = trace.back_step() {
                        let query = eventuality::step_query(&trace.run);
                        let caption = format!("Reading Lean for forward step {}: {} -> {}",index+1,step.from,step.to);
                        self.begin(caption,move || {
                            query().map(|v|Reply::ReverseDeclaration(index,Box::new(v))).map_err(|e|e.to_string())
                        });
                    } else {
                        self.note("GATED: At retained A; no earlier step in this route.",true);
                    }
                }
                K::Left | K::Up | K::Enter => trace.position = trace.position.saturating_sub(1),
                K::Right | K::Down => trace.position = (trace.position+1).min(trace.steps().len()),
                K::Home => trace.position = trace.steps().len(),
                K::Char('b'|'z') | K::Esc => {
                    self.reverse_trace = None;
                    self.note("Returned to the same bundle row. Both routes are unchanged.",false);
                }
                _ => {}
            }
            if (self.fault || (self.status.starts_with("PROVED: Retained") || self.status.starts_with("PROVED: Nested"))) && self.reverse_trace.as_ref().is_some_and(|t|t.position != previous) {
                self.note("Moved within the selected checked route.",false);
            }
            return true;
        }
        if self.bundle_anchor.is_some() {
            if code==K::Char('b') || (self.eventual_side.is_none() && matches!(code,K::Char('z')|K::Esc|K::Backspace)) {
                self.return_to_bundle_move();
            } else if !matches!(code,K::Char('t'|'X'|'u'|'U'|'E')) {
                self.eventuality_pair_key(code);
            } else {
                self.note("Press b to return to the bundle before opening another result.",false);
            }
            return true;
        }
        if code == K::Char('E') {
            self.file_prompt = Some((BundleFile::OpenStep,String::new()));
            return true;
        }
        if self.step_bundle_open && matches!(code,K::Char('z') | K::Esc) {
            self.step_bundle_open = false;
            self.note("Returned to the same step and exact Lean path.",false);
            return true;
        }
        if self.eventual_pair.is_some() && !self.step_bundle_open {
            self.eventuality_pair_key(code);
            return true;
        }
        match code {
            K::Tab => self.focus = (self.focus + 1) % 3,
            K::BackTab => self.focus = (self.focus + 2) % 3,
            K::Left => self.focus = self.focus.saturating_sub(1),
            K::Right => self.focus = (self.focus + 1).min(2),
            K::Char('a'|'A') if self.focus==2 && !self.orbit_active && !self.run_visible && self.comparison.is_none() => {
                let pins = self.view.as_ref().and_then(|view|self.step_pins.get(&view.root))
                    .map(|pins|pins.iter().cloned().collect()).unwrap_or_default();
                self.added_layers = Some(AddedLayers {pins,cursor:0,offset:0,manifest:None,intake:None});
                self.note("Added flats for the pinned result.",false);
            }
            K::Char('/') => { self.searching = true; self.filter.clear(); self.focus = 0; }
            K::Char('X') => self.file_prompt = Some((BundleFile::CompareEventualities,String::new())),
            K::Char('y') => self.file_prompt = Some((BundleFile::OpenWitnessReceipt,String::new())),
            K::Char('d') => self.file_prompt = Some((BundleFile::CheckWitness,String::new())),
            K::Char('u') if !self.integrated_runs => self.file_prompt = Some((BundleFile::RunEventuality,String::new())),
            K::Char('U') if !self.integrated_runs => self.file_prompt = Some((BundleFile::OpenEventuality,String::new())),
            K::Char('e') if self.witness_visible =>
                self.file_prompt = Some((BundleFile::ExportWitness,String::new())),
            K::Esc if self.witness_visible => { self.witness_visible = false; }
            K::Char('t') if self.witness_visible => {
                self.witness_visible = false; self.run_visible = false; self.comparison = None;
                self.switch(Shelf::Start,vec![]);
            }
            _ if self.witness_visible => {}

            K::Char('t') => { self.run_visible = false; self.comparison = None; self.switch(Shelf::Start, vec![]); }
            K::Char('b') => { self.run_visible = false; self.comparison = None; self.orbit_active = false; self.switch(Shelf::Bundle, vec![]); }
            K::Char('o') if !self.integrated_runs => { self.run_visible = false; self.comparison = None; self.switch(Shelf::Orbits, vec![]); }
            K::Char('1') if !self.run_visible && self.comparison.is_some() => self.enter_compared_side(0),
            K::Char('2') if !self.run_visible && self.comparison.is_some() => self.enter_compared_side(1),
            K::Char('z') => { self.run_visible = false; if self.comparison.is_none() { self.return_to_comparison(); } },
            K::Char('e') if !self.run_visible && self.comparison.is_some() =>
                self.file_prompt = Some((BundleFile::ExportComparison,String::new())),
            K::Char('k') if !self.run_visible && self.comparison.is_some() => {
                self.show_comparison_proofs = !self.show_comparison_proofs;
                self.focus = 2;
                self.offset[2] = 0;
            }
            K::Char('x') => self.file_prompt = Some((BundleFile::CompareOrbits, String::new())),
            K::Char('w') => self.file_prompt = Some((BundleFile::SaveOrbit, String::new())),
            K::Char('j') => self.file_prompt = Some((BundleFile::OpenOrbit, String::new())),
            K::Char('v') if self.orbit.is_some() => {
                self.run_visible = false;
                self.comparison = None;
                self.orbit_active = true;
                self.switch(Shelf::Preimages, vec![]);
            }
            K::Char('i') if self.orbit.is_some() => {
                self.run_visible = false;
                self.comparison = None;
                self.orbit_active = true; self.focus = 1; self.cursor[1] = 0; self.offset[2] = 0;
                self.note("Reopened the held orbit container. Enter opens the selected Lean proof.", false);
            }
            K::Char(c) if self.run_visible && "prfgcslew/".contains(c) => {
                self.note("This is an eventuality run. Use u for another or t for the proof catalog.", false);
            }
            K::Char(c) if self.comparison.is_some() && "prfgcslew/".contains(c) => {
                self.note("Comparison is read-only. Press i, o, or j to leave it.", false);
            }
            K::Char(c) if self.orbit_active && "prfgcsle".contains(c) => {
                self.note("Open one of the orbit's Lean proofs first to use proof pins or checks.", false);
            }
            K::Char('m') => {
                self.run_visible = false;
                self.comparison = None;
                self.begin("Finding tracked Lean modules.".into(), || {
                    module_matches("").map(Reply::Modules).map_err(|e| e.to_string())
                });
            }
            K::Char('p') => self.record(),
            K::Char('s') => self.file_prompt = Some((BundleFile::Save, String::new())),
            K::Char('l') => self.file_prompt = Some((BundleFile::Load, String::new())),
            K::Char('L') => self.file_prompt = Some((BundleFile::RecheckCopy, String::new())),
            K::Char('h'|'H') => if self.gate_report.is_some() {
                let format = if code==K::Char('H') {BundleFile::ExportGateText} else {BundleFile::ExportGate};
                self.file_prompt = Some((format,String::new()));
            } else {
                self.note("No bundle gate to export. Reopen or recheck a saved bundle first.",false);
            },
            K::Char('e') => self.file_prompt = Some((BundleFile::Export, String::new())),
            K::Char('g') => self.verify_bundle(),
            K::Char('P') if matches!(self.shelf,Shelf::Bundle) => {
                if let Some(pin) = self.selected_move_pin() {
                    self.pinned_receipt = Some((pin,0));
                } else {
                    self.note("Select a MOVE in the bundle's left pane to open its receipt.",false);
                }
            }
            K::Char('M') if matches!(self.shelf,Shelf::Bundle) => {
                if let Some(pin) = self.selected_move_pin() {
                    match self.marked_pin.take() {
                        Some(held) if held.machine == pin.machine => self.note("Move mark cleared.",false),
                        Some(held) => {
                            self.pin_comparison = Some([held,pin]);
                            self.note("Original pins are unchanged.",false);
                        }
                        None => {
                            self.note(format!("First move marked: {}. Shift+M on the second MOVE.",pin.label()),false);
                            self.marked_pin = Some(pin);
                        }
                    }
                } else {
                    self.note("Select a MOVE in the bundle's left pane to mark or compare.",false);
                }
            }
            K::Char('R') if matches!(self.shelf,Shelf::Bundle) => {
                let selected = self.rows().get(self.cursor[0]).map(|(index,_)|*index);
                match selected.and_then(|index|self.bundle_rows().into_iter().nth(index)) {
                    Some(BundleRow::Move(pin)) => self.enter_bundle_move(pin,MoveEntry::FromResult),
                    _ => self.note("Select a MOVE row before tracing backward from B.",false),
                }
            }
            K::Char('r') => self.verify(Mode::Replay),
            K::Char('f') => self.verify(Mode::Fresh),
            K::Char('c') => self.verify(Mode::Source),
            K::Enter => self.enter(),
            K::Backspace if self.route.len() > 1 => {
                self.route.pop(); self.focus = 1; self.cursor[1] = 0; self.offset[1] = 0;
                self.note("Returned to the preceding referent.", false);
            }
            K::Home if self.view.is_some() => { self.route.truncate(1); self.focus = 1; self.cursor[1] = 0; self.offset[1] = 0; }
            K::Up | K::PageUp if self.focus == 2 =>
                self.offset[2] = self.offset[2].saturating_sub(if code == K::Up { 1 } else { 8 }),
            K::Down | K::PageDown if self.focus == 2 =>
                self.offset[2] = self.offset[2].saturating_add(if code == K::Down { 1 } else { 8 }),
            K::Up | K::PageUp =>
                self.cursor[self.focus] = self.cursor[self.focus].saturating_sub(if code == K::Up { 1 } else { 8 }),
            K::Down | K::PageDown => {
                let count = if self.focus == 0 && self.comparison.is_some() { 2 }
                    else if self.focus == 0 { self.rows().len() }
                    else if self.orbit_active { orbit::PROOFS.len() }
                    else { self.node().map_or(0, |n| n.refs.len()) };
                self.cursor[self.focus] = (self.cursor[self.focus] + if code == K::Down { 1 } else { 8 })
                    .min(count.saturating_sub(1));
            }
            _ => {}
        }
        true
    }
}
fn short(s: &str) -> &str { s.rsplit_once('.').map_or(s, |(_, tail)| tail) }

fn clip(text: &str, width: usize) -> String {
    let mut s = String::new();
    let mut used = 0;
    for c in text.chars() {
        if c.is_control() { continue; }
        let w = c.width().unwrap_or(0);
        if used + w > width { break; }
        used += w;
        s.push(c);
    }
    s.extend(std::iter::repeat_n(' ', width.saturating_sub(used)));
    s
}

fn line(out: &mut impl Write, x: u16, y: u16, width: u16, text: &str, fg: Color, bg: Color) -> io::Result<()> {
    queue!(out, MoveTo(x,y), SetForegroundColor(fg), SetBackgroundColor(bg), Print(clip(text, width as usize)))
}
fn source_receipt_rows(input: &str, matched: usize, checked: usize, gate: Option<&eventuality::PathMismatch>, width: usize) -> (Vec<(String,Color)>,usize,Option<usize>) {
    let mut rows = Vec::new();
    let mut edge = 0;
    let mut anchor = 0;
    let mut gate_anchor = None;
    for raw in input.lines() {
        let (text,color) = if raw.starts_with("edge=[") {
            edge += 1;
            let (label,color) = if edge==matched && edge<=checked {
                anchor = rows.len();
                ("MATCHED",CYAN)
            } else if edge<=checked {("CHECKED",GREEN)}
            else if gate.is_some_and(|g|g.index==edge) {
                gate_anchor = Some(rows.len());
                ("GATED",GOLD)
            }
            else {("NOT CHECKED",DIM)};
            (format!("{label} EDGE {edge} | {raw}"),color)
        } else { (raw.to_owned(),DIM) };
        rows.extend(wrap(&text,width).into_iter().map(|row|(row,color)));
        if color==GOLD {
            if let Some(gate) = gate {
                rows.extend(wrap(&format!("Lean: {}",gate.reason),width).into_iter().map(|row|(row,GOLD)));
            }
        }
    }
    (rows,anchor,gate_anchor)
}

fn row_window(selection: usize, offset: &mut usize, space: usize) {
    if selection < *offset { *offset = selection; }
    if selection >= (*offset).saturating_add(space) { *offset = selection + 1 - space.max(1); }
}
fn wrap(text: &str, width: usize) -> Vec<String> {
    let width = width.max(1);
    let mut lines = vec![String::new()];
    let mut used = 0;
    for c in text.chars() {
        if c == '\n' { lines.push(String::new()); used = 0; continue; }
        let c = if c == '\t' { ' ' } else { c };
        if c.is_control() { continue; }
        let step = c.width().unwrap_or(0);
        if used + step > width && used > 0 { lines.push(String::new()); used = 0; }
        lines.last_mut().unwrap().push(c);
        used += step;
    }
    lines
}

fn paint(a: &mut App, out: &mut impl Write, cols: u16, rows: u16) -> io::Result<()> {
    queue!(out, SetBackgroundColor(BASE), Clear(ClearType::All))?;
    if cols < 85 || rows < 21 {
        line(out, 0, 0, cols.saturating_sub(1), "Signal Y  |  Resize to at least 85 x 21, or press q.", GOLD, BASE)?;
        return out.flush();
    }
    let w = cols - 1;
    if a.referent_ball.visible { return paint_referent_ball(&a.referent_ball,out,w,rows); }
    if a.runs_open {
        if let Some(r)=&mut a.runs {r.paint(out,w,rows)?;}
        else {
            line(out,0,0,w,"SIGNAL Y / CHAPTER 8 / RUNS",VIOLET,TOP)?;
            line(out,0,3,w,a.runs_error.as_deref().unwrap_or("The run archive could not be opened."),GOLD,BASE)?;
            line(out,0,rows-2,w,"Esc: main viewer",CYAN,BASE)?;
        }
        return out.flush();
    }
    if let Some(repo) = a.repo_layers.as_mut().filter(|_|a.reverse_trace.is_none()) {
        if let Some(receipt) = &mut repo.certificate_history {
            line(out,0,0,w,"  SIGNAL Y    /    HISTORICAL TRACEWORK RECEIPT",VIOLET,TOP)?;
            line(out,0,2,w,"  NOT RECHECKED | Stored record only. No Lean check was run.",GOLD,ACTIVE)?;
            line(out,0,4,w,&format!("  {}",receipt.name),CYAN,PANEL)?;
            let parts = wrap(&receipt.text,usize::from(w-4));
            let space = usize::from(rows-9);
            receipt.offset = receipt.offset.min(parts.len().saturating_sub(space));
            for (i,part) in parts.iter().skip(receipt.offset).take(space).enumerate() {
                line(out,0,6+i as u16,w,&format!("  {part}"),INK,BASE)?;
            }
            line(out,0,rows-2,w,"  UP/DOWN scroll   HOME start   END last row   ESC math handoff",CYAN,PANEL)?;
            queue!(out,ResetColor)?;
            return out.flush();
        }
        if let Some(draft) = &repo.certificate_receipt_path {
            line(out,0,0,w,"  SIGNAL Y    /    OPEN SAVED TRACEWORK RECEIPT",VIOLET,TOP)?;
            line(out,0,2,w,"  Enter a saved receipt filename or local .txt path.",CYAN,PANEL)?;
            for (i,part) in wrap(draft,usize::from(w-4)).iter().take(8).enumerate() {
                line(out,0,4+i as u16,w,&format!("  {part}"),INK,BASE)?;
            }
            if a.fault { line(out,0,rows-4,w,&a.status,GOLD,BASE)?; }
            line(out,0,rows-2,w,"  ENTER open as history   ESC math handoff",CYAN,PANEL)?;
            queue!(out,ResetColor)?;
            return out.flush();
        }
        if let Some(history) = &repo.formation_history {
            let v = &history.result;
            line(out,0,0,w,"  SIGNAL Y    /    HISTORICAL FORMATION RECEIPT",VIOLET,TOP)?;
            let (label, color) = match &repo.formation_history_check {
                Some(Ok(())) => ("  RECHECKED | Fresh Lean matched the exact archived verdict.",GREEN),
                Some(Err(_)) => ("  GATED | Historical record retained; no live flat installed.",GOLD),
                None if a.pending.is_some() => ("  RECHECKING | Comparing recorded inputs before Lean.",CYAN),
                None => ("  NOT RECHECKED | Stored record only. No Lean check was run.",GOLD),
            };
            line(out,0,2,w,label,color,ACTIVE)?;
            let lock = if history.reverse {"reversed"} else {"original"};
            line(out,0,4,w,&format!("  Recorded {lock} lock: {} formed; {} stayed gated.",v.retained,v.substitute),INK,PANEL)?;
            line(out,0,5,w,&format!("  Recorded parent {} | widths {} to {}",v.parent,v.source_width,v.parent_width),DIM,BASE)?;
            line(out,0,7,w,&format!("  Equality: {}",history.theorem),CYAN,BASE)?;
            line(out,0,8,w,&format!("  Distinctness: {}",history.distinctness),CYAN,BASE)?;
            for (i,((_,path,_), source)) in repo.sources.iter().zip(&repo.witness).enumerate() {
                if let Ok((number,_)) = source {
                    line(out,0,10+i as u16,w,&format!("  Source pin: {path}:{number}"),INK,BASE)?;
                }
            }
            if let Some(Err(reason)) = &repo.formation_history_check {
                for (i,part) in wrap(reason,usize::from(w-4)).iter().take(3).enumerate() {
                    line(out,0,rows-5+i as u16,w,&format!("  {part}"),GOLD,BASE)?;
                }
            } else {
                line(out,0,rows-4,w,"  The original receipt and pins remain unchanged.",DIM,BASE)?;
            }
            line(out,0,rows-2,w,if a.pending.is_some() {"  ESC cancel recheck"} else {"  ENTER recheck exact inputs   ESC saved source pins"},CYAN,PANEL)?;
            queue!(out,ResetColor)?;
            return out.flush();
        }
        if let Some(receipt) = &repo.formation {
            let result = &receipt.result;
            line(out,0,0,w,"  SIGNAL Y    /    REPOSITORY FORMATION GATE",VIOLET,TOP)?;
            line(out,0,2,w,"  PROVED: Exact finite formation | Lean trust=0",GREEN,ACTIVE)?;
            line(out,0,4,w,&format!("  Held parent: {} | widths: {} to {}",result.parent,result.source_width,result.parent_width),CYAN,PANEL)?;
            line(out,0,6,w,&format!("  AFFINE     Projection fixes the held parent at {}.",result.parent),INK,BASE)?;
            line(out,0,7,w,&format!("  EXACT      Retained witness {} forms the flat.",result.retained),GREEN,BASE)?;
            line(out,0,8,w,&format!("  RESIDUE    {} shares the parent; substitution is GATED.",result.substitute),GOLD,BASE)?;
            line(out,0,10,w,"  Scope: this finite Lean case only. The original source and pins are unchanged.",DIM,BASE)?;
            if a.status.starts_with("Saved container:") || a.fault {
                line(out,0,rows-4,w,&a.status,if a.fault {GOLD} else {CYAN},BASE)?;
            }
            line(out,0,rows-2,w,"  E save receipt   R reversed lock   G original lock   ESC source proof",CYAN,PANEL)?;
            queue!(out,ResetColor)?;
            return out.flush();
        }
        if let Some(verdict) = &repo.registered_verdict {
            let check = verdict.handoff;
            line(out,0,0,w,"  SIGNAL Y    /    REGISTERED LEAN HANDOFF",VIOLET,TOP)?;
            line(out,0,2,w,&format!("  PROVED: Exact Lean declaration | trust=0 | {:.2}s",verdict.elapsed.as_secs_f32()),GREEN,ACTIVE)?;
            line(out,0,4,w,check.theorem,CYAN,PANEL)?;
            for (i,part) in wrap(check.result,usize::from(w-4)).iter().enumerate() {
                line(out,0,6+i as u16,w,&format!("  {part}"),INK,BASE)?;
            }
            line(out,0,9,w,&format!("  Axiom audit: {}.",check.axioms),DIM,BASE)?;
            let source = if verdict.external_evidence {
                "  EXTERNAL EVIDENCE MATCHED | Lean ran only in the viewer checkout."
            } else { "  LOCAL EVIDENCE MATCHED | Lean ran in the viewer checkout." };
            line(out,0,11,w,source,CYAN,BASE)?;
            if check.rust_witness_path().is_some() {
                line(out,0,12,w,"  RUST SOURCE MATCHED | Lean proves the loop under the primitive contracts.",GOLD,BASE)?;
                line(out,0,13,w,"  This does not verify the compiler, allocator or broader implementation.",DIM,BASE)?;
            } else if check.backward_additive {
                line(out,0,12,w,"  LIVE LEAN: exact recovery digits for the modeled loop, widths 0-39.",GOLD,BASE)?;
                line(out,0,13,w,"  RUST REPLAY: historical test receipt, not rerun or formally proved here.",DIM,BASE)?;
            } else {
            line(out,0,12,w,"  Scope: this declaration only, not surrounding prose or implementations.",GOLD,BASE)?;
            }
            if a.status.starts_with("Saved container:") || a.fault {
                line(out,0,rows-4,w,&a.status,if a.fault {GOLD} else {CYAN},BASE)?;
            }
            let keys = if check.has_formation() && repo.generated {"  G check formation gate   E save container   ESC same math handoff"}
                else if check.has_formation() {"  G check formation gate   ESC same math handoff"}
                else if repo.generated || check.archives_linked_evidence() {"  E save container   ESC same math handoff"} else {"  ESC return to the same math handoff"};
            line(out,0,rows-2,w,keys,CYAN,PANEL)?;
            queue!(out,ResetColor)?;
            return out.flush();
        }
        if let Some(verdict) = &repo.certificate_verdict {
            line(out,0,0,w,"  SIGNAL Y    /    TRACEWORK B-ONLY LEAN CERTIFICATE",VIOLET,TOP)?;
            line(out,0,2,w,&format!("  PROVED: Exported finite tables only | Lean {:.2}s",verdict.elapsed.as_secs_f32()),GREEN,ACTIVE)?;
            line(out,0,4,w,tracework_certificate::NAME,CYAN,PANEL)?;
            line(out,0,6,w,"  81 states: both inverse laws and h(p(i)) = q(h(i)) for every i.",INK,BASE)?;
            line(out,0,7,w,"  Axiom audit: propext.",DIM,BASE)?;
            line(out,0,9,w,"  SOURCE REPLAY | Export receipt and the two required source files matched.",GOLD,PANEL)?;
            line(out,0,10,w,"  Python implementation and simultaneous A/B conjugacy are not proved.",DIM,BASE)?;
            line(out,0,12,w,"  Canonical table SHA-256:",DIM,BASE)?;
            line(out,0,13,w,tracework_certificate::TABLE_SHA,DIM,BASE)?;
            if a.status.starts_with("Receipt ") {
                line(out,0,rows-4,w,&format!("  {}",a.status),if a.fault {GOLD} else {CYAN},BASE)?;
            }
            line(out,0,rows-2,w,"  E save receipt   ESC return to the same math handoff",CYAN,PANEL)?;
            queue!(out,ResetColor)?;
            return out.flush();
        }
        line(out,0,0,w,"  SIGNAL Y    /    REPOSITORY FLAT CONTAINER",VIOLET,TOP)?;
        line(out,0,2,w,&format!("  Pinned result: {}",repo.result),CYAN,PANEL)?;
        let subtitle = if repo.generated {"  Suggested pins are source observations. Lean checks the declaration separately."}
            else {"  Source pins link code and docs; Lean checks the mathematical move only."};
        line(out,0,3,w,subtitle,GOLD,BASE)?;
        if repo.reopened {
            let status = if repo.has_prior_check {"  SAVED CONTAINER | Historical Lean check, not rechecked."}
                else {"  SAVED CONTAINER | No Lean check recorded."};
            line(out,0,4,w,status,GOLD,PANEL)?;
        }
        for (i,(label,path,_)) in repo.sources.iter().enumerate() {
            let address = match &repo.witness[i] {
                Ok((n,_)) => format!("{path}:{n}"),
                Err(_) => "GATED: source witness missing or ambiguous".into(),
            };
            let marker = if repo.cursor==i {">"} else {" "};
            line(out,0,5+i as u16,w,&format!(" {marker} {}. {label} | {address}",i+1),INK,if repo.cursor==i {ACTIVE} else {BASE})?;
        }
        let index = repo.sources.len();
        let marker = if repo.cursor==index {">"} else {" "};
        let (math,color) = match &repo.pin {
            Some(pin) => (format!("Move receipt | {}",pin.label()),CYAN),
            None if repo.registered.is_some() => (format!("Math handoff | {}",repo.registered.unwrap().theorem),CYAN),
            None if repo.tracework_certificate => ("Math handoff | Tracework 81-state Lean certificate".into(),CYAN),
            None => (format!("MATH HANDOFF GATED | {}",repo.discovery_gate.unwrap_or("No checked move attached")),GOLD),
        };
        line(out,0,5+index as u16,w,&format!(" {marker} {}. {math}",index+1),color,if repo.cursor==index {ACTIVE} else {BASE})?;
        if let Some(Ok((_,row))) = repo.witness.get(repo.cursor) {
            let start = 7+index as u16;
            for (i,part) in wrap(row,usize::from(w-4)).iter().take(usize::from((rows-4).saturating_sub(start))).enumerate() {
                line(out,0,start+i as u16,w,&format!("  {part}"),DIM,BASE)?;
            }
        }
        if a.pending.is_some() || a.fault || a.status.starts_with("Saved container:") {
            line(out,0,rows-4,w,&format!("  {}",a.status),if a.fault {GOLD} else {CYAN},PANEL)?;
        }
        let help = if a.pending.is_some() {"  ESC cancel check"}
            else if repo.reopened && repo.registered.is_some_and(|h|h.backward_additive) {
                if repo.cursor!=index {"  ENTER next source pin   BKSP prev   ESC flats"}
                else {"  ENTER recheck Lean only   BKSP prev   ESC flats"}
            } else if repo.generated {
            if repo.cursor!=index {"  ENTER next source pin   E save container   BKSP prev   ESC flats"}
            else if repo.registered.is_some() {"  ENTER check registered proof   E save container   BKSP prev   ESC flats"}
            else {"  Math stays gated   E save container   BKSP prev   ESC flats"}
        } else if repo.cursor==index {
            if repo.pin.is_some() {"  ENTER reverse into move   BKSP previous source pin   ESC flats"}
            else if repo.registered.is_some() {"  ENTER check registered proof   BKSP previous source pin   ESC flats"}
            else if repo.tracework_certificate {"  ENTER check the Lean certificate   O open receipt   BKSP prev   ESC flats"}
            else {"  Math stays gated   BKSP previous source pin   ESC flats"}
        } else {"  ENTER next source pin   BKSP previous source pin   ESC flats"};
        let help = if a.added_layers.is_none() {help.replace("ESC flats","ESC viewer")} else {help.to_owned()};
        line(out,0,rows-2,w,&help,CYAN,PANEL)?;
        queue!(out,ResetColor)?;
        return out.flush();
    }
    if let Some(layers) = a.added_layers.as_mut().filter(|_|a.reverse_trace.is_none()) {
        line(out,0,0,w,"  SIGNAL Y    /    ADDED FLATS",VIOLET,TOP)?;
        line(out,0,2,w,"  Start at an exact pinned move and trace back through its checked route.",CYAN,PANEL)?;
        if let Some(draft) = &layers.intake {
            line(out,0,4,w,"  HOLD A RESULT | Keep the words you want to trace.",VIOLET,PANEL)?;
            for (row,label,value,active) in [
                (6,"Held result",draft.result.as_str(),!draft.edit_checkout),
                (11,"Checkout (blank = viewer checkout)",draft.checkout.as_str(),draft.edit_checkout),
            ] {
                line(out,0,row,w,&format!("  {label}"),CYAN,if active {ACTIVE} else {PANEL})?;
                for (i,part) in wrap(value,usize::from(w-4)).iter().take(3).enumerate() {
                    line(out,0,row+1+i as u16,w,&format!("  {part}"),INK,BASE)?;
                }
            }
            if a.fault { line(out,0,rows-4,w,&a.status,GOLD,BASE)?; }
            line(out,0,rows-2,w,"  TAB change field   ENTER build container   ESC flats",CYAN,PANEL)?;
            queue!(out,ResetColor)?;
            return out.flush();
        }
        if let Some(draft) = &layers.manifest {
            line(out,0,5,w,"  Repository manifest path or saved container filename (.tsv):",CYAN,PANEL)?;
            for (i,part) in wrap(draft,usize::from(w-4)).iter().take(8).enumerate() {
                line(out,0,7+i as u16,w,&format!("  {part}"),INK,BASE)?;
            }
            if a.fault { line(out,0,rows-4,w,&a.status,GOLD,BASE)?; }
            line(out,0,rows-2,w,"  ENTER open manifest   ESC flats",CYAN,PANEL)?;
            queue!(out,ResetColor)?;
            return out.flush();
        }
        if layers.pins.is_empty() {
            line(out,0,5,w,"  GATED: No move receipt attached to this result.",GOLD,BASE)?;
        }
        let space = usize::from(rows-10);
        row_window(layers.cursor,&mut layers.offset,space);
        for (i,pin) in layers.pins.iter().enumerate().skip(layers.offset).take(space) {
            let selected = i==layers.cursor;
            let marker = if selected {">"} else {" "};
            line(out,0,5+(i-layers.offset) as u16,w,&format!(" {marker} {}",pin.label()),INK,if selected {ACTIVE} else {BASE})?;
        }
        if a.pending.is_some() || a.fault {
            line(out,0,rows-4,w,&format!("  {}",a.status),GOLD,PANEL)?;
        }
        let help = if a.pending.is_some() {"  ESC cancel check"} else if layers.pins.is_empty() {"  N build from result   O open manifest   ESC panel 03"}
            else {"  N from result  O open manifest  C repo container  ENTER reverse into move"};
        line(out,0,rows-2,w,help,CYAN,PANEL)?;
        queue!(out,ResetColor)?;
        return out.flush();
    }
    if let Some((pin,offset)) = &mut a.pinned_receipt {
        line(out,0,0,w,"  SIGNAL Y    /    PINNED MOVE RECEIPT",VIOLET,TOP)?;
        line(out,0,2,w,&format!("  {}",pin.label()),CYAN,ACTIVE)?;
        line(out,0,3,w,"  Stored with this pin. No new Lean check.",GOLD,BASE)?;
        let parts = wrap(&pin.machine,usize::from(w-4));
        let space = usize::from(rows-8);
        *offset = (*offset).min(parts.len().saturating_sub(space));
        line(out,0,5,w,&format!("  Receipt rows {}-{} of {}",*offset+1,(*offset+space).min(parts.len()),parts.len()),CYAN,PANEL)?;
        for (i,part) in parts.iter().skip(*offset).take(space).enumerate() {
            line(out,0,6+i as u16,w,&format!("  {part}"),INK,BASE)?;
        }
        let back = if a.pin_comparison.is_some() {"ESC comparison"} else {"ESC same pin"};
        line(out,0,rows-2,w,&format!("  UP/DOWN scroll   HOME start   END last row   {back}"),CYAN,PANEL)?;
        queue!(out,ResetColor)?;
        return out.flush();
    }
    if let Some([held,other]) = &a.pin_comparison {
        line(out,0,0,w,"  SIGNAL Y    /    COMPARE PINNED MOVES",VIOLET,TOP)?;
        line(out,0,2,w,"  Stored pin records only. No new Lean check.",GOLD,BASE)?;
        line(out,0,4,w,&format!("  LEFT  | First receipt  | {}",held.label()),CYAN,ACTIVE)?;
        line(out,0,6,w,&format!("  RIGHT | Second receipt | {}",other.label()),CYAN,ACTIVE)?;
        let same_endpoint = held.held==other.held;
        let same_move = (held.from,held.to)==(other.from,other.to);
        let same_route = held.width_route_id==other.width_route_id;
        line(out,0,8,w,if same_endpoint {"  Same held B"} else {"  Different held B"},INK,BASE)?;
        line(out,0,9,w,if same_move {"  Same numeric endpoints for the move"} else {"  Different numeric moves"},INK,BASE)?;
        line(out,0,10,w,if same_route {"  Same recorded width sequence"} else {"  Different recorded width sequences"},INK,BASE)?;
        let same_artifact = held.sha==other.sha;
        let edges = held.route.iter().zip(&other.route).take_while(|(a,b)|a==b).count();
        let dependency = if same_artifact {
            format!("  Shared labeled Lean prefix: {edges} edge(s) on the same recorded artifact")
        } else { "  Different recorded Lean artifacts; no checked overlap claimed".into() };
        line(out,0,12,w,&dependency,INK,BASE)?;
        line(out,0,rows-2,w,"  ESC return to the same bundle row",CYAN,PANEL)?;
        queue!(out,ResetColor)?;
        return out.flush();
    }
    if let Some(verdict) = &mut a.walkthrough_verdict {
        line(out,0,0,w,"  SIGNAL Y    /    WALKTHROUGH STARTER",VIOLET,TOP)?;
        let (title,color,footer) = if verdict.passed {
            ("  STARTER LEAN RECHECK | PASSED",CYAN,"  ENTER open checked bundle   ESC dismiss")
        } else {
            ("  STARTER RECHECK | GATED",GOLD,"  ENTER or ESC dismiss   UP/DOWN scroll")
        };
        line(out,0,2,w,title,color,ACTIVE)?;
        line(out,0,4,w,"  Historical report: not opened or rechecked.",GOLD,BASE)?;
        let lines = wrap(&verdict.detail,usize::from(w-4));
        let space = usize::from(rows-9);
        verdict.offset = verdict.offset.min(lines.len().saturating_sub(space));
        for (i,part) in lines.iter().skip(verdict.offset).take(space).enumerate() {
            line(out,0,6+i as u16,w,&format!("  {part}"),INK,BASE)?;
        }
        line(out,0,rows-2,w,footer,CYAN,PANEL)?;
        queue!(out,ResetColor)?;
        return out.flush();
    }
    if let Some(review) = &mut a.walkthrough_review {
        line(out,0,0,w,"  SIGNAL Y    /    WALKTHROUGH INPUTS",VIOLET,TOP)?;
        line(out,0,2,w,"  RECORDS MATCH | LEAN NOT RUN",GOLD,ACTIVE)?;
        let header = format!("Starter: {}\nReport: {}\n\n",
            review.bundle.file_name().unwrap_or_default().to_string_lossy(),
            Path::new(&review.report).file_name().unwrap_or_default().to_string_lossy());
        let lines = wrap(&(header+&review.details.join("\n")),usize::from(w-4));
        let space = usize::from(rows-8);
        review.offset = review.offset.min(lines.len().saturating_sub(space));
        for (i,part) in lines.iter().skip(review.offset).take(space).enumerate() {
            line(out,0,5+i as u16,w,&format!("  {part}"),INK,BASE)?;
        }
        line(out,0,rows-2,w,"  ENTER recheck starter in Lean   UP/DOWN scroll   ESC cancel",CYAN,PANEL)?;
        queue!(out,ResetColor)?;
        return out.flush();
    }
    if let Some(trace) = &mut a.reverse_trace {
        let run = &trace.run;
        let (value,width) = trace.current();
        let total = trace.steps().len();
        let from_layer = a.added_layers.is_some();
        let title = if from_layer {"  SIGNAL Y    /    TRACE BACKWARD FROM PINNED MOVE"} else {"  SIGNAL Y    /    TRACE BACKWARD FROM B"};
        line(out,0,0,w,title,VIOLET,TOP)?;
        line(out,0,2,w,&format!("  Held B={}  |  Retained A={}  |  {}",run.input.pin,run.input.source,run.route_id()),CYAN,PANEL)?;
        let progress = if from_layer {format!("{} of {total} earlier moves on route",trace.position)}
            else {format!("{} of {total} moves traced",total-trace.position)};
        line(out,0,4,w,&format!("  Current: {value} (width {width})  |  {progress}"),INK,ACTIVE)?;
        let forward = trace.back_step().map(|(i,m)|(i,m.from,m.to));
        if let (Some(browser),Some((index,from,to))) = (&mut trace.declaration,forward) {
            line(out,0,0,w,"  SIGNAL Y    /    LEAN DECLARATION",VIOLET,TOP)?;
            line(out,0,6,w,&format!("  Forward step {}: {from} -> {to} | Reading backward: {to} -> {from}",index+1),GOLD,BASE)?;
            if let Some((BundleFile::OpenReverseComparison,draft)) = &a.file_prompt {
                line(out,0,8,w,"  Saved report path (.txt) | Enter opens without rechecking; Esc cancels",CYAN,PANEL)?;
                line(out,0,10,w,&format!("  {draft}_"),INK,BASE)?;
                queue!(out,ResetColor)?;
                return out.flush();
            }
            if let Some(history) = &mut a.historical_comparison {
                line(out,0,0,w,"  SIGNAL Y    /    HISTORICAL COMPARISON",VIOLET,TOP)?;
                if let Some((side,edge,position)) = history.source {
                    if let Some(inputs) = &history.saved.inputs {
                        let label = if side==0 {"HELD"} else {"PASTED"};
                        line(out,0,0,w,"  SIGNAL Y    /    ORIGINAL RECEIPT IN THIS REPORT",VIOLET,TOP)?;
                        let from_declaration = history.opened.is_some();
                        if from_declaration {
                            if let Some(caption) = eventuality::archived_move_caption(&inputs[side]) {
                                line(out,0,7,w,&format!("  Receipt: {caption}"),CYAN,BASE)?;
                            }
                        }
                        let context = if from_declaration {"Declaration points to"} else {"Excerpt matched"};
                        line(out,0,8,w,&format!("  {label} | {context} checked edge {edge}. No new Lean check."),CYAN,ACTIVE)?;
                        let (checked,gate) = history.source_boundary(side);
                        let boundary = gate.map_or_else(||format!("  {checked} checked edge(s) in this receipt."),
                            |gate|format!("  {checked} checked edge(s). Edge {} gated; later edges were not checked.",gate.index));
                        line(out,0,9,w,&boundary,if gate.is_some() {GOLD} else {DIM},BASE)?;
                        let (lines,anchor,gate_anchor) = source_receipt_rows(&inputs[side],edge,checked,gate,usize::from(w-4));
                        let space = usize::from(rows-13);
                        // Keep either jump target at the top, even near the end of the receipt.
                        let bottom = anchor.max(gate_anchor.unwrap_or(0)).max(lines.len().saturating_sub(space));
                        let start = match position {
                            SourcePosition::Match => anchor,
                            SourcePosition::Gate => gate_anchor.unwrap_or(anchor),
                            SourcePosition::Row(offset) => offset.min(bottom),
                        };
                        history.source = Some((side,edge,SourcePosition::Row(start)));
                        for (i,(part,color)) in lines.iter().skip(start).take(space).enumerate() {
                            let bg = if *color==CYAN || *color==GOLD {ACTIVE} else {BASE};
                            line(out,0,10+i as u16,w,&format!("  {part}"),*color,bg)?;
                        }
                        let help = if gate_anchor.is_some() {
                            "  J match   G gate   HOME receipt start   UP/DOWN scroll   ESC comparison"
                        } else {"  HOME receipt start   J matched edge   UP/DOWN scroll   ESC comparison"};
                        let help = if from_declaration {help.replace("ESC comparison","ESC declaration")} else {help.to_owned()};
                        line(out,0,rows-2,w,&help,CYAN,PANEL)?;
                        queue!(out,ResetColor)?;
                        return out.flush();
                    }
                }
                if let Some((side,index,page)) = history.opened {
                    if let Some(decl) = history.highlighted(side,index) {
                        let caption = history.saved.inputs.as_ref().and_then(|inputs|
                            eventuality::archived_move_caption(&inputs[side]));
                        let side = if side==0 {"HELD"} else {"PASTED"};
                        line(out,0,0,w,"  SIGNAL Y    /    CHECKED ARCHIVED DECLARATION",VIOLET,TOP)?;
                        line(out,0,8,w,&format!("  {side} | Edge {index} [{}]",decl.incoming.as_deref().unwrap_or("")),CYAN,ACTIVE)?;
                        if let Some(caption) = caption {
                            line(out,0,9,w,&format!("  Receipt: {caption}"),CYAN,BASE)?;
                        }
                        let parts = wrap(&format!("{}\n\n{}",decl.name,decl.statement),usize::from(w-4));
                        let space = usize::from(rows-13);
                        let page = page.min(parts.len().saturating_sub(space));
                        if let Some(opened) = &mut history.opened { opened.2 = page; }
                        for (i,part) in parts.iter().skip(page).take(space).enumerate() {
                            line(out,0,10+i as u16,w,&format!("  {part}"),INK,BASE)?;
                        }
                        if a.fault || a.status.starts_with("Copied checked declaration") {
                            line(out,0,rows-3,w,&format!("  {}",a.status),if a.fault {RED} else {GREEN},BASE)?;
                        }
                        line(out,0,rows-2,w,"  R original receipt  C copy declaration + address  UP/DOWN scroll  ESC comparison",CYAN,PANEL)?;
                        queue!(out,ResetColor)?;
                        return out.flush();
                    }
                }
                line(out,0,8,w,"  SAVED REPORT NOT RECHECKED | Separate receipt checks below.",GOLD,ACTIVE)?;
                let (summary,focus) = history.focus();
                let targets = focus.as_ref().and_then(|f|f.index).map(|edge|[0,1].map(|side|
                    history.highlighted(side,edge).map(|decl|
                        format!("[{}] {}",decl.incoming.as_deref().unwrap_or(""),decl.name))
                )).unwrap_or_default();
                let opening = targets.each_ref().map(Option::is_some);
                let offset = &mut history.offset;
                let mut lines: Vec<(String,Option<String>,Color)> = Vec::new();
                let left_width = w/2;
                let right_width = w-left_width;
                if history.saved.inputs.is_some() {
                    line(out,0,9,w,&format!("  {summary}"),CYAN,BASE)?;
                    if let Some(focus) = focus {
                        let color = if focus.gated {GOLD} else {CYAN};
                        lines.push((focus.title,None,color));
                        let label = |side: usize, receipt: &str, key: &str| {
                            match (&targets[side],a.pending.is_none(),focus.index) {
                                (Some(target),true,Some(edge)) if focus.shared_edge =>
                                    format!("{receipt} | {key} opens shared edge {edge}\n{}\n{target}",focus.sides[side]),
                                (Some(target),true,Some(edge)) => format!("{receipt} | {key} opens edge {edge}\n{target}"),
                                (None,true,Some(_)) => format!("{receipt} | No declaration to open\n{}",focus.sides[side]),
                                _ => format!("{receipt} | {}",focus.sides[side]),
                            }
                        };
                        let left = wrap(&label(0,"HELD","LEFT"),usize::from(left_width)-3);
                        let right = wrap(&label(1,"PASTED","RIGHT"),usize::from(right_width)-3);
                        for i in 0..left.len().max(right.len()) {
                            lines.push((left.get(i).cloned().unwrap_or_default(),
                                Some(right.get(i).cloned().unwrap_or_default()),color));
                        }
                        lines.push((String::new(),None,DIM));
                    }
                    let column = |i: usize,label: &str,width| {
                        let value = match &history.checks[i] {
                            None => "Not checked in this view.".into(),
                            Some(Ok(checked)) => checked.clone(),
                            Some(Err(err)) => format!("GATED: {err}"),
                        };
                        wrap(&format!("{label}\n{value}"),usize::from(width)-3)
                    };
                    let left = column(0,"ARCHIVED HELD INPUT",left_width);
                    let right = column(1,"ARCHIVED PASTED INPUT",right_width);
                    for i in 0..left.len().max(right.len()) {
                        lines.push((left.get(i).cloned().unwrap_or_default(),Some(right.get(i).cloned().unwrap_or_default()),INK));
                    }
                    lines.push((String::new(),None,DIM));
                    lines.push(("SAVED REPORT (HISTORICAL)".into(),None,DIM));
                }
                lines.extend(wrap(&history.saved.report,usize::from(w-4)).into_iter().map(|part|(part,None,DIM)));
                let space = usize::from(rows-13);
                *offset = (*offset).min(lines.len().saturating_sub(space));
                for (i,(left,right,color)) in lines.iter().skip(*offset).take(space).enumerate() {
                    let y = 10+i as u16;
                    if let Some(right) = right {
                        line(out,0,y,left_width,&format!("  {left}"),*color,PANEL)?;
                        line(out,left_width,y,right_width,&format!("  {right}"),*color,BASE)?;
                    } else {
                        let bg = if *color==DIM {BASE} else {ACTIVE};
                        line(out,0,y,w,&format!("  {left}"),*color,bg)?;
                    }
                }
                if history.saved.inputs.is_some() && a.pending.is_none() {
                    line(out,0,rows-3,w,"  H recheck held receipt in Lean   P recheck pasted receipt in Lean",CYAN,ACTIVE)?;
                }
                let help = if a.pending.is_some() {a.status.as_str()}
                    else if a.fault && (a.status.starts_with("No checked declaration") || a.status.starts_with("Excerpt lookup gated:")) {a.status.as_str()}
                    else if opening==[true,true] {"  LEFT/RIGHT declarations   V trace excerpt   ESC return"}
                    else if opening[0] {"  LEFT held declaration   V trace excerpt   ESC return"}
                    else if opening[1] {"  RIGHT pasted declaration   V trace excerpt   ESC return"}
                    else if history.saved.inputs.is_some() {"  V trace excerpt   UP/DOWN scroll   ESC return"}
                    else {"  No attached inputs   UP/DOWN scroll   ESC return; use V with original receipt"};
                line(out,0,rows-2,w,help,CYAN,PANEL)?;
                queue!(out,ResetColor)?;
                return out.flush();
            }
            if let Some((verdict,offset,comparison)) = &mut a.path_verdict {
                let mismatch = verdict.as_ref().err().and_then(eventuality::PathMismatch::from_error);
                if let (Some((index,page)),Some(edge)) = (&mut a.prefix_cursor,mismatch) {
                    let decl = &edge.prefix[*index];
                    line(out,0,0,w,"  SIGNAL Y    /    MATCHED LEAN PREFIX",VIOLET,TOP)?;
                    line(out,0,8,w,&format!("  Declaration {} of {} in the pasted path; edge {} remains gated.",
                        *index+1,edge.prefix.len(),edge.index),GOLD,BASE)?;
                    let kind = decl.incoming.as_deref().unwrap_or("step theorem");
                    let detail = format!("[{kind}] {}\n\n{}",decl.name,decl.statement);
                    let lines = wrap(&detail,usize::from(w-4));
                    let space = usize::from(rows-13);
                    *page = (*page).min(lines.len().saturating_sub(space));
                    for (i,part) in lines.iter().skip(*page).take(space).enumerate() {
                        line(out,0,10+i as u16,w,&format!("  {part}"),INK,BASE)?;
                    }
                    line(out,0,rows-2,w,"  LEFT/RIGHT matched declaration   UP/DOWN scroll   ESC verdict",CYAN,PANEL)?;
                    queue!(out,ResetColor)?;
                    return out.flush();
                }
                line(out,0,0,w,"  SIGNAL Y    /    PASTED LEAN RECEIPT",VIOLET,TOP)?;
                line(out,0,8,w,"  Your reverse step is held above; this verdict is for the pasted receipt.",DIM,BASE)?;
                let mut lines: Vec<(String,Color,Color)> = match verdict.as_ref() {
                    Ok(message) => wrap(message,usize::from(w-4)).into_iter().map(|s|(s,GREEN,BASE)).collect(),
                    Err(err) => match mismatch {
                        Some(edge) => [
                            (format!("GATED: FIRST MISMATCH AT EDGE {}",edge.index),RED,ACTIVE),
                            (format!("{} earlier edge(s) matched; later edges were not checked.",edge.index-1),DIM,BASE),
                            (format!("From: {}",edge.from),INK,BASE),
                            (format!("Pasted: [{}] {}",edge.kind,edge.to),GOLD,BASE),
                            (format!("Lean: {}",edge.reason),CYAN,BASE),
                        ].into_iter().flat_map(|(label,color,bg)|wrap(&label,usize::from(w-4)).into_iter()
                            .map(move |part|(part,color,bg))).collect(),
                        None => wrap(&format!("GATED: {err}"),usize::from(w-4)).into_iter().map(|s|(s,GOLD,BASE)).collect(),
                    },
                };
                if let Some(comparison) = comparison {
                    let at = usize::from(!lines.is_empty());
                    lines.splice(at..at, wrap(&comparison.summary,usize::from(w-4))
                        .into_iter().map(|part|(part,CYAN,BASE)));
                }
                let space = usize::from(rows-13);
                *offset = (*offset).min(lines.len().saturating_sub(space));
                for (i,(part,color,bg)) in lines.iter().skip(*offset).take(space).enumerate() {
                    line(out,0,10+i as u16,w,&format!("  {part}"),*color,*bg)?;
                }
                let help = if mismatch.is_some_and(|edge|edge.prefix.len()>1) {
                    "  M matched links   UP/DOWN scroll   ESC return to the same reverse step"
                } else {"  UP/DOWN scroll   ESC return to the same path and reverse step"};
                if a.fault || a.status.starts_with("Saved signal-y-reverse-comparison-") {
                    line(out,0,9,w,&format!("  {}",a.status),if a.fault {RED} else {GREEN},BASE)?;
                }
                let help = if comparison.is_some() {format!("  O open saved   E save report   {}",help.trim_start())} else {format!("  O open saved   {}",help.trim_start())};
                line(out,0,rows-2,w,&help,CYAN,PANEL)?;
                queue!(out,ResetColor)?;
                return out.flush();
            }
            if browser.path_offset.is_some() {
                line(out,0,0,w,"  SIGNAL Y    /    LEAN DEPENDENCY PATH",VIOLET,TOP)?;
                let lines = browser.path_lines(usize::from(w));
                let space = usize::from(rows-13);
                let offset = browser.path_offset.as_mut().unwrap();
                *offset = (*offset).min(lines.len().saturating_sub(space));
                line(out,0,8,w,&format!("  {} declarations | Lines {}-{} of {}",browser.path.len(),*offset+1,(*offset+space).min(lines.len()),lines.len()),CYAN,PANEL)?;
                for (i,part) in lines.iter().skip(*offset).take(space).enumerate() {
                    line(out,0,9+i as u16,w,part,INK,BASE)?;
                }
                if a.pending.is_some() || a.fault || a.status.starts_with("Copied exact Lean path.") {
                    line(out,0,rows-3,w,&format!("  {}",a.status),if a.fault {GOLD} else {GREEN},BASE)?;
                } else if a.walkthrough_report.is_some() {
                    line(out,0,rows-3,w,"  NEXT: O opens the saved comparison without rechecking it",CYAN,ACTIVE)?;
                }
                line(out,0,rows-2,w,"  C copy   V check   O open saved   UP/DOWN scroll   TAB declaration   ESC trace",CYAN,PANEL)?;
                queue!(out,ResetColor)?;
                return out.flush();
            }
            let depth = browser.path.len()-1;
            let frame = browser.path.last_mut().unwrap();
            let node = &browser.view.nodes[&frame.name];
            line(out,0,7,w,&format!("  {}",frame.name),CYAN,PANEL)?;
            let provenance = frame.edge.as_deref().map_or("forward-step theorem",|edge|edge);
            line(out,0,8,w,&format!("  Depth {depth} | via {provenance} | {}",node.kind),DIM,BASE)?;
            let statement = wrap(&node.statement,usize::from(w-2));
            let space = usize::from(rows-18);
            frame.offset = frame.offset.min(statement.len().saturating_sub(space));
            for (i,part) in statement.iter().skip(frame.offset).take(space).enumerate() {
                line(out,0,9+i as u16,w,&format!("  {part}"),INK,BASE)?;
            }
            line(out,0,rows-9,w,&format!("  Lean references: {} | {} omitted by query",node.refs.len(),node.outside),CYAN,PANEL)?;
            let first = if node.refs.len() <= 3 {0} else {frame.selected.saturating_sub(1).min(node.refs.len()-3)};
            for (i,(kind,name)) in node.refs.iter().enumerate().skip(first).take(3) {
                let chosen = i==frame.selected;
                let lead = if chosen {">"} else {" "};
                line(out,0,rows-8+(i-first) as u16,w,&format!(" {lead} [{kind}] {name}"),INK,if chosen {ACTIVE} else {BASE})?;
            }
            line(out,0,rows-5,w,"  Lean declaration path for the forward step, not a proof of invertibility.",DIM,BASE)?;
            if a.fault {
                line(out,0,rows-4,w,&format!("  {}",a.status),GOLD,PANEL)?;
            }
            line(out,0,rows-3,w,"  NEXT: Tab shows the path from the step theorem to this declaration",CYAN,ACTIVE)?;
            line(out,0,rows-2,w,"  UP/DOWN select  ENTER follow  BKSP parent  PGUP/DN text  ESC trace",CYAN,PANEL)?;
            queue!(out,ResetColor)?;
            return out.flush();
        }
        if let Some((_,step)) = trace.back_step() {
            line(out,0,7,w,&format!("  Next backward: {} -> {} (width {} -> {})",step.to,step.from,step.to_width,step.from_width),GOLD,BASE)?;
        } else {
            line(out,0,7,w,&format!("  Reached retained witness A={}. No earlier move in this route.",run.input.source),GREEN,BASE)?;
        }
        line(out,0,10,w,"  This reads the selected checked history in reverse. It does not invert a projection.",DIM,BASE)?;
        if let Some((BundleFile::RecheckNested,draft)) = &a.file_prompt {
            line(out,0,12,w,&format!("  Word or missing: {draft}_ | ENTER checks the pair; ESC cancels"),CYAN,ACTIVE)?;
            queue!(out,ResetColor)?;
            return out.flush();
        }
        if let Some((BundleFile::RecheckReverseCandidate,draft)) = &a.file_prompt {
            line(out,0,12,w,&format!("  Candidate word: {draft}_ | ENTER checks this move only; ESC cancels"),CYAN,ACTIVE)?;
            queue!(out,ResetColor)?;
            return out.flush();
        }
        if forward.is_some_and(|(i,_,_)|i>0) {
            line(out,0,12,w,"  X recheck source   N check two-move flat   G withhold this witness",CYAN,PANEL)?;
        } else if forward.is_some() {
            line(out,0,12,w,"  X recheck candidate source   G withhold this witness",CYAN,PANEL)?;
        }
        if a.pending.is_some() || a.fault || a.status.starts_with("PROVED: Retained") || a.status.starts_with("PROVED: Nested") {
            line(out,0,rows-4,w,&format!("  {}",a.status),if a.fault {GOLD} else {CYAN},PANEL)?;
        }
        if let Some((index,from,to)) = forward.filter(|_|a.pending.is_none()) {
            line(out,0,rows-3,w,&format!("  NEXT: K opens Lean for forward step {}: {from} -> {to}",index+1),CYAN,ACTIVE)?;
        }
        let back = if a.repo_layers.is_some() {"ESC repo container"} else if a.added_layers.is_some() {"ESC flats"} else {"ESC bundle"};
        line(out,0,rows-2,w,&format!("  LEFT/ENTER back   RIGHT toward B   HOME B   {back}"),CYAN,PANEL)?;
        queue!(out,ResetColor)?;
        return out.flush();
    }
    if let Some((action @ (BundleFile::CompareEventualities | BundleFile::OpenEventuality | BundleFile::OpenStep),draft)) = &a.file_prompt {
        let comparing = matches!(action,BundleFile::CompareEventualities);
        let step = matches!(action,BundleFile::OpenStep);
        line(out,0,0,w,if comparing {"  SIGNAL Y    /    COMPARE EVENTUALITY ROUTES"} else if step {"  SIGNAL Y    /    RECHECK PORTABLE STEP"} else {"  SIGNAL Y    /    REOPEN EVENTUALITY"},VIOLET,TOP)?;
        line(out,0,3,w,if comparing {"  Enter two TXT receipt filenames or local paths: left.txt | right.txt"} else if step {"  Enter a step receipt name or local HTML file path."} else {"  Enter the TXT receipt filename or local path."},CYAN,PANEL)?;
        line(out,0,5,w,"  Lean reruns the saved inputs. The original receipts are not rewritten.",INK,BASE)?;
        for (i,r) in wrap(&format!("  > {draft}_"),w as usize).into_iter().take(10).enumerate() {
            line(out,0,8+i as u16,w,&r,INK,ACTIVE)?;
        }
        line(out,0,rows-2,w,"  ENTER  recheck in Lean     ESC  cancel",CYAN,PANEL)?;
        queue!(out,ResetColor)?;
        return out.flush();
    }
    if let Some((BundleFile::RunEventuality, draft)) = &a.file_prompt {
        line(out,0,0,w,"  SIGNAL Y    /    EVENTUALITY INTAKE",VIOLET,TOP)?;
        line(out,0,2,w,"  01  HOLD THE RESULT      ENTER B FIRST",CYAN,PANEL)?;
        line(out,0,3,w,"  02  RETAIN THE SOURCE    ENTER WITNESS A",BLUE,PANEL)?;
        line(out,0,4,w,"  03  BOUND THE RUN        MAX STEPS AND STARTING WIDTH",VIOLET,PANEL)?;
        line(out,0,7,w,"  B   A   [max steps]   [starting trits]   |   [optional original words]",INK,BASE)?;
        line(out,0,8,w,"  Example: 1 202 3 5   (defaults: 2 steps, 3 trits)",DIM,BASE)?;
        for (i,r) in wrap(&format!("  > {draft}_"),w as usize).into_iter().take(6).enumerate() {
            line(out,0,10+i as u16,w,&r,INK,ACTIVE)?;
        }
        line(out,0,17,w,"  Original words are kept for context, not translated or proven automatically.",GOLD,BASE)?;
        line(out,0,rows-2,w,"  ENTER  run Lean     ESC  leave intake",CYAN,PANEL)?;
        queue!(out,ResetColor)?;
        return out.flush();
    }
    if let Some((proof,(pair, side))) = a.step_proof.as_ref().filter(|_|!a.step_bundle_open).zip(a.eventual_pair.as_ref().zip(a.eventual_side)) {
        let run = &pair.runs[side];
        if let eventuality::Outcome::Reached(steps) = &run.outcome {
            let step = &steps[proof.step];
            let name = proof.path.last().unwrap();
            let node = &proof.view.nodes[name];
            line(out,0,0,w,"  SIGNAL Y    /    PINNED STEP PROOF",VIOLET,TOP)?;
            line(out,0,2,w,&format!("  B={} HELD   /   {} ROUTE A={}   /   STEP {}: {} -> {}",
                run.input.pin,if side==0 {"LEFT"} else {"RIGHT"},run.input.source,proof.step+1,step.from,step.to),CYAN,PANEL)?;
            line(out,0,3,w,&format!("  OTHER WITNESS A={} RETAINED   /   BUILD SHA {}...",pair.runs[1-side].input.source,&run.sha[..12]),INK,BASE)?;
            line(out,0,5,w,&format!("  STEP DECLARATION  {}",proof.view.root),VIOLET,PANEL)?;
            line(out,0,6,w,&format!("  AT  {}   /   BACKWARD DEPTH {}",name,proof.path.len()-1),CYAN,BASE)?;
            let refs = node.refs.as_slice();
            let page = rows.saturating_sub(13) as usize;
            let start = proof.selected.saturating_sub(page.saturating_sub(1));
            for (i,(kind,name)) in refs.iter().enumerate().skip(start).take(page) {
                let active = i == proof.selected;
                line(out,0,9+(i-start) as u16,w,&format!("  {} [{kind}] {name}",if active {">"} else {" "}),if active {INK} else {DIM},if active {ACTIVE} else {BASE})?;
            }
            if refs.is_empty() { line(out,0,9,w,"  No more in-scope dependencies in this bounded view.",DIM,BASE)?; }
            if let Some((BundleFile::ExportStep,name)) = &a.file_prompt {
                line(out,0,rows-4,w,&format!("  Export receipt: {name}_  (Enter saves; Esc cancels)"),INK,ACTIVE)?;
            } else {
                line(out,0,rows-4,w,&format!("  {}",a.status),if a.fault {GOLD} else {CYAN},PANEL)?;
            }
            line(out,0,rows-3,w,"  Checked move above; declaration references below are not a new numeric proof.",DIM,BASE)?;
            line(out,0,rows-2,w,if a.bundle_anchor.is_some() {
                "  z witness route   1/2 switch witness   b return to the bundle row   e export"
            } else {"  Up/Down select   Enter follow   p add to bundle   b bundle   e export   z back"},CYAN,PANEL)?;
            queue!(out,ResetColor)?;
            return out.flush();
        }
    }
    if let Some(pair) = a.eventual_pair.as_ref().filter(|_|a.eventual_side.is_none() && !a.step_bundle_open) {
        let [left,_] = &pair.runs;
        line(out,0,0,w,"  SIGNAL Y    /    EVENTUALITY ROUTE COMPARISON",VIOLET,TOP)?;
        line(out,0,2,w,&format!("  HELD B={}   /   SAME ARTIFACT SHA {}...",left.input.pin,&left.sha[..12]),CYAN,PANEL)?;
        line(out,0,4,w,&format!("  {}",pair.summary()),INK,BASE)?;
        for (i,run) in pair.runs.iter().enumerate() {
            let y = 6+i as u16*5;
            let input = run.input;
            let side = if i==0 {"LEFT"} else {"RIGHT"};
            line(out,0,y,w,&format!("  {side}    A={} retained   /   {} trits   /   {}-step budget",input.source,input.width,input.budget),if i==0 {VIOLET} else {BLUE},CARD)?;
            let (result,color) = match &run.outcome {
                eventuality::Outcome::Reached(steps) => {
                    let chain = std::iter::once(input.source).chain(steps.iter().map(|s|s.to)).map(|n|n.to_string()).collect::<Vec<_>>().join(" -> ");
                    (format!("  REACHED  {chain}"),GREEN)
                }
                eventuality::Outcome::Gated { projected } => (format!("  GATED  Witness projects to {projected}; no steps taken."),GOLD),
            };
            for (j,text) in wrap(&result,w as usize).into_iter().take(2).enumerate() {
                line(out,0,y+1+j as u16,w,&text,color,BASE)?;
            }
            if let Some(name) = run.receipt.file_name().and_then(|s|s.to_str()) {
                line(out,0,y+3,w,&format!("  {name}"),DIM,BASE)?;
            }
        }
        if a.fault {
            line(out,0,rows-4,w,&format!("  {}",a.status),GOLD,PANEL)?;
        } else {
            line(out,0,rows-4,w,"  Matching endpoints do not identify a witness.",CYAN,PANEL)?;
        }
        line(out,0,rows-2,w,if a.bundle_anchor.is_some() {
            "  1 enter left   2 enter right   b return to the bundle row   q quit"
        } else {"  1 enter left   2 enter right   X compare again   ESC leave   q quit"},CYAN,PANEL)?;
        queue!(out,ResetColor)?;
        return out.flush();
    }
    if let Some((BundleFile::CheckWitness,draft)) = &a.file_prompt {
        line(out,0,0,w,"  SIGNAL Y    /    FINITE WITNESS INTAKE",VIOLET,TOP)?;
        line(out,0,3,w,"  HOLD B, THEN DECIDE WHAT WAS REALLY RETAINED",CYAN,PANEL)?;
        line(out,0,5,w,"  B  none [max A]     |     B  high VALUE [max A]     |     B  parity VALUE [max A]",INK,BASE)?;
        line(out,0,7,w,"  B: 0-2. High: 0-2. Parity: 0 even, 1 odd. The default carrier is A=0-8.",DIM,BASE)?;
        line(out,0,8,w,"  Try: 1 high 1   /   1 parity 0   /   1 parity 1 3",DIM,BASE)?;
        line(out,0,9,w,"  Signed case: signed SOURCE PARENT CANDIDATE   Try: signed 81 0 0",CYAN,BASE)?;
        line(out,0,10,w,"  No witness: signed-parent PARENT   Try: signed-parent 0",CYAN,BASE)?;
        for (i,r) in wrap(&format!("  > {draft}_"),w as usize).into_iter().take(4).enumerate() {
            line(out,0,11+i as u16,w,&r,INK,ACTIVE)?;
        }
        line(out,0,16,w,"  Append | original words to keep a note separate from the Lean check.",GOLD,BASE)?;
        line(out,0,rows-2,w,"  ENTER  check all matches in Lean     ESC  leave intake",CYAN,PANEL)?;
        queue!(out,ResetColor)?;
        return out.flush();
    }
    if let Some((BundleFile::OpenWitnessReceipt, draft)) = &a.file_prompt {
        line(out,0,0,w,"  SIGNAL Y    /    RECHECK FINITE INTAKE",VIOLET,TOP)?;
        line(out,0,3,w,"  Enter a saved name or local .html, .syparent, .syouter or .syjoin path.",CYAN,PANEL)?;
        line(out,0,5,w,"  Saved inputs are read as text; reopening runs a fresh Lean check.",INK,BASE)?;
        for (i,r) in wrap(&format!("  > {draft}_"),w as usize).into_iter().take(6).enumerate() {
            line(out,0,8+i as u16,w,&r,INK,ACTIVE)?;
        }
        line(out,0,rows-2,w,"  ENTER  rerun Lean     ESC  cancel",CYAN,PANEL)?;
        queue!(out,ResetColor)?;
        return out.flush();
    }
    if let Some(pair) = &a.nested_outer_visible {
        line(out,0,5,w,"  OUTER-ONLY RECEIPT / LEAN RECHECK",CYAN,ACTIVE)?;
        line(out,0,7,w,&format!("  Observed: {} -> {} (width {} -> {})",pair.middle,pair.outer,pair.mid_width,pair.outer_width),CYAN,BASE)?;
        if let Some((BundleFile::AttachNestedInner,draft))=&a.file_prompt {
            line(out,0,9,w,"  Attach a separate checked route receipt (.txt). Only its first move can join here.",CYAN,BASE)?;
            for (i,row) in wrap(&format!("  > {draft}_"),w as usize).into_iter().take(5).enumerate() {
                line(out,0,11+i as u16,w,&row,INK,ACTIVE)?;
            }
            line(out,0,rows-2,w,"  ENTER rechecks both the inner receipt and join   ESC cancels",CYAN,PANEL)?;
        } else {
            if let Some(attached)=&a.nested_inner_attached {
                line(out,0,9,w,&format!("  PROVED: Nested finite flat {} -> {} -> {} (receipt lock B={}).",attached.source,pair.middle,pair.outer,attached.held),GREEN,BASE)?;
                line(out,0,11,w,&format!("  Separate inner receipt: {}",attached.receipt),DIM,BASE)?;
                line(out,0,12,w,"  This checks the supplied history, not a unique source for the outer receipt.",DIM,BASE)?;
            } else {
                line(out,0,9,w,"  GATED: Inner witness missing. No flat formed.",GOLD,BASE)?;
                line(out,0,11,w,"  The projection matches. It does not identify the original source.",DIM,BASE)?;
                if a.fault && !a.status.starts_with("Rechecked in Lean") {
                    line(out,0,13,w,&a.status,GOLD,BASE)?;
                }
            }
            if a.nested_inner_attached.is_some() && !a.status.is_empty() {
                line(out,0,14,w,&a.status,if a.fault {GOLD}else{CYAN},BASE)?;
            }
            let hint=if a.nested_inner_attached.is_some() {"  I attach   S save joined addresses   ESC return"}
                else {"  I attaches separate evidence   ESC returns without changing receipts or pins"};
            line(out,0,rows-2,w,hint,CYAN,PANEL)?;
        }
        queue!(out,ResetColor)?;
        return out.flush();
    }
    if let Some((signed_window::Display::ParentOnly(receipt),note)) = &a.signed_visible {
        line(out,0,0,w,"  SIGNAL Y    /    SIGNED PARENT ONLY",VIOLET,TOP)?;
        line(out,0,4,w,&format!("  Held signed parent B={}  |  width-4 word code {}",receipt.parent,receipt.parent_word),INK,PANEL)?;
        let [low,mid,high]=receipt.compatible;
        line(out,0,6,w,&format!("  Compatible with held parent: {low}, {mid}, {high}"),CYAN,PANEL)?;
        line(out,0,8,w,"  Retained source: none supplied",INK,BASE)?;
        line(out,0,10,w,"  GATED: No exact witness supplied. No flat formed.",GOLD,BASE)?;
        if let Some(note)=note {
            line(out,0,12,w,"  ORIGINAL WORDS / NOT CHECKED",VIOLET,PANEL)?;
            for (i,row) in wrap(note,w as usize).into_iter().take(rows.saturating_sub(17) as usize).enumerate() {
                line(out,0,13+i as u16,w,&row,INK,BASE)?;
            }
        }
        line(out,0,rows-3,w,&format!("  {}",a.status),if a.fault {GOLD} else {INK},PANEL)?;
        line(out,0,rows-2,w,"  S save   Y reopen   D new intake   ESC return",CYAN,PANEL)?;
        queue!(out,ResetColor)?;
        return out.flush();
    }
    if let Some((signed_window::Display::Witness(receipt),note)) = &a.signed_visible {
        let v=receipt.input;
        line(out,0,0,w,"  SIGNAL Y    /    SIGNED WITNESS WINDOW",VIOLET,TOP)?;
        line(out,0,2,w,&format!("  Retained integer A={}  |  width-5 word code {}",v.source,receipt.source_word),INK,PANEL)?;
        line(out,0,4,w,&format!("  Held signed parent B={}  |  width-4 word code {}",v.parent,receipt.parent_word),INK,PANEL)?;
        line(out,0,6,w,&format!("  Candidate integer {}  |  width-5 word code {}",v.candidate,receipt.candidate_word),INK,PANEL)?;
        line(out,0,8,w,&format!("  Candidate projects to signed parent {}",receipt.projected),INK,BASE)?;
        let verdict=if receipt.formed {"PROVED: Signed witness forms this finite flat."}
            else if v.source!=v.candidate {"GATED: Candidate is not the retained integer. No flat formed."}
            else {"GATED: Candidate projects to the wrong parent. No flat formed."};
        line(out,0,10,w,&format!("  {verdict}"),if receipt.formed {GREEN} else {GOLD},BASE)?;
        let [low,mid,high]=receipt.compatible;
        line(out,0,12,w,&format!("  Compatible with held parent: {low}, {mid}, {high}"),CYAN,PANEL)?;
        line(out,0,13,w,"  Compatibility alone is not exact membership.",INK,BASE)?;
        if let Some(note)=note {
            line(out,0,15,w,"  ORIGINAL WORDS / NOT CHECKED",VIOLET,PANEL)?;
            for (i,row) in wrap(note,w as usize).into_iter().take(rows.saturating_sub(20) as usize).enumerate() {
                line(out,0,16+i as u16,w,&row,INK,BASE)?;
            }
        }
        if a.pending.is_some() || a.fault {line(out,0,rows-3,w,&format!("  {}",a.status),GOLD,PANEL)?;}
        line(out,0,rows-2,w,"  D check another signed input   ESC return",CYAN,PANEL)?;
        queue!(out,ResetColor)?;
        return out.flush();
    }
    if let Some((receipt,note)) = a.witness_receipt.as_ref().filter(|_| a.witness_visible) {
        let inpt = receipt.input;
        let (ink,background) = match receipt.layer { Some(Some(_)) => (BASE,GREEN), Some(None) => (GOLD,CARD), None => (INK,PANEL) };
        let evidence = if inpt.mode=="none" {"none retained".into()} else {format!("{} = {}",inpt.mode,inpt.w)};
        line(out,0,0,w,"  SIGNAL Y    /    FINITE WITNESS INTAKE",VIOLET,TOP)?;
        line(out,0,2,w,&format!("  HELD B={}   /   WITNESS {evidence}   /   CARRIER A=0-{}",inpt.b,inpt.cap),INK,PANEL)?;
        line(out,0,4,w,&format!("  {}",receipt.label()),ink,background)?;
        let list = receipt.matches.iter().map(u8::to_string).collect::<Vec<_>>().join(", ");
        line(out,0,6,w,&format!("  Compatible sources: {}",if list.is_empty() {"(none)"} else {&list}),CYAN,BASE)?;
        let notice = match receipt.layer {
            Some(Some(source)) => format!("PROVED: Finite flat formed for A={source}, B={}.",inpt.b),
            Some(None) if inpt.mode == "none" => "GATED: No witness supplied. No flat formed.".into(),
            Some(None) if receipt.matches.is_empty() => "GATED: No compatible source. No flat formed.".into(),
            Some(None) => "GATED: Witness leaves multiple sources. No flat formed.".into(),
            None => "No flat verdict in this receipt.".into(),
        };
        line(out,0,7,w,&format!("  {notice}"),ink,background)?;
        line(out,0,9,w,&format!("  Lean checked the complete candidate list and verdict [{:.2}s]",receipt.elapsed.as_secs_f32()),GREEN,PANEL)?;
        for (i,proof) in [witness_intake::MATCHES,witness_intake::DISTINCT,witness_intake::CLASSIFY].iter().enumerate() {
            line(out,0,10+i as u16,w,&format!("  {proof}"),INK,BASE)?;
        }
        if let Some(note) = note {
            line(out,0,14,w,"  ORIGINAL WORDS / NOT CHECKED",VIOLET,PANEL)?;
            for (i,r) in wrap(note,w as usize).into_iter().take(rows.saturating_sub(18) as usize).enumerate() {
                line(out,0,15+i as u16,w,&r,INK,BASE)?;
            }
        }
        if let Some((BundleFile::ExportWitness,name)) = &a.file_prompt {
            line(out,0,rows-3,w,&format!("  Export finite intake receipt: {name}_  (Enter; Esc cancels)"),INK,ACTIVE)?;
        } else if a.pending.is_some() || a.fault || a.status.starts_with("Exported ") || a.status.starts_with("Rechecked in Lean:") {
            line(out,0,rows-3,w,&format!("  {}",a.status),if a.fault {RED} else {CYAN},PANEL)?;
        }
        line(out,0,rows-2,w,"  e export receipt     y recheck receipt     d new check     u eventuality     ESC return     q quit",CYAN,PANEL)?;
        queue!(out,ResetColor)?;
        return out.flush();
    }
    let left = w * 27 / 100;
    let mid = w * 40 / 100;
    let right = w - left - mid - 2;
    let mx = left + 1;
    let rx = mx + mid + 1;
    let end = rows - 4;
    line(out, 0, 0, w, "  \u{25c8} SIGNAL Y  /  PROOF OBSERVATORY", VIOLET, TOP)?;
    const STAMP: &str = "  LEAN 4  /  LOCAL  ";
    line(out, w - STAMP.len() as u16, 0, STAMP.len() as u16, STAMP, CYAN, TOP)?;
    let edge = "\u{2500}".repeat(w as usize);
    line(out, 0, 1, w, &edge, RULE, BASE)?;
    line(out, 2, 1, 26, " HOLD  /  TRACE  /  VERIFY ", DIM, BASE)?;
    for y in 4..end {
        line(out, left, y, 1, "\u{2502}", RULE, BASE)?;
        line(out, rx-1, y, 1, "\u{2502}", RULE, BASE)?;
    }
    let selected = a.view.as_ref().map(|v| v.root.as_str()).unwrap_or("(select a theorem)");
    let entered = a.eventual_pair.as_ref().filter(|_|!a.step_bundle_open).zip(a.eventual_side);
    let run = entered.map(|(pair,side)|&pair.runs[side]).or_else(||a.eventual_run.as_ref().filter(|_|a.run_visible));
    if let Some(r) = run {
        line(out, 0, 2, w, &format!("  EVENTUALITY PIN    B={} held throughout   /   first witness A={}",r.input.pin,r.input.source),INK,PANEL)?;
        if let Some((pair,side)) = entered {
            line(out,0,3,w,&format!("  {} ROUTE   /   OTHER WITNESS A={} RETAINED",
                if side == 0 {"LEFT"} else {"RIGHT"},pair.runs[1-side].input.source),VIOLET,BASE)?;
        }
    } else if let Some(pair) = &a.comparison {
        line(out, 0, 2, w, &format!("  COMPARISON PIN    B={} held for both",pair.runs[0].0.pin), INK, PANEL)?;
    } else if let Some(o) = a.orbit.as_ref().filter(|_| a.orbit_active) {
        line(out, 0, 2, w, &format!("  ORBIT PIN    B={} (one trit)   /   retained source A={} (two trits)",o.pin,o.source), INK, PANEL)?;
    } else { line(out, 0, 2, w, &format!("  RESULT PIN    {selected}"), INK, PANEL)?; }
    let left_title = if run.is_some() { "01  EVENTUALITY INTAKE" } else if a.comparison.is_some() { "01  SAVED CONTAINERS" } else { match &a.shelf {
        Shelf::Start => "01  STARTER PROOFS",
        Shelf::Modules => "01  LEAN MODULES",
        Shelf::Theorems(_) => "01  MODULE THEOREMS",
        Shelf::Bundle => "01  BUNDLE PINS",
        Shelf::Orbits => "01  RUN AN ORBIT",
        Shelf::Preimages => "01  REVERSE SOURCES",
    }};
    let center = if run.is_some() { "02  AUTOMATIC TRAVERSAL" } else if a.comparison.is_some() { "02  EXACT WITNESSES" } else if a.orbit_active { "02  REVERSE CONTAINER" } else { "02  REFERENT PINS" };
    let right_title = if run.is_some() { "03  LEAN STEP RECEIPTS" } else if a.comparison.is_some() && a.show_comparison_proofs { "03  COMPARISON PROOFS" }
        else if a.comparison.is_some() { "03  SHARED PROJECTION" } else if a.orbit_active { "03  ORBIT / LEAN RECEIPT" } else { "03  LEAN CHECKS" };
    for (index, (x, width, title)) in [(0,left,left_title),(mx,mid,center),(rx,right,right_title)].into_iter().enumerate() {
        let color = [VIOLET, CYAN, BLUE][index];
        let selected = index == a.focus;
        let text = format!("{} {title}", if selected { "\u{25b8}" } else { "\u{00b7}" });
        line(out, x, 4, width, &text, color, if selected { ACTIVE } else { PANEL })?;
    }
    let left_caption = if let Some(r) = run {
        match r.outcome { eventuality::Outcome::Reached(_) => "  PROVED  /  TARGET REACHED", eventuality::Outcome::Gated{..} => "  GATED  /  TARGET HELD" }.into()
    } else if a.comparison.is_some() { "1 / 2  enter an original orbit".into() } else if a.searching { format!("/{}_", a.filter) }
        else if !a.filter.is_empty() { format!("filter: {}", a.filter) }
        else if let Shelf::Theorems(m) = &a.shelf { m.clone() }
        else if matches!(a.shelf,Shelf::Orbits) { "Select B and a retained witness".into() }
        else { "t starters  m modules  o orbits".into() };
    let (intake_ink,intake_bg) = if let Some(r) = run {
        if matches!(r.outcome,eventuality::Outcome::Reached(_)) {(BASE,GREEN)} else {(GOLD,CARD)}
    } else {(GOLD,BASE)};
    line(out, 0, 5, left, &left_caption, intake_ink, intake_bg)?;
    let list = if let Some(r) = run {
        vec![(0,format!("B={}  held target",r.input.pin)),(1,format!("A={}  retained witness",r.input.source)),
            (2,format!("Width: {} trits",r.input.width)),(3,format!("Maximum steps: {}",r.input.budget))]
    } else if let Some(pair) = &a.comparison {
        pair.names.iter().enumerate().map(|(i,n)|(i,format!("{}  {}  {n}",i+1, if i==0 {"LEFT"} else {"RIGHT"}))).collect()
    } else { a.rows() };
    let space = (end.saturating_sub(8)) as usize;
    a.cursor[0] = a.cursor[0].min(list.len().saturating_sub(1));
    row_window(a.cursor[0], &mut a.offset[0], space);
    for (row, (_, label)) in list.iter().enumerate().skip(a.offset[0]).take(space) {
        let selected = a.cursor[0] == row;
        line(out, 0, 6 + (row-a.offset[0]) as u16, left, &format!("{} {}", if selected { ">" } else { " " }, label),
            if selected { INK } else { DIM }, if selected && a.focus == 0 { ACTIVE } else { BASE })?;
    }
    if run.is_some() {
        if let Some(note) = &a.run_note {
            line(out,0,11,left,"  ORIGINAL WORDS / NOT CHECKED",VIOLET,PANEL)?;
            for (i,row) in wrap(note,left as usize).into_iter().take(end.saturating_sub(13) as usize).enumerate() {
                line(out,0,12+i as u16,left,&row,INK,BASE)?;
            }
        }
        line(out,0,end-1,left,if entered.is_some() {"  z back to both routes"} else {"  u new run   Shift+U reopen"},CYAN,PANEL)?;
    } else { line(out, 0, end-1, left, &format!("  {} items", list.len()), DIM, PANEL)?; }
    if a.focus == 0 && a.comparison.is_none() && run.is_none() {
        if let Some((i, _)) = list.get(a.cursor[0]) {
            let exact = match &a.shelf {
                Shelf::Start => Some(CATALOG[*i].theorem.to_owned()),
                Shelf::Bundle => a.bundle_rows().into_iter().nth(*i).map(|row| match row {
                    BundleRow::Proof(name,_)=>name,
                    BundleRow::Move(pin)=>format!("{} | {}",pin.label(),pin.referent),
                }),
                Shelf::Orbits => orbit::cases().get(*i).map(|(source,pin)| format!("Run bounded orbit: pin B={pin}; retain A={source}")),
                Shelf::Preimages => a.orbit.as_ref().and_then(|o| o.candidates.get(*i).map(|n|format!("Inspect candidate A={n} under B={} (does not replace the witness)",o.pin))),
                _ => a.well.get(*i).cloned(),
            };
            if let Some(exact) = exact {
                line(out, 0, 3, w, &format!("  SELECTED      {exact}"), DIM, BASE)?;
            }
        }
    }

    if let Some(r) = run {
        match &r.outcome {
            eventuality::Outcome::Reached(steps) => {
                for (i,step) in steps.iter().enumerate() {
                    let active = entered.is_some() && a.eventual_step == i;
                    let text = format!("{}{:02}  {} -> {}  [{} -> {} trits]",if active {">"} else {" "},i+1,step.from,step.to,step.from_width,step.to_width);
                    line(out,mx,5+i as u16,mid,&text,if active {INK} else {CYAN},if active {ACTIVE} else if i%2==0 {CARD} else {BASE})?;
                }
                let y = 6 + steps.len() as u16;
                line(out,mx,y,mid,&format!("STOP  B={} reached",r.input.pin),GREEN,PANEL)?;
                line(out,mx,y+1,mid,"Exact / residue / affine: checked",GREEN,BASE)?;
                line(out,mx,y+2,mid,&format!("Route ID: {}",r.route_id()),DIM,BASE)?;
            }
            eventuality::Outcome::Gated{projected} => {
                line(out,mx,5,mid,"GATED AT THE RETAINED WITNESS",GOLD,CARD)?;
                line(out,mx,6,mid,&format!("Witness projects to {projected}, not B={}.",r.input.pin),INK,BASE)?;
                line(out,mx,8,mid,"No steps taken. No target substituted.",DIM,BASE)?;
                line(out,mx,10,mid,"u return to intake",CYAN,BASE)?;
            }
        }
    } else if let Some(pair) = &a.comparison {
        for (i,(run,focus)) in pair.runs.iter().enumerate() {
            let y = 5+i as u16*4;
            let side = if i==0 { "LEFT" } else { "RIGHT" };
            line(out,mx,y,mid,&format!("{side}   A={} retained",run.source),if i==0 {VIOLET} else {CYAN},CARD)?;
            line(out,mx,y+1,mid,if run.admitted { "Three lattices meet" } else { "Source excluded by Lean" },if run.admitted {GREEN} else {GOLD},BASE)?;
            let detail = focus.map_or_else(||"No inspected source saved".into(),|n|format!("Inspected A={n} (not a replacement)"));
            line(out,mx,y+2,mid,&detail,DIM,BASE)?;
        }
        line(out,mx,14,mid,if pair.same_witness() {"SAME EXACT WITNESS"} else {"DISTINCT EXACT WITNESSES"},INK,PANEL)?;
        line(out,mx,15,mid,"Neither archive was rewritten.",DIM,BASE)?;
    } else if let Some(o) = a.orbit.as_ref().filter(|_| a.orbit_active) {
        let badge = if o.admitted { "MEETS" } else { "EXCLUDED" };
        line(out,mx,5,mid,&format!("{badge} / B={} held fixed",o.pin),if o.admitted {GREEN} else {GOLD},BASE)?;
        line(out,mx,6,mid,&format!("Retained witness: A={}",o.source),INK,BASE)?;
        line(out,mx,7,mid,&format!("Possible sources: {}",o.candidates.iter().map(u8::to_string).collect::<Vec<_>>().join(", ")),CYAN,BASE)?;
        line(out,mx,8,mid,"v inspect reverse sources (keeps B fixed)",DIM,BASE)?;
        line(out,mx,10,mid,"  FOLLOW A LEAN PROOF",CYAN,PANEL)?;
        for (i,(label,_)) in orbit::PROOFS.iter().enumerate() {
            line(out,mx,11+i as u16,mid,label,INK,if a.focus == 1 && a.cursor[1] == i {ACTIVE} else {BASE})?;
        }
    } else if let Some(v) = &a.view {
        let n = a.route.last().unwrap();
        let node = &v.nodes[n];
        let hint = format!("{}  /  {}", node.kind, node.body);
        line(out, mx, 5, mid, n, CYAN, BASE)?;
        line(out, mx, 6, mid, &hint, DIM, BASE)?;
        let path = a.route.iter().map(|n| short(n)).collect::<Vec<_>>().join(" < ");
        line(out, mx, 7, mid, &path, GOLD, BASE)?;
        for (i, row) in wrap(&node.statement, mid as usize).into_iter().take(4).enumerate() {
            line(out, mx, 8 + i as u16, mid, &row, INK, BASE)?;
        }
        line(out, mx, 12, mid, &format!("  {} direct pins  /  {} outside view", node.refs.len(), node.outside), CYAN, PANEL)?;
        let space = (end.saturating_sub(13)) as usize;
        a.cursor[1] = a.cursor[1].min(node.refs.len().saturating_sub(1));
        row_window(a.cursor[1], &mut a.offset[1], space);
        if a.focus == 1 {
            if let Some((kind, exact)) = node.refs.get(a.cursor[1]) {
                line(out, 0, 3, w, &format!("  SELECTED      {exact}  [{kind}]"), DIM, BASE)?;
            }
        }
        for (i,(kind,to)) in node.refs.iter().enumerate().skip(a.offset[1]).take(space) {
            let selected = a.cursor[1] == i;
            let gated = !v.nodes.contains_key(to);
            let kind = match kind.as_str() { "body + type" => "both", "type only" => "type", _ => "body" };
            let label = format!("{} {:<4} {}{}", if selected { ">" } else { " " }, kind, short(to), if gated { " [gated]" } else { "" });
            line(out, mx, 13 + (i-a.offset[1]) as u16, mid, &label,
                if gated { GOLD } else { INK }, if selected && a.focus == 1 { ACTIVE } else { BASE })?;
        }
    } else {
        line(out, mx, 6, mid, "  No theorem pinned yet.", DIM, BASE)?;
    }

    let mut report: Vec<(String, Color)> = Vec::new();
    if let Some(node) = a.node() {
        report.extend(wrap(&format!("Focused module: {}", node.module), right as usize).into_iter().map(|s| (s, INK)));
    }
    if let Some(v) = &a.view {
        report.push((String::new(), DIM));
        report.push(("PINNED RESULT / AXIOMS".into(), CYAN));
        if v.axioms.is_empty() { report.push(("(none reported)".into(), DIM)); }
        report.extend(v.axioms.iter().cloned().map(|s| (s, DIM)));
    }
    if let Some(v) = &a.view {
        if v.axioms.iter().any(|n| !matches!(n.as_str(), "propext" | "Classical.choice" | "Quot.sound")) {
            report.push(("Nonstandard axioms on pin".into(), GOLD));
        }
    }
    report.push((String::new(), DIM));
    if let Some(r) = run {
        report.clear();
        report.push((format!("{} [{:.2}s]",if r.reopened {"FRESH LEAN RECHECK"} else {"LEAN CHECKED"},r.elapsed.as_secs_f32()),GREEN));
        report.push((format!("Build SHA-256 {}...", &r.sha[..12]),CYAN));
        if let Some(name) = r.receipt.file_name().and_then(|n|n.to_str()) {
            report.extend(wrap(&format!("Receipt: {name}"),right as usize).into_iter().map(|s|(s,DIM)));
        }
        let mut rows = vec![("Endpoint test",eventuality::END)];
        if matches!(r.outcome,eventuality::Outcome::Reached(_)) {
            rows.insert(0,("Same lock at every step",eventuality::STEP));
            rows.insert(1,("Keep the actual witness",eventuality::CARRY));
            rows.insert(2,("Projection preserves endpoint",eventuality::SAME));
        }
        for (label,name) in rows {
            report.push((String::new(),DIM));
            report.push((label.into(),CYAN));
            let (ns,decl) = name.rsplit_once('.').unwrap_or(("", name));
            report.extend(wrap(ns,right as usize).into_iter().map(|x|(x,DIM)));
            report.push((decl.into(),INK));
        }
    } else if let Some(pair) = &a.comparison {
        report.clear();
        report.push((format!("B={} stays fixed",pair.runs[0].0.pin),CYAN));
        let sources = pair.runs[0].0.candidates.iter().map(u8::to_string).collect::<Vec<_>>().join(", ");
        report.push((format!("Shared compatible sources: {sources}"),INK));
        report.push(("Compatibility is not identity.".into(),GOLD));
        report.push((String::new(),DIM));
        for (i,(run,_)) in pair.runs.iter().enumerate() {
            report.push((format!("{} Lean recheck [{:.2}s]", if i==0 {"Left"} else {"Right"},run.elapsed.as_secs_f32()),GREEN));
        }
        report.push(("1 / 2: enter either original orbit".into(),CYAN));
        report.push(("k: exact Lean proof receipts".into(),VIOLET));
        report.push(("e: export comparison receipt".into(),VIOLET));
        if a.show_comparison_proofs {
            report.clear();
            if let Some(receipt) = &pair.receipt {
                report.push((format!("LEAN CHECKED  [{:.2}s]",receipt.elapsed.as_secs_f32()),GREEN));
                let labels = ["Left: three lattice verdict","Right: three lattice verdict",
                    "Exact witness identity","Shared compatible source list"];
                for (label, decl) in labels.iter().zip(&receipt.declarations) {
                    report.push((String::new(),DIM));
                    report.push(((*label).into(),CYAN));
                    if decl.len() > right as usize {
                        if let Some((namespace,name)) = decl.rsplit_once('.') {
                            report.push((format!("{namespace}."),DIM));
                            report.push((format!("  {name}"),INK));
                        }
                    } else {
                        report.push((decl.clone(),INK));
                    }
                }
                report.push((String::new(),DIM));
                for row in wrap("Source: tools/proof-view/orbit_run.lean",right as usize) { report.push((row,DIM)); }
                report.push(("k: return to projection  e: export".into(),VIOLET));
            } else { report.push(("GATED: no comparison receipt".into(),GOLD)); }
        }
    } else if let Some(o) = a.orbit.as_ref().filter(|_| a.orbit_active) {
        report.clear();
        let word = if o.admitted { "MEMBER" } else { "NOT A MEMBER" };
        report.push((format!("KERNEL CHECK PASSED [{:.2}s]",o.elapsed.as_secs_f32()), GREEN));
        report.push((format!("Exact: {word}"),INK));
        report.push((format!("Residue: {word}"),INK));
        report.push((format!("Affine hull: {word}"),INK));
        report.push(("Held relation preserved".into(),CYAN));
        report.push((String::new(),DIM));
        report.push(("One case: two trits to one".into(),DIM));
        if let Some(n) = a.preimage {
            report.push((format!("REVERSE SOURCE A={n} -> B={}",o.pin),CYAN));
            report.push(("Compatible under projection".into(),INK));
            report.push((if n == o.source { "Exact retained witness".into() } else { "Not the retained witness".into() },GOLD));
            report.push((format!("Original witness stays A={}",o.source),DIM));
        } else {
            report.push(("Alternatives are not witnesses".into(),GOLD));
        }
        report.push(("Enter opens the selected proof".into(),INK));
        report.push(("i reopens this orbit container".into(),INK));
    } else if let Some(batch) = &a.last_batch {
        for (row,color) in batch.report() {
            report.extend(wrap(&row, right as usize).into_iter().map(|s| (s, color)));
        }
    } else if let Some(receipt) = a.receipts.last() {
        report.push((format!("{} / {}", if receipt.passed { "PASS" } else { "FAIL" }, receipt.mode.label()),
            if receipt.passed { GREEN } else { RED }));
        report.extend(wrap(&format!("{} [{:.2}s; exit {}]", receipt.module, receipt.elapsed.as_secs_f32(),
            receipt.exit.map_or_else(|| "unknown".into(), |c| c.to_string())), right as usize).into_iter().map(|s| (s, INK)));
        report.extend(wrap(&format!("From pin: {}", receipt.referent), right as usize).into_iter().map(|s| (s, DIM)));
        report.extend(wrap(&receipt.command, right as usize).into_iter().map(|s| (s, CYAN)));
        if receipt.output.is_empty() { report.push(("(no terminal output)".into(), DIM)); }
        for l in receipt.output.iter().take(250) {
            report.extend(wrap(l, right as usize).into_iter().map(|s| (s, INK)));
        }
        if receipt.output.len() > 250 { report.push(("(output truncated)".into(), GOLD)); }
    } else {
        report.extend([("No check run in this session.".into(), DIM), ("r  replay module".into(), INK),
            ("f  replay with its imports".into(), INK), ("c  recheck local source".into(), INK), ("g  check all bundle pins".into(), CYAN)]);
    }
    if matches!(a.shelf,Shelf::Bundle) {
        if let Some(pins) = a.view.as_ref().and_then(|v|a.step_pins.get(&v.root)) {
            let mut evidence = Vec::new();
            for split in eventuality::width_splits(pins) {
                evidence.extend(wrap(&split.heading(),right as usize).into_iter().map(|s|(s,GOLD)));
                evidence.extend(wrap(&split.detail(),right as usize).into_iter().map(|s|(s,INK)));
                if split.routes>2 {
                    evidence.push((format!("{} distinct width routes",split.routes),DIM));
                }
                let prefix = split.shared_prefix();
                if let Some((_,text)) = &prefix {
                    evidence.extend(wrap(&format!("Shared prefix: {text}"),right as usize).into_iter().map(|s|(s,INK)));
                } else {
                    evidence.push(("Shared prefix: no complete evidence".into(),DIM));
                }
                evidence.push(("CHECKED MOVES AT SPLIT".into(),CYAN));
                for source in split.sources {
                    let Some(movement) = source.checked_move() else { continue; };
                    let tag = source.id.strip_prefix("width-v1:").unwrap_or(source.id);
                    evidence.extend(wrap(&format!("w{tag}: {movement}"),right as usize)
                        .into_iter().map(|s|(s,INK)));
                    if let Some(rest) = source.return_to_held(prefix.as_ref().map_or(0,|(count,_)|*count)) {
                        evidence.extend(wrap(&format!("  To B={}: {rest}",split.held),right as usize)
                            .into_iter().map(|s|(s,DIM)));
                    }
                }
                evidence.push((String::new(),DIM));
            }
            evidence.push(("ATTACHED MOVE WITNESSES".into(),CYAN));
            for pin in pins.iter().filter(|p|Some(&p.referent)==a.route.last()) {
                evidence.extend(wrap(&pin.label(),right as usize).into_iter().map(|s|(s,INK)));
                evidence.push((format!("Other A={} | SHA {}...",pin.other,&pin.sha[..12]),DIM));
                evidence.push((format!("{} Lean edge(s)",pin.route.len()),DIM));
            }
            evidence.push((String::new(),DIM));
            evidence.append(&mut report);
            report = evidence;
        }
    }
    if !a.orbit_active && !a.run_visible && a.comparison.is_none() && a.eventual_side.is_none() {
        report.splice(0..0,[("ADDED FLATS".into(),CYAN),("A: open flat list".into(),INK),(String::new(),DIM)]);
    }
    if a.fault {
        let mut detail = vec![("GATE DETAILS".into(),RED)];
        detail.extend(wrap(&a.status,right as usize).into_iter().map(|s|(s,INK)));
        detail.push((String::new(),DIM));
        detail.append(&mut report);
        report = detail;
    }
    if a.catalog_open {
        let records=a.catalog_rows();
        let pos=a.catalog_selected.as_ref().and_then(|key|records.iter().position(|r|&r.key==key))
            .unwrap_or(a.catalog_row).min(records.len().saturating_sub(1));
        a.catalog_row=pos;
        a.catalog_selected=records.get(pos).map(|r|r.key.clone());
        let counts=records.iter().fold([0;3],|mut acc,r|{acc[r.group as usize]+=1;acc});
        report.clear();
        report.push((format!("RUNS  {} live / {} queue / {} past",counts[0],counts[1],counts[2]),CYAN));
        if let Some((first,second))=&a.catalog_compare {
            report.push(("COMPARE / Enter returns".into(),CYAN));
            for (label,key) in [("A",first),("B",second)] {
                if let Some(row)=records.iter().find(|row|&row.key==key) {
                    for part in wrap(&format!("{label}: {} / {}",row.state,row.title),right as usize) {
                        report.push((part,INK));
                    }
                    if let Some(summary)=row.detail.first() {report.push((summary.clone(),DIM));}
                    if let Some(claim)=row.claims.first() {
                        for part in wrap(&claim.name,right as usize) {report.push((part,DIM));}
                    }
                }
            }
        } else if a.catalog_detail {
            report.push(("Enter list | Up/Down scroll".into(),DIM));
            if let Some(row)=records.get(pos) {
                if let Some(rail)=&row.rail {report.push((rail.clone(),INK));}
                if let Some(scene)=row.checked_ascii {report.push((scene.into(),INK));}
            }
            let mut lines=Vec::new();
            if let Some(row)=records.get(pos) {
                lines.push((format!("{} | {}",row.state,row.title),GREEN));
                lines.extend(row.detail.iter().map(|v|(v.clone(),DIM)));
                for claim in &row.claims {
                    lines.push((claim.name.clone(),CYAN));
                    if let Some(statement)=&claim.statement {lines.push((statement.clone(),INK));}
                }
            }
            let wrapped:Vec<_>=lines.into_iter().flat_map(|(s,color)|wrap(&s,right as usize).into_iter().map(move |q|(q,color))).collect();
            let visible=(end.saturating_sub(7)) as usize;
            a.catalog_scroll=a.catalog_scroll.min(wrapped.len().saturating_sub(visible));
            report.extend(wrapped.into_iter().skip(a.catalog_scroll));
        } else {
            report.push((if a.catalog_compare_first.is_some() {"C: choose second run"} else {"Enter details | N new"}.into(),DIM));
            let mut used=0;
            if let Some(row)=records.get(pos) {
                if let Some(rail)=&row.rail {report.push((rail.clone(),INK));used+=1;}
                if let Some(scene)=row.checked_ascii {report.push((scene.into(),INK));used+=1;}
            }
            let slots=(end.saturating_sub(7+used)).max(1) as usize;
            let first=(pos+1).saturating_sub(slots);
            for (i,row) in records.iter().enumerate().skip(first).take(slots) {
                let state=if row.orbit {"\u{25cb}"}else{""};
                let marker=if a.catalog_compare_first.as_ref()==Some(&row.key) {"*"} else if i==pos {">"} else {" "};
                let label=if let Some(progress)=&row.progress {
                    format!("{marker}{} {progress} {}",if row.orbit {"Checking"}else{"Verified"},row.title)
                } else {format!("{marker}{} {} {}",state,if row.orbit {"Checking"} else {&row.state},row.title)};
                report.push((label,if row.orbit{CYAN}else if i==pos{INK}else{DIM}));
            }
            if let Some(e)=&a.runs_error {report.push((e.clone(),GOLD));}
        }
        a.offset[2]=0;
    } else if a.integrated_runs && !a.orbit_active && a.comparison.is_none() {
        report.insert(0,("F7: Live and saved runs".into(),CYAN));
    }
    let report_area = (end-5) as usize;
    a.offset[2] = a.offset[2].min(report.len().saturating_sub(report_area));
    for (i,(s,color)) in report.iter().skip(a.offset[2]).take(report_area).enumerate() {
        line(out, rx, 5 + i as u16, right, s, *color, BASE)?;
    }

    let result = if let Some((action, name)) = &a.file_prompt { format!("  {}: {name}_  (Enter; Esc cancels)", action.label()) }
        else if a.pending.is_some() { format!("  RUNNING   {}", a.status) } else { format!("  {}", a.status) };
    line(out, 0, end, w, &result, if a.fault { RED } else if a.pending.is_some() { GOLD } else { CYAN }, PANEL)?;
    if a.catalog_open {
        line(out,0,end+1,w,"  Up/Down select   Enter details   N new   U retry   C compare   F7 back",INK,BASE)?;
        line(out,0,end+2,w,if a.catalog_detail {
            "  Left/Right saved frames   1-3 set bookmark   Tab cycle"
        } else {"  Retry starts a fresh Lean check and keeps the old recording."},DIM,BASE)?;
    } else if entered.is_some() {
        line(out,0,end+1,w,if a.bundle_anchor.is_some() {
            "  Up/Down select step   Enter pin proof   z compare both   b return to bundle row"
        } else {"  Up/Down select step   Enter pin proof   PgUp/PgDn scroll receipts   z back"},INK,BASE)?;
        line(out,0,end+2,w,"  Read-only route detail. Both original receipts stay intact.",DIM,BASE)?;
    } else {
        let navigation = if matches!(a.shelf,Shelf::Bundle) {
            if a.marked_pin.is_some() {"  Up/Down select  Shift+M compare second MOVE (same pin clears)  / filter"}
            else {"  Tab pane  Up/Down select  Shift+M mark a MOVE to compare  / filter"}
        } else {"  Tab pane  Up/Down select  Enter follow  Backspace parent  Home result  / filter"};
        line(out,0,end+1,w,navigation,INK,BASE)?;
        if a.gate_report.is_some() {
            line(out,0,end+2,w,"  h export last bundle gate report   Shift+H plain text   l reopen",CYAN,BASE)?;
        } else if matches!(a.shelf,Shelf::Bundle) {
            let hint = if a.file_prompt.is_none() && a.pending.is_none() {a.walkthrough_bundle_hint()} else {None};
            let help = "  Enter MOVE  Shift+R trace  Shift+P receipt  s save  l reopen  g check";
            let hint = hint.map(|text|format!("{text}  |  Shift+P receipt"));
            line(out,0,end+2,w,hint.as_deref().unwrap_or(help),CYAN,BASE)?;
        } else if a.integrated_runs {
            line(out,0,end+2,w,"  F7 runs   Enter follow proof   y recheck   t starters   m modules   q quit",DIM,BASE)?;
        } else {
            line(out,0,end+2,w,"  d intake  y recheck  u run  U reopen  X compare  E step receipt  o orbit  v reverse  w/j save/recheck  x compare  k proofs  e export  1/2 enter  z back  t starters  m modules  r/f/c Lean  q quit",DIM,BASE)?;
        }
    }
    a.paint_flats(out,[(0,left),(mx,mid),(rx,right)],end)?; queue!(out, ResetColor)?;
    out.flush()
}

struct Restore;
impl Drop for Restore {
    fn drop(&mut self) {
        let _ = terminal::disable_raw_mode();
        let _ = execute!(io::stdout(), ResetColor, Show, LeaveAlternateScreen);
    }
}

fn recheck_receipt_text(text: &str) -> io::Result<String> {
    if text.len()>REVERSE_PATH_LIMIT {return Err(io::Error::other("Reverse path receipt is too large"));}
    eventuality::recheck_reverse_path(text)
}

pub(super) fn recheck_copied_path(chosen: &str) -> io::Result<String> {
    let input: Box<dyn Read> = if chosen=="-" { Box::new(io::stdin().lock()) } else {
        let path = Path::new(chosen);
        if !path.extension().and_then(|e|e.to_str()).is_some_and(|e|e.eq_ignore_ascii_case("txt"))
            || !std::fs::symlink_metadata(path)?.is_file() {
            return Err(io::Error::other("Expected a regular local .txt receipt or - for standard input"));
        }
        Box::new(std::fs::File::open(path)?)
    };
    let mut receipt = String::new();
    input.take(REVERSE_PATH_LIMIT as u64+1).read_to_string(&mut receipt)?;
    recheck_receipt_text(&receipt)
}

pub(super) fn run(target: &str) -> Result<(), Box<dyn std::error::Error>> {
    run_app(|app| {app.pin(target.into()); Ok(())})
}

pub(super) fn run_referent_balls() -> Result<(), Box<dyn std::error::Error>> {
    run_app(|app| { app.referent_ball.start(); Ok(()) })
}
pub(super) fn main_runs_smoke() -> Result<(),Box<dyn std::error::Error>> {
    let mut app=App::new();
    app.integrated_runs=true;
    let tmp=std::env::temp_dir().join(format!("SignalY-MainRuns-{}-{}",std::process::id(),
        std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH)?.as_millis()));
    app.runs=Some(chapter8_runs::Runs::open(tmp)?);
    app.open_runs();
    assert!(app.runs_open);
    assert!(app.key(K::Char('n'),KeyModifiers::NONE));
    assert!(app.key(K::Char('n'),KeyModifiers::NONE));
    let render=|a:&mut App|->Result<String,Box<dyn std::error::Error>>{
        let mut out=Vec::new(); paint(a,&mut out,105,25)?; Ok(String::from_utf8(out)?)
    };
    let frame=render(&mut app)?;
    assert!(frame.contains("Running 2  |  Queued 1  |  History 0"));
    assert_eq!(frame.matches("Orbiting now").count(),2);
    assert!(app.key(K::Esc,KeyModifiers::NONE) && !app.runs_open);
    let deadline=Instant::now()+Duration::from_secs(240);
    loop {
        app.runs.as_mut().unwrap().tick(Instant::now(),Duration::from_secs(120));
        app.open_runs();
        let frame=render(&mut app)?;
        app.key(K::Esc,KeyModifiers::NONE);
        if frame.contains("1 frames") && !frame.contains("Orbiting now") {break;}
        if Instant::now()>deadline {return Err("Expected live runs to record frames and clear their row badges".into());}
        thread::sleep(Duration::from_millis(100));
    }
    app.open_runs();
    let runs=app.runs.as_mut().unwrap();
    assert!(runs.click_row(3,25));
    assert!(render(&mut app)?.contains("[ LIVE ]"));
    app.key(K::Esc,KeyModifiers::NONE);
    assert!(app.runs_open && app.runs.as_ref().unwrap().at_list());
    app.key(K::Esc,KeyModifiers::NONE);
    assert!(!app.runs_open);
    println!("CHAPTER8_MAIN_RUNS_VERIFIED: same-window F7, two independent Orbiting rows, queued row quiet, click and return.");
    Ok(())
}

pub(super) fn catalog_smoke() -> Result<(),Box<dyn std::error::Error>> {
    let mut app=App::new();
    app.integrated_runs=true;
    let tmp=std::env::temp_dir().join(format!("SignalY-Catalog-{}-{}",std::process::id(),
        std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH)?.as_millis()));
    std::fs::create_dir_all(&tmp)?;
    let source="0000000000000000-1-000.sy-run";
    let previous=b"SIGNAL_Y_CHAPTER8_RUN_V1\nstarted\n";
    std::fs::write(tmp.join(source),previous)?;
    app.runs=Some(chapter8_runs::Runs::load(tmp.clone())?);
    assert!(app.key(K::Char('u'),KeyModifiers::NONE)==false || app.file_prompt.is_none());
    assert!(app.key(K::F(7),KeyModifiers::NONE) && app.catalog_open && !app.runs_open);
    assert!(app.key(K::Char('u'),KeyModifiers::NONE));
    assert!(!app.runs_open && app.catalog_open && app.file_prompt.is_none());
    assert_eq!(std::fs::read(tmp.join(source))?,previous);
    let new_key=app.catalog_selected.clone().expect("retry must select a new run");
    assert_ne!(new_key,source);
    assert_eq!(std::fs::read_to_string(tmp.join(&new_key).with_extension("retry-of"))?,source);
    app.catalog_selected=Some(source.into());
    assert!(app.key(K::Char('u'),KeyModifiers::NONE));
    assert_eq!(app.catalog_selected.as_ref(),Some(&new_key));
    assert!(app.key(K::Char('u'),KeyModifiers::NONE));
    assert_eq!(app.catalog_selected.as_ref(),Some(&new_key));
    assert_eq!(std::fs::read_dir(&tmp)?.filter_map(Result::ok).filter(|e|e.path().extension().and_then(|s|s.to_str())==Some("sy-run")).count(),2);
    let render=|a:&mut App|->Result<String,Box<dyn std::error::Error>>{
        let mut out=Vec::new(); paint(a,&mut out,128,28)?; Ok(String::from_utf8(out)?)
    };
    let before=render(&mut app)?;
    for heading in ["STARTER PROOFS","REFERENT PINS","LEAN CHECKS","RUNS  1 live","Checking 01/19 0f","[>..................]"] {
        assert!(before.contains(heading),"missing {heading}");
    }
    app.key(K::Enter,KeyModifiers::NONE);
    let current=render(&mut app)?;
    assert!(current.contains("endpoint_rows") && current.contains("A 0 = 0"));
    app.key(K::Enter,KeyModifiers::NONE);
    app.key(K::Char('c'),KeyModifiers::NONE);
    app.key(K::Down,KeyModifiers::NONE);
    app.key(K::Char('c'),KeyModifiers::NONE);
    let compare=render(&mut app)?;
    assert!(compare.contains("COMPARE / Enter returns") && compare.contains("B: UNFINISHED") && !app.runs_open);
    app.key(K::Enter,KeyModifiers::NONE);
    println!("CHAPTER8_THREE_PANE_CATALOG: {} historical eventuality receipts; live rows and exact declarations in pane 03.",app.catalog_saved.len());
    let deadline=Instant::now()+Duration::from_secs(150);
    loop {
        let now=Instant::now();
        let runs=app.runs.as_mut().unwrap();
        runs.tick(now,Duration::from_secs(180));
        let rows=runs.catalog_rows();
        if let Some(row)=rows.first().filter(|r|!r.orbit) {
            assert_ne!(row.state,"STOPPED","retry failed: {:?}",row.detail);
            assert!(row.detail.iter().any(|d|d.starts_with("Fresh retry of ")));
            assert!(row.detail.iter().any(|d|d.starts_with("1 recorded frames")));
            assert_eq!(row.rail.as_deref(),Some("[=..................]"));
            assert!(row.checked_ascii.is_some_and(|v|v.contains("r=+2")));
            break;
        }
        if now>=deadline {return Err("Live run did not return".into());}
        thread::sleep(Duration::from_millis(80));
    }
    Ok(())
}

pub(super) fn run_chapter8() -> Result<(), Box<dyn std::error::Error>> {
    run_app(|app| {app.show_catalog(false); Ok(()) })
}

pub(super) fn run_repo_container(manifest: &str) -> Result<(), Box<dyn std::error::Error>> {
    run_app(|app|app.start_repo_container(manifest))
}

fn run_app(start: impl FnOnce(&mut App) -> Result<(),String>) -> Result<(), Box<dyn std::error::Error>> {
    if !io::stdin().is_terminal() || !io::stdout().is_terminal() {
        return Err("The viewer needs an interactive terminal. Use --catalog or --once when redirecting output.".into());
    }
    let mut a = App::new();
    a.integrated_runs=true;
    start(&mut a)?;
    terminal::enable_raw_mode()?;
    let _restore = Restore;
    let mut out = io::stdout();
    execute!(out, EnterAlternateScreen, Hide)?;
    let mut redraw = true;
    let mut next_frame = Vec::new();
    let mut last_frame = Vec::new();
    loop {
        if a.referent_ball.pending.is_some() {
            a.referent_ball.poll();
            if a.referent_ball.pending.is_none() { redraw = true; }
}
        if let Some(r)=&mut a.runs {
            let now=Instant::now();
            let changed=r.tick(now,chapter8_runs::DWELL);
            redraw |= (a.runs_open || a.catalog_open || a.flats.panes.iter().any(|s|!s.is_empty())) && changed;
        }
        if a.catalog_open {
            let now=Instant::now();
            redraw |= a.refresh_catalog(now,false);
        }
        if let Some(rx) = &a.pending {
            match rx.try_recv() {
                Ok(result) => {
                    if !matches!(&result, Ok(Reply::Progress(_))) { a.pending = None; a.cancellation = None; }
                    a.accept(result);
                    redraw = true;
                }
                Err(mpsc::TryRecvError::Disconnected) => { a.pending = None; a.cancellation = None; a.accept(Err("Lean worker ended without a result.".into())); redraw = true; }
                Err(mpsc::TryRecvError::Empty) => {}
            }
        }
        if redraw {
            let (w,h) = terminal::size()?;
            next_frame.clear();
            queue!(next_frame, BeginSynchronizedUpdate)?;
            paint(&mut a, &mut next_frame, w, h)?;
            queue!(next_frame, EndSynchronizedUpdate)?;
            if next_frame != last_frame {
                let mut terminal = out.lock();
                terminal.write_all(&next_frame)?;
                terminal.flush()?;
                std::mem::swap(&mut next_frame, &mut last_frame);
            }
            redraw = false;
        }
        if event::poll(Duration::from_millis(80))? {
            match event::read()? {
                Event::Resize(_,_) => { last_frame.clear(); redraw = true; },
                Event::Key(k) if k.kind != KeyEventKind::Release => {
                    if !a.key(k.code, k.modifiers) { break; }
                    redraw = true;
                }
                _ => {}
            }
        }
    }
    Ok(())
}

pub(super) fn preview(target: &str) -> Result<(), Box<dyn std::error::Error>> {
    let mut a = App::new();
    a.accept(Ok(Reply::Trace(Box::new(load_view(target)?))));
    paint(&mut a, &mut io::stdout(), 128, 32)?;
    Ok(())
}

pub(super) fn smoke(target: &str) -> Result<(), Box<dyn std::error::Error>> {
    let mut a = App::new();
    a.accept(Ok(Reply::Trace(Box::new(load_view(target)?))));
    let module = a.node().ok_or("no pinned theorem")?.module.clone();
    assert!(module_theorems(&module)?.iter().any(|t| Some(t) == a.route.last()));
    let chosen = a.node().unwrap().refs.iter().position(|(_, to)| a.view.as_ref().unwrap().nodes.contains_key(to))
        .ok_or("no reachable child pin")?;
    a.cursor[1] = chosen;
    a.key(K::Enter, KeyModifiers::NONE);
    assert_eq!(a.route.len(),2);
    a.key(K::Char('p'), KeyModifiers::NONE);
    a.key(K::Home, KeyModifiers::NONE);
    a.key(K::Char('b'), KeyModifiers::NONE);
    a.key(K::Enter, KeyModifiers::NONE);
    assert_eq!(a.route.len(),2);
    a.key(K::Home, KeyModifiers::NONE);
    for (key, mode) in [('r', "Module replay"), ('c', "Source recheck")] {
        a.key(K::Char(key), KeyModifiers::NONE);
        let result = a.pending.take().ok_or("check not launched")?.recv_timeout(Duration::from_secs(120))?;
        a.cancellation = None;
        a.accept(result);
        let receipt = a.receipts.last().ok_or("no check receipt")?;
        if !receipt.passed || receipt.mode.label() != mode {
            return Err(format!("{mode} did not pass: {:?}", receipt.output).into());
        }
        println!("PASS {mode} {} {:.2}s", receipt.module, receipt.elapsed.as_secs_f32());
    }
    let mut buf = Vec::new();
    paint(&mut a, &mut buf, 128, 32)?;
    let frame = String::from_utf8(buf)?;
    for needle in ["RESULT PIN", "REFERENT PINS", "LEAN CHECKS", "PASS / Source recheck", "BUNDLE PINS"] {
        assert!(frame.contains(needle), "missing panel: {needle}");
    }
    println!("PASS theorem list, exact route, bundle revisit and 128 x 32 GUI render");
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn reverse_declaration_respects_edge_kinds_and_query_bounds() {
        let view = View::parse(
            "SYV|ROOT|Start\nSYV|NODE|Start|theorem|yes|0|start\nSYV|NODE|Child|theorem|yes|0|child\nSYV|EDGE|Start|body|Missing\nSYV|EDGE|Start|type only|Child\nSYV|EDGE|Child|body|Start\nSYV|DONE|2",
            "Start",
        ).unwrap();
        let mut browser = ReverseDeclaration::new(Box::new(view));
        let root = &mut browser.path[0];
        root.selected = browser.view.nodes["Start"].refs.iter().position(|(_,name)|name=="Missing").unwrap();
        assert!(browser.follow().unwrap_err().contains("did not expand"));
        assert_eq!(browser.path.len(),1);
        browser.path[0].selected = browser.view.nodes["Start"].refs.iter().position(|(_,name)|name=="Child").unwrap();
        assert!(browser.follow().unwrap());
        assert_eq!(browser.path[1].edge.as_deref(),Some("type only"));
        assert_eq!(browser.path_lines(85),["  0. [step theorem] Start","  1. [type only] Child"]);
        assert_eq!(browser.path_lines(12).concat(),"  0. [step theorem] Start  1. [type only] Child");
        assert!(browser.follow().unwrap_err().contains("already on"));
        assert_eq!(browser.path.len(),2);
    }

    #[test]
    fn archived_highlight_opens_only_its_own_checked_declaration() {
        let drain = |app: &mut App| {
            let rx = app.pending.take().expect("clipboard lookup started");
            app.accept(rx.recv_timeout(Duration::from_secs(10)).unwrap());
        };
        let receipt = |kind,name| format!(
            "{}\nroute_id=width-v1:5-4-1\nheld_b=1\nretained_a=202\ninput_width=5\nbudget=2\nforward_step=2\nforward_move=40 -> 1\nforward_width=4 -> 1\nread_backward=1 -> 40\nlean_artifact_sha256={}\nroot={}\nedge=[{kind}] {name}\n{}\n",
            eventuality::REVERSE_PATH_SCHEMA,"a".repeat(64),eventuality::STEP,eventuality::REVERSE_PATH_SCOPE);
        let declaration = |name: &str, kind: Option<&str>| eventuality::PrefixDeclaration {
            name:name.into(),incoming:kind.map(str::to_owned),statement:format!("Statement for {name}"),
        };
        let mut app = App::new();
        app.historical_comparison = Some(HistoricalComparison {
            saved:export::SavedReverseComparison {report:"Kept unchanged".into(),
                inputs:Some([receipt("body","Demo.Held"),receipt("type only","Demo.Pasted")])},
            offset:4, checks:[Some(Ok("held".into())),Some(Ok("pasted".into()))],
            declarations:[
                vec![declaration(eventuality::STEP,None),declaration("Demo.Held",Some("body"))],
                vec![declaration(eventuality::STEP,None),declaration("Demo.Pasted",Some("type only"))],
            ],
            opened:None,source:None,
        });
        thread_local! { static EXCERPT: std::cell::RefCell<String> = const { std::cell::RefCell::new(String::new()) }; }
        app.path_clipboard = |text| {
            EXCERPT.with(|value| *value.borrow_mut() = text.into());
            Ok(())
        };
        app.key(K::Left,KeyModifiers::NONE);
        let history = app.historical_comparison.as_ref().unwrap();
        assert_eq!(history.opened,Some((0,1,0)));
        assert_eq!(history.highlighted(0,1).unwrap().name,"Demo.Held");
        app.key(K::Char('c'),KeyModifiers::NONE);
        let held = EXCERPT.with(|value| value.take());
        assert!(held.contains("Archived side: held") && held.contains("width-v1:5-4-1 | forward step 2: 40 -> 1"));
        assert!(held.contains(&format!("Edge 1: {} -[body]-> Demo.Held",eventuality::STEP)));
        assert!(held.contains("Statement for Demo.Held") && !held.contains("Demo.Pasted"));
        assert!(held.contains(&"a".repeat(64)) && !held.contains(eventuality::REVERSE_PATH_SCHEMA));
        assert_eq!(app.historical_comparison.as_ref().unwrap().opened,Some((0,1,0)));
        app.key(K::Esc,KeyModifiers::NONE);
        app.key(K::Right,KeyModifiers::NONE);
        let history = app.historical_comparison.as_ref().unwrap();
        assert_eq!(history.opened,Some((1,1,0)));
        assert_eq!(history.highlighted(1,1).unwrap().incoming.as_deref(),Some("type only"));
        app.key(K::Char('C'),KeyModifiers::SHIFT);
        let pasted = EXCERPT.with(|value| value.take());
        assert!(pasted.contains("Archived side: pasted") && pasted.contains("-[type only]-> Demo.Pasted"));
        assert!(pasted.contains("Statement for Demo.Pasted") && !pasted.contains("Demo.Held"));
        app.key(K::Esc,KeyModifiers::NONE);
        let windows_text = held.replace("\n","\r\n");
        app.path_paste = Arc::new(move || Ok(windows_text.clone()));
        app.key(K::Char('v'),KeyModifiers::NONE);
        drain(&mut app);
        let history = app.historical_comparison.as_ref().unwrap();
        assert_eq!(history.source,Some((0,1,SourcePosition::Match)));
        assert!(history.saved.inputs.as_ref().unwrap()[0].contains("edge=[body] Demo.Held"));
        app.key(K::Esc,KeyModifiers::NONE);
        let altered = pasted.replace("Statement for Demo.Pasted","Changed statement");
        app.path_paste = Arc::new(move || Ok(altered.clone()));
        app.key(K::Char('v'),KeyModifiers::NONE);
        drain(&mut app);
        assert!(app.status.contains("Excerpt differs"));
        let history = app.historical_comparison.as_mut().unwrap();
        assert!(history.source.is_none());
        assert!(history.opened.is_none() && history.offset==4);
        assert_eq!(history.saved.report,"Kept unchanged");
        history.checks[1] = Some(Err(io::Error::other(eventuality::PathMismatch {
            index:1,from:eventuality::STEP.into(),kind:"type only".into(),to:"Demo.Pasted".into(),
            reason:"reference absent".into(),prefix:vec![declaration(eventuality::STEP,None)],
        })));
        app.key(K::Right,KeyModifiers::NONE);
        assert!(app.historical_comparison.as_ref().unwrap().opened.is_none());
        app.key(K::Char('c'),KeyModifiers::NONE);
        assert!(EXCERPT.with(|value| value.borrow().is_empty()));
        assert!(app.step_pins.is_empty());
        app.path_paste = Arc::new(move || Ok(pasted.clone()));
        app.key(K::Char('v'),KeyModifiers::NONE);
        drain(&mut app);
        assert!(app.status.contains("not checked"));
        assert!(app.historical_comparison.as_ref().unwrap().source.is_none());
        app.key(K::Left,KeyModifiers::NONE);
        assert_eq!(app.historical_comparison.as_ref().unwrap().opened,Some((0,1,0)));
        assert!(app.pending.is_none() && app.reverse_trace.is_none());
    }


    #[test]
    #[ignore = "requires the project's pinned Lean toolchain and built imports"]
    fn registered_handoffs_windows_viewer() {
        use std::fs;
        let root = repo_root();
        let paths = ["proof-view-projection-boundary.tsv","proof-view-shared-parent.tsv","proof-view-recovery-fiber.tsv"];
        let canonical_root = root.canonicalize().unwrap();
        for (_, path, anchor) in PROOF_VIEW_LAYERS {
            repo_layer_witness(&canonical_root, path, anchor).expect("unresolved finite viewer pin");
        }
        let denied = env::temp_dir().join(format!("finite-scope-{}-{}.tsv", std::process::id(),
            std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos()));
        fs::write(&denied, format!("signal-y-repo-layers-v1\nresult=Out of scope\nmath={}\n", tracework_certificate::NAME)).unwrap();
        let rejection = RepoLayers::from_manifest(denied.to_str().unwrap(), None).err();
        fs::remove_file(denied).unwrap();
        assert_eq!(rejection.as_deref(), Some("Tracework certificates are outside this finite replay release."));
        assert!(registered_handoff::find("SignalY.RepositoryOriginShift.origin_shift").is_none());
        assert!(registered_handoff::find("SignalY.PositionalCarryLoopContract.accepted_loop_contract").is_none());
        assert!(registered_handoff::find("SignalY.BackwardAdditiveRecovery.recovery_spec").is_none());
        let results = [
            ("SignalY.ProjectionBoundary.projection_not_meet", None),
            ("SignalY.ProjectionBoundary.shared_parent", Some((2,1,0,0,3))),
            ("SignalY.RepositoryRecoveryCase.shared_parent_nonzero", Some((3,2,4,4,13))),
        ];
        for (name,(theorem,formation)) in paths.into_iter().zip(results) {
            let manifest = root.join(name);
            let mut app = App::new();
            app.focus = 2;
            let key = |app: &mut App,code| assert!(app.key(code,KeyModifiers::NONE));
            key(&mut app,K::Char('a'));
            key(&mut app,K::Char('o'));
            for c in manifest.to_str().unwrap().chars() { key(&mut app,K::Char(c)); }
            key(&mut app,K::Enter);
            let model = app.repo_layers.as_ref().expect(&app.status);
            assert!(model.gate().is_none(),"{:?}",model.witness);
            let count = model.sources.len();
            for _ in 0..count { key(&mut app,K::Enter); }
            key(&mut app,K::Enter);
            let rx = app.pending.take().expect(&app.status);
            let reply = rx.recv_timeout(Duration::from_secs(90)).unwrap();
            app.accept(reply);
            app.cancellation = None;
            let model = app.repo_layers.as_ref().unwrap();
            assert_eq!(model.registered_verdict.as_ref().expect(&app.status).handoff.theorem,theorem);
            let mut out = Vec::new();
            paint(&mut app,&mut out,110,34).unwrap();
            let rendered = String::from_utf8(out).unwrap();
            assert!(rendered.contains("PROVED: Exact Lean declaration") && rendered.contains(theorem));
            let original_pins = app.repo_layers.as_ref().unwrap().witness.clone();
            key(&mut app,K::Char('g'));
            if let Some((source_width,parent_width,parent,first,second)) = formation {
                for (retained, gated) in [(first,second),(second,first)] {
                    let reply = app.pending.take().expect(&app.status).recv_timeout(Duration::from_secs(90)).unwrap();
                    app.accept(reply);
                    app.cancellation = None;
                    let repo = app.repo_layers.as_ref().unwrap();
                    assert_eq!(repo.witness,original_pins);
                    assert_eq!(repo.cursor,count);
                    let gate = &repo.formation.as_ref().expect(&app.status).result;
                    assert_eq!((gate.source_width,gate.parent_width,gate.parent,gate.retained,gate.substitute),
                        (source_width,parent_width,parent,retained,gated));
                    let mut out = Vec::new();
                    paint(&mut app,&mut out,110,34).unwrap();
                    let rendered = String::from_utf8(out).unwrap();
                    assert!(rendered.contains("PROVED: Exact finite formation"));
                    assert!(rendered.contains(&format!("Retained witness {retained} forms the flat")));
                    assert!(rendered.contains(&format!("{gated} shares the parent; substitution is GATED")));
                    if retained == first { key(&mut app,K::Char('r')); }
                }
                if source_width==3 {
                    let live = app.repo_layers.as_ref().unwrap().formation.as_ref().unwrap().clone();
                    assert!(live.reverse);
                    key(&mut app,K::Char('e'));
                    let name = app.status.strip_prefix("Saved container: ").expect(&app.status).to_owned();
                    let path = repo_container_archive::saved_path(&name).unwrap();
                    let bytes = fs::read(&path).unwrap();
                    key(&mut app,K::Char('e'));
                    let second = app.status.strip_prefix("Saved container: ").expect(&app.status);
                    let separate = repo_container_archive::saved_path(second).unwrap();
                    assert_ne!(path,separate);
                    assert_eq!(bytes,fs::read(&separate).unwrap());
                    let mut history = App::new();
                    history.focus = 2;
                    key(&mut history,K::Char('a'));
                    key(&mut history,K::Char('o'));
                    for c in name.chars() { key(&mut history,K::Char(c)); }
                    key(&mut history,K::Enter);
                    let archived = history.repo_layers.as_ref().expect(&history.status);
                    assert!(archived.reopened && archived.formation.is_none() && archived.registered_verdict.is_none());
                    assert_eq!(archived.formation_history.as_ref(),Some(&live));
                    assert_eq!(archived.witness,original_pins);
                    for ((_,path,_),digest) in archived.sources.iter().zip(&live.source_hashes) {
                        assert_eq!(&eventuality::sha256(&archived.root.join(path)).unwrap(),digest);
                    }
                    let mut out = Vec::new();
                    paint(&mut history,&mut out,110,34).unwrap();
                    let rendered = String::from_utf8(out).unwrap();
                    assert!(rendered.contains("NOT RECHECKED") && rendered.contains("13 formed; 4 stayed gated."));
                    assert!(!rendered.contains("PROVED:") && history.pending.is_none() && history.step_pins.is_empty());
                    let recheck = |app: &mut App| {
                        key(app,K::Enter);
                        let reply = app.pending.take().expect(&app.status).recv_timeout(Duration::from_secs(90)).unwrap();
                        app.accept(reply);
                        app.cancellation = None;
                    };
                    recheck(&mut history);
                    let archived = history.repo_layers.as_ref().unwrap();
                    assert_eq!(archived.formation_history_check,Some(Ok(())));
                    assert!(archived.formation.is_none());
                    assert_eq!(archived.formation_history.as_ref(),Some(&live));
                    let mut out = Vec::new();
                    paint(&mut history,&mut out,110,34).unwrap();
                    assert!(String::from_utf8(out).unwrap().contains("Fresh Lean matched the exact archived verdict."));
                    history.repo_layers.as_mut().unwrap().formation_history.as_mut().unwrap().compiled[0] = "0".repeat(64);
                    recheck(&mut history);
                    let failure = history.repo_layers.as_ref().unwrap().formation_history_check.as_ref().unwrap().as_ref().unwrap_err();
                    assert!(failure.contains("ProofViewRepositoryProjection.olean") && failure.contains("Lean was not run."));
                    let donor = env::temp_dir().join(format!("formation-source-change-{}-{}",
                        std::process::id(),std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos()));
                    fs::create_dir_all(donor.join("SignalY")).unwrap();
                    let archived = history.repo_layers.as_mut().unwrap();
                    archived.formation_history = Some(live.clone());
                    for (_,file,_) in &archived.sources {
                        fs::copy(archived.root.join(file),donor.join(file)).unwrap();
                    }
                    let changed = donor.join("SignalY/Recovery.lean");
                    let mut altered = fs::read(&changed).unwrap();
                    altered.extend_from_slice(b"\n-- Edit outside the existing source pin.\n");
                    fs::write(&changed,altered).unwrap();
                    archived.root = donor.canonicalize().unwrap();
                    assert!(archived.gate().is_none(),"the anchored line must still match");
                    recheck(&mut history);
                    let failure = history.repo_layers.as_ref().unwrap().formation_history_check.as_ref().unwrap().as_ref().unwrap_err();
                    assert!(failure.contains("SignalY/Recovery.lean") && failure.contains("Lean was not run."));
                    let mut out = Vec::new();
                    paint(&mut history,&mut out,110,34).unwrap();
                    let rendered = String::from_utf8(out).unwrap();
                    assert!(rendered.contains("GATED") && rendered.contains("Lean was not run.") && !rendered.contains("PROVED:"));
                    fs::remove_dir_all(donor).unwrap();
                    assert!(history.repo_layers.as_ref().unwrap().formation.is_none());
                    assert_eq!(history.repo_layers.as_ref().unwrap().witness,original_pins);
                    assert_eq!(history.repo_layers.as_ref().unwrap().formation_history,Some(live));
                    key(&mut history,K::Esc);
                    assert_eq!(history.repo_layers.as_ref().unwrap().cursor,count);
                    assert!(history.pending.is_none());
                    let text = String::from_utf8(bytes.clone()).unwrap();
                    assert!(repo_container_archive::open(&text.replace("\t4\t13\t4\n","\t0\t13\t4\n")).is_err());
                    assert!(repo_container_archive::open(&text.replace(".distinct_children_nonzero", ".unknown_distinctness")).is_err());
                    assert!(repo_container_archive::open(&text.replace("source_sha256=", "missing_sha256=")).is_err());
                    assert_eq!(fs::read(&path).unwrap(),bytes);
                    fs::remove_file(path).unwrap();
                    fs::remove_file(separate).unwrap();
                    println!("Saved two immutable formation receipts; historical reopen ran no proof. Explicit recheck matched; changed source and Lean digests gated before Lean.");
                }
                key(&mut app,K::Esc);
                assert!(app.repo_layers.as_ref().unwrap().formation.is_none());
                assert!(app.repo_layers.as_ref().unwrap().registered_verdict.is_some());
                println!("The viewer checked both lock directions; source witness pins stayed fixed.");
            } else {
                assert!(app.pending.is_none());
                assert!(app.repo_layers.as_ref().unwrap().formation.is_none());
            }
            key(&mut app,K::Esc);
            assert_eq!(app.repo_layers.as_ref().unwrap().cursor,count);
            assert!(app.step_pins.is_empty());
            println!("Viewer checked {theorem}; no imported commands and no pins replaced.");
        }

        let path = root.join(format!(".bad-proof-view-handoff-{}.tsv",std::process::id()));
        let manifest = fs::read_to_string(root.join(paths[0])).unwrap();
        let attempts = [
            manifest.replace("projection_not_meet","missing_claim"),
            manifest.replace("A shared projected image need not have a shared original witness.","All projections preserve exact membership."),
            manifest.replace("theorem projection_not_meet :","theorem shared_parent :"),
        ];
        for attempt in attempts {
            let mut file = OpenOptions::new().write(true).create_new(true).open(&path).unwrap();
            file.write_all(attempt.as_bytes()).unwrap();
            drop(file);
            let result = RepoLayers::from_manifest(path.to_str().unwrap(),None);
            fs::remove_file(&path).unwrap();
            assert!(result.is_err(),"A changed claim or proof pin must stay gated");
        }
        println!("Viewer refused an unregistered declaration, rewritten result, and incorrect proof pin.");
    }


    #[test]
    #[ignore = "requires the pinned public Git object and locally built integer affine carrier"]
    fn readme_origin_shift_windows_handoff() {
        use std::fs;
        const PUBLIC: &str = "6e8a97c493778cee6757c35e710ab6726f62f858";
        const NAME: &str = "SignalY.RepositoryOriginShift.origin_shift";
        const PROOF: &str = "SignalY/RepositoryOriginShift.lean";
        let root = repo_root();
        let stamp = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos();
        let folder = root.join(format!(".lake/build/proof-view/origin-audit-{}-{stamp}",std::process::id()));
        fs::create_dir_all(folder.join("SignalY")).unwrap();
        let sources = [
            ("Public README equation","README.md","B'-A'=B-A=r",93),
            ("Public integer movement theorem","SignalY/AffineHeap.lean","theorem displacement (a b c : Int)",14),
            ("Public coordinate carrier","SignalY/AffineLinearCarrier.lean","def displacement {n : Nat}",6),
            ("Local exact proof",PROOF,"theorem origin_shift {n : Nat}",14),
        ];
        let handoff = registered_handoff::find(NAME).unwrap();
        let mut text = format!("signal-y-repo-layers-v1\nresult={}\nmath=registered:{NAME}\n",handoff.result);
        let mut snapshots = Vec::new();
        for (label,path,anchor,_) in sources {
            let bytes = if path==PROOF {fs::read(root.join(path)).unwrap()} else {
                let object = format!("{PUBLIC}:{path}");
                let out = Command::new("git").args(["--no-replace-objects","show",&object]).current_dir(root).output().unwrap();
                assert!(out.status.success());
                if path!="README.md" {
                    let local = fs::read_to_string(root.join(path)).unwrap().replace("\r\n","\n");
                    assert_eq!(String::from_utf8_lossy(&out.stdout),local);
                }
                out.stdout
            };
            fs::write(folder.join(path),&bytes).unwrap();
            snapshots.push((path,bytes));
            text.push_str(&format!("{label}\t{path}\t{anchor}\n"));
        }
        let manifest = folder.join("claim.tsv");
        fs::write(&manifest,&text).unwrap();
        let key = |app: &mut App,code| assert!(app.key(code,KeyModifiers::NONE));
        let mut app = App::new();
        app.focus = 2;
        key(&mut app,K::Char('a'));
        key(&mut app,K::Char('o'));
        for c in manifest.to_str().unwrap().chars() { key(&mut app,K::Char(c)); }
        key(&mut app,K::Enter);
        let pinned = app.repo_layers.as_ref().expect(&app.status).witness.clone();
        assert_eq!(pinned.len(),sources.len());
        for (pin,(_,_,anchor,line)) in pinned.iter().zip(sources) {
            let (n,source) = pin.as_ref().unwrap();
            assert_eq!(*n,line,"{source}");
            assert!(source.contains(anchor));
        }
        for _ in 0..=sources.len() { key(&mut app,K::Enter); }
        let reply = app.pending.take().expect(&app.status).recv_timeout(Duration::from_secs(90)).unwrap();
        app.accept(reply);
        app.cancellation = None;
        let repo = app.repo_layers.as_ref().unwrap();
        let verified = repo.registered_verdict.as_ref().expect(&app.status);
        assert_eq!(verified.handoff.theorem,NAME);
        assert!(verified.external_evidence && repo.formation.is_none());
        assert_eq!(repo.witness,pinned);
        let mut screen = Vec::new();
        paint(&mut app,&mut screen,110,34).unwrap();
        let rendered = String::from_utf8(screen).unwrap();
        assert!(rendered.contains("PROVED: Exact Lean declaration"));
        assert!(rendered.contains(NAME) && !rendered.contains("PROVED: Exact finite formation"));
        key(&mut app,K::Char('g'));
        assert!(app.pending.is_none() && app.step_pins.is_empty());
        for (path,bytes) in snapshots {
            assert_eq!(fs::read(folder.join(path)).unwrap(),bytes);
        }
        println!("README_REF|{PUBLIC}|README.md:93");
        println!("LEAN_VERDICT|{NAME}|exact declaration only");
    }

    #[test]
    #[ignore = "requires the pinned public Git object and locally built Lean gate"]
    fn readme_claim_windows_receipt() {
        use std::fs;
        const PUBLIC: &str = "6e8a97c493778cee6757c35e710ab6726f62f858";
        const CLAIM: &str = "| Membership | Possibility is not evidence of presence. |";
        const PROOF: &str = "SignalY/RepositoryRecoveryCase.lean";
        const PROOF_NAME: &str = "SignalY.RepositoryRecoveryCase.shared_parent_nonzero";
        let root = repo_root();
        let stamp = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos();
        let dir = root.join(format!(".lake/build/proof-view/readme-audit-{}-{stamp}",std::process::id()));
        fs::create_dir(&dir).unwrap();
        fs::create_dir(dir.join("SignalY")).unwrap();
        // Git objects are source evidence; only the viewer's local Lean code runs.
        let snap = |path: &str| {
            let object = format!("{PUBLIC}:{path}");
            let out = Command::new("git").args(["--no-replace-objects","show",&object]).current_dir(root).output().unwrap();
            assert!(out.status.success(),"{}",String::from_utf8_lossy(&out.stderr));
            fs::write(dir.join(path),&out.stdout).unwrap();
            out.stdout
        };
        let readme_bytes = snap("README.md");
        let recovery_bytes = snap("SignalY/Recovery.lean");
        let reviewed_bytes = fs::read(root.join(PROOF)).unwrap();
        fs::write(dir.join(PROOF),&reviewed_bytes).unwrap();
        let manifest = dir.join("claim.tsv");
        let result = registered_handoff::find(PROOF_NAME).unwrap().result;
        let text = format!(
            "signal-y-repo-layers-v1\nresult={result}\nmath=registered:{PROOF_NAME}\nPublished README claim\tREADME.md\t{CLAIM}\nOriginal recovery theorem\tSignalY/Recovery.lean\ttheorem truncate_decode :\nReviewed specialization\t{PROOF}\ttheorem shared_parent_nonzero :\n"
        );
        fs::write(&manifest,&text).unwrap();

        let key = |app: &mut App,code| assert!(app.key(code,KeyModifiers::NONE));
        let run = |app: &mut App| {
            let reply = app.pending.take().expect(&app.status).recv_timeout(Duration::from_secs(90)).unwrap();
            app.accept(reply);
            app.cancellation = None;
        };
        let mut app = App::new();
        app.focus = 2;
        key(&mut app,K::Char('a'));
        key(&mut app,K::Char('o'));
        for c in manifest.to_str().unwrap().chars() { key(&mut app,K::Char(c)); }
        key(&mut app,K::Enter);
        let model = app.repo_layers.as_ref().expect(&app.status);
        let pins = model.witness.clone();
        let assertions = [(358,CLAIM),(52,"theorem truncate_decode :"),(8,"theorem shared_parent_nonzero :")];
        assert_eq!(pins.len(),assertions.len());
        for (pin,(line,anchor)) in pins.iter().zip(assertions) {
            let (n,source) = pin.as_ref().unwrap();
            assert_eq!(*n,line,"{source}");
            assert!(source.contains(anchor),"{source}");
        }
        for _ in 0..=pins.len() { key(&mut app,K::Enter); }
        run(&mut app);
        assert!(app.repo_layers.as_ref().unwrap().registered_verdict.as_ref().expect(&app.status).external_evidence);
        key(&mut app,K::Char('g'));
        run(&mut app);
        let repo = app.repo_layers.as_ref().unwrap();
        let check = repo.formation.as_ref().expect(&app.status).clone();
        assert_eq!((check.result.parent,check.result.retained,check.result.substitute),(4,4,13));
        assert_eq!(repo.witness,pins);
        assert!(app.step_pins.is_empty());
        let mut screen = Vec::new();
        paint(&mut app,&mut screen,110,34).unwrap();
        let screen = String::from_utf8(screen).unwrap();
        assert!(screen.contains("PROVED: Exact finite formation") && screen.contains("13 shares the parent; substitution is GATED"));

        key(&mut app,K::Char('e'));
        let file = app.status.strip_prefix("Saved container: ").expect(&app.status).to_owned();
        let path = repo_container_archive::saved_path(&file).unwrap();
        let archive = repo_container_archive::open(&fs::read_to_string(&path).unwrap()).unwrap();
        assert_eq!(archive.witness,pins);
        assert_eq!(archive.formation_history.as_ref(),Some(&check));
        assert!(archive.formation.is_none());

        let archived_bytes=fs::read(&path).unwrap();
        let snap_path=dir.join("SignalY/Recovery.lean");
        let moved=dir.join("recovery-held-copy.lean");
        let open_saved=|| {
            let mut fresh=App::new();
            fresh.focus=2;
            key(&mut fresh,K::Char('a'));
            key(&mut fresh,K::Char('o'));
            for c in file.chars() { key(&mut fresh,K::Char(c)); }
            key(&mut fresh,K::Enter);
            let history=fresh.repo_layers.as_ref().expect(&fresh.status);
            assert_eq!(history.formation_history.as_ref(),Some(&check));
            assert_eq!(history.witness,pins);
            assert!(history.formation.is_none() && fresh.pending.is_none());
            fresh
        };
        drop(app);
        for state in ["exact","absent","substituted","restored"] {
            match state {
                "absent" => fs::rename(&snap_path,&moved).unwrap(),
                "substituted" => {
                    let mut other=recovery_bytes.clone();
                    other.extend_from_slice(b"\n-- Different bytes outside the pinned declaration line.\n");
                    fs::write(&snap_path,&other).unwrap();
                },
                "restored" => {
                    fs::remove_file(&snap_path).unwrap();
                    fs::rename(&moved,&snap_path).unwrap();
                },
                _ => {},
            }
            let mut fresh=open_saved();
            let mut frame=Vec::new();
            paint(&mut fresh,&mut frame,110,34).unwrap();
            let rendered=String::from_utf8(frame).unwrap();
            assert!(rendered.contains("NOT RECHECKED") && !rendered.contains("PROVED:"));
            assert!(rendered.contains("Source pin: SignalY/Recovery.lean:52"));
            key(&mut fresh,K::Enter);
            if state=="absent" {
                assert!(fresh.pending.is_none(),"missing address must gate before Lean");
            } else { run(&mut fresh); }
            let history=fresh.repo_layers.as_ref().unwrap();
            let verdict=history.formation_history_check.as_ref().unwrap();
            if state=="exact" || state=="restored" {
                assert_eq!(verdict,&Ok(()));
                for (((_,name,anchor),witness),hash) in history.sources.iter().zip(&pins).zip(&check.source_hashes) {
                    assert_eq!(&repo_layer_witness(&history.root,name,anchor),witness);
                    assert_eq!(&eventuality::sha256(&history.root.join(name)).unwrap(),hash);
                }
            } else {
                let why=verdict.as_ref().unwrap_err();
                assert!(why.contains("SignalY/Recovery.lean") && why.contains("Lean was not run."),"{why}");
            }
            println!("ADDRESS|{state}|{verdict:?}");
            assert!(history.formation.is_none() && fresh.step_pins.is_empty());
            assert_eq!(fs::read(&path).unwrap(),archived_bytes);
        }
        assert_eq!(fs::read(dir.join("README.md")).unwrap(),readme_bytes);
        assert_eq!(fs::read(dir.join("SignalY/Recovery.lean")).unwrap(),recovery_bytes);
        assert_eq!(fs::read(dir.join(PROOF)).unwrap(),reviewed_bytes);
        assert_eq!(fs::read(manifest).unwrap(),text.as_bytes());
        println!("README_REF|{PUBLIC}|README.md:358");
        println!("RECEIPT|{file}|{}",eventuality::sha256(&path).unwrap());
        println!("SOURCE_SHA256|{}",check.source_hashes.join("|"));
        println!("VERDICT|parent=4|retained=4|substitute=13|GATED");
    }

    #[test]
    #[ignore = "requires pymupdf, the pinned public PDF Git object, and the native Lean admission module"]
    fn manuscript_origin_claim_windows_handoff() {
        let root=repo_root();
        let stamp=std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos();
        let dir=root.join(format!(".lake/build/proof-view/r130-origin-{}-{stamp}",std::process::id()));
        let extracted=Command::new("python").arg("tools/proof-view/pin-r130-origin-claim.py")
            .arg(&dir).current_dir(root).output().unwrap();
        assert!(extracted.status.success(),"{} {}",String::from_utf8_lossy(&extracted.stdout),String::from_utf8_lossy(&extracted.stderr));
        let manifest=dir.join("claim.tsv");
        let source=dir.join("publications/r130-lean/ManuscriptR130OrbitSignature.lean");
        let proof=std::fs::read(&source).unwrap();
        let open=|| {
            let mut app=App::new();
            app.focus=2;
            let key=|a:&mut App,k| assert!(a.key(k,KeyModifiers::NONE));
            key(&mut app,K::Char('a'));
            key(&mut app,K::Char('o'));
            for c in manifest.to_str().unwrap().chars() {key(&mut app,K::Char(c));}
            key(&mut app,K::Enter);
            let repo=app.repo_layers.as_ref().expect(&app.status);
            assert_eq!(repo.sources.len(),3);
            let pins=repo.witness.clone();
            assert!(repo.registered_verdict.is_none());
            assert_eq!(pins[2].as_ref().unwrap().0,131);
            for _ in 0..=pins.len() {key(&mut app,K::Enter);}
            let response=app.pending.take().expect(&app.status).recv_timeout(Duration::from_secs(90)).unwrap();
            app.accept(response);
            app.cancellation=None;
            assert_eq!(app.repo_layers.as_ref().unwrap().witness,pins);
            assert!(app.step_pins.is_empty());
            app
        };
        let mut app=open();
        let verified=app.repo_layers.as_ref().unwrap().registered_verdict.as_ref().expect(&app.status);
        assert!(verified.external_evidence);
        assert_eq!(verified.handoff.theorem,"SignalY.ManuscriptR130OrbitSignature.signature_does_not_recover_origin");
        assert!(app.repo_layers.as_ref().unwrap().formation.is_none());
        let mut frame=Vec::new();
        paint(&mut app,&mut frame,110,34).unwrap();
        let display=String::from_utf8(frame).unwrap();
        assert!(display.contains("PROVED: Exact Lean declaration"));
        assert!(display.contains("signature_does_not_recover_origin"));
        assert!(!display.contains("PROVED: Exact finite formation"));
        println!("R130 physical p.36 / printed 26c -> p.519 -> embedded theorem line 131: {}",app.status);
        let mut edited=proof.clone();
        edited.extend_from_slice(b"\n-- Audit-only different embedded source.\n");
        std::fs::write(&source,&edited).unwrap();
        let changed=open();
        assert!(changed.fault && changed.status.contains("no Lean check was run"),"{}",changed.status);
        assert!(changed.repo_layers.as_ref().unwrap().registered_verdict.is_none());
        std::fs::write(&source,proof).unwrap();
        println!("Changed excerpt gated: {}",changed.status);
    }

    #[test]
    #[ignore = "requires PyMuPDF, pinned public PDF and locally built proof-view dependencies"]
    fn manuscript_residue_and_witness_are_checked_separately() {
        let root=repo_root();
        let stamp=std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos();
        let dir=root.join(format!(".lake/build/proof-view/r130-residue-{}-{stamp}",std::process::id()));
        let extracted=Command::new("python").arg("tools/proof-view/pin-r130-residue-claim.py")
            .arg(&dir).current_dir(root).output().unwrap();
        assert!(extracted.status.success(),"{} {}",String::from_utf8_lossy(&extracted.stdout),String::from_utf8_lossy(&extracted.stderr));
        let mut pdf_pin=None;
        for (file,declaration,lines) in [
            ("residue.tsv","SignalY.Recovery.connected_parent",&[3,68][..]),
            ("witness.tsv","SignalY.ProofView.ManuscriptLink.residue_match_without_membership_is_gated",&[3,68,27][..]),
        ] {
            let key=|app:&mut App,c| assert!(app.key(c,KeyModifiers::NONE));
            let path=dir.join(file);
            let mut app=App::new();
            app.focus=2;
            key(&mut app,K::Char('a'));
            key(&mut app,K::Char('o'));
            for c in path.to_str().unwrap().chars() {key(&mut app,K::Char(c));}
            key(&mut app,K::Enter);
            let pins=app.repo_layers.as_ref().expect(&app.status).witness.clone();
            assert_eq!(pins.iter().map(|row|row.as_ref().unwrap().0).collect::<Vec<_>>(), lines);
            if let Some(previous)=&pdf_pin {assert_eq!(previous,&pins[..2]);}
            else {pdf_pin=Some(pins[..2].to_vec());}
            for _ in 0..=pins.len() {key(&mut app,K::Enter);}
            let response=app.pending.take().expect(&app.status).recv_timeout(Duration::from_secs(90)).unwrap();
            app.accept(response);
            app.cancellation=None;
            let repo=app.repo_layers.as_ref().unwrap();
            let checked=repo.registered_verdict.as_ref().expect(&app.status);
            assert_eq!(checked.handoff.theorem,declaration);
            assert!(checked.external_evidence && repo.formation.is_none());
            assert_eq!(repo.witness,pins);
            assert!(app.step_pins.is_empty());
            let mut frame=Vec::new();
            paint(&mut app,&mut frame,110,34).unwrap();
            let frame=String::from_utf8(frame).unwrap();
            assert!(frame.contains("PROVED: Exact Lean declaration") && frame.contains(declaration));
            assert!(!frame.contains("PROVED: Exact finite formation"));
            println!("{file}: {declaration} checked; no live flat installed.");
        }
    }

    #[test]
    #[ignore = "requires PyMuPDF, the public PDF Git object and a local Lean toolchain"]
    fn manuscript_bounded_residue_cutoff_is_sharp() {
        let log=check_manuscript_residue_layer("--bounded","bounded.tsv",141,
            "SignalY.Manuscript.R130.Section210.observe_inj_on_bounded","local-sharpness-check.lean");
        assert!(log.contains("'SignalY.Manuscript.R130.Section210.viewer_collision_at_or_below_cutoff' depends on axioms:"));
        println!("Separate local theorem: a collision exists for all 0 < m <= 2H on the full closed anchor interval.");
    }

    #[test]
    #[ignore = "requires PyMuPDF, the public PDF Git object and a local Lean toolchain"]
    fn manuscript_backward_alignment_keeps_all_compatible_anchors() {
        let log=check_manuscript_residue_layer("--alignment","alignment.tsv",216,
            "SignalY.Manuscript.R130.Section210.saturate_least_cylinder","local-alignment-check.lean");
        for name in ["viewer_singleton_cylinder","viewer_bounded_singleton"] {
            assert!(log.contains(&format!("'SignalY.Manuscript.R130.Section210.{name}' depends on axioms:")));
        }
        println!("Without a bound: all anchors congruent to 2 mod 5. Restrict to [-2,2]: only 2.");
    }

    #[test]
    #[ignore = "requires PyMuPDF, the public PDF Git object and a local Lean toolchain"]
    fn manuscript_finer_residues_distinguish_elimination_from_recovery() {
        let log=check_manuscript_residue_layer("--refinement","refinement.tsv",298,
            "SignalY.Manuscript.R130.Section210.finite_separation","local-refinement-check.lean");
        for name in ["viewer_finer_drops_one_alias_but_not_all","punctured_refinement_misses"] {
            assert!(log.contains(&format!("'SignalY.Manuscript.R130.Section210.{name}' depends on axioms:"))
                || log.contains(&format!("'SignalY.Manuscript.R130.Section210.{name}' does not depend on any axioms")));
        }
        println!("Mod 2 to mod 4 excludes anchor 2 but keeps 4. Finite intersection theorem and punctured-carrier limitation checked separately.");
    }

    #[test]
    #[ignore = "requires PyMuPDF, the public PDF Git object and a local Lean toolchain"]
    fn manuscript_closed_infinite_sets_recover_exactly() {
        let log=check_manuscript_residue_layer("--closure","closure.tsv",430,
            "SignalY.Manuscript.R130.Section210.residueClosed_iff_fixed","local-closure-check.lean");
        for name in ["viewer_observed_cylinder_is_exact","viewer_even_cylinder_has_unbounded_family",
                      "punctured_refinement_misses"] {
            assert!(log.contains(&format!("'SignalY.Manuscript.R130.Section210.{name}' depends on axioms:"))
                || log.contains(&format!("'SignalY.Manuscript.R130.Section210.{name}' does not depend on any axioms")));
        }
        println!("A cylinder visible at one level is exact in the limit, even when infinite.");
    }

    #[test]
    #[ignore = "requires PyMuPDF, the public PDF Git object and a local Lean toolchain"]
    fn manuscript_translation_carries_ambiguity_without_recovery() {
        let log=check_manuscript_residue_layer("--translation","translation.tsv",126,
            "SignalY.Manuscript.R130.Section210.unified_triple_lattice","local-translation-check.lean");
        assert!(log.contains("'SignalY.Manuscript.R130.Section210.viewer_translation_carries_the_gap' depends on axioms:"));
        println!("The removed state remains a false positive at its translated address.");
    }

    #[test]
    #[ignore = "requires PyMuPDF, the public PDF Git object and a local Lean toolchain"]
    fn manuscript_reversible_movement_must_preserve_observation_fibers() {
        let log=check_manuscript_residue_layer("--fibers","fibers.tsv",487,
            "SignalY.Manuscript.R130.Section210.Observation.sat_commutes_iff","local-fibers-check.lean");
        for name in ["viewer_conditional_flip_commutes","viewer_reversible_swap_can_split_a_fiber"] {
            assert!(log.contains(&format!("'SignalY.Manuscript.R130.Section210.Observation.{name}' depends on axioms:"))
                || log.contains(&format!("'SignalY.Manuscript.R130.Section210.Observation.{name}' does not depend on any axioms")));
        }
        println!("Conditional flip preserves first-bit fibers; the reversible swap splits one.");
    }

    #[test]
    #[ignore = "requires PyMuPDF, pinned public PDF, and locally built coordinate projection module"]
    fn manuscript_signed_move_uses_positional_encoding_and_carry() {
        let log=check_manuscript_residue_layer("--word-boundary","signed.tsv",53,
            "SignalY.Manuscript.R130.WordBoundary.integer_translation_commutes","local-signed-check.lean");
        for name in ["viewer_negative_wrap_and_return","viewer_negative_common_shift","locked_common_translation"] {
            assert!(log.contains(&format!("'SignalY.Manuscript.R130.WordBoundary.{name}' depends on axioms:"))
                || log.contains(&format!("'SignalY.Manuscript.R130.WordBoundary.{name}' does not depend on any axioms")));
        }
        println!("Signed -1 from 0 encodes to 8 mod 9; the return step restores residue 0.");
    }

    #[test]
    #[ignore = "requires PyMuPDF, pinned public PDF and locally built SignalY library"]
    fn manuscript_backward_additive_recovery_at_retained_width() {
        let root=repo_root();
        let stamp=std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos();
        let dir=root.join(format!(".lake/build/proof-view/r130-additive-{}-{stamp}",std::process::id()));
        let extracted=Command::new("python").arg("tools/proof-view/pin-r130-backward-additive.py")
            .arg(&dir).current_dir(root).output().unwrap();
        assert!(extracted.status.success(),"{} {}",String::from_utf8_lossy(&extracted.stdout),String::from_utf8_lossy(&extracted.stderr));
        for (file,line,theorem) in [
            ("recover.tsv",76,"SignalY.BackwardAdditiveRecovery.recovery_spec"),
            ("project.tsv",234,"SignalY.BackwardAdditiveRecovery.recoverWord_projects"),
        ] {
            println!("{file}: {}",check_manuscript_view(&dir.join(file),line,theorem));
        }
        let bridge = "SignalY.BackwardAdditiveModelBridge.backward_executes_embedded_digits";
        let key=|app:&mut App,k| assert!(app.key(k,KeyModifiers::NONE));
        let check=|app:&mut App| {
            let repo=app.repo_layers.as_ref().unwrap();
            for _ in repo.cursor..=repo.sources.len() {key(app,K::Enter);}
            let output=app.pending.take().expect(&app.status).recv_timeout(Duration::from_secs(90)).unwrap();
            app.accept(output);
            app.cancellation=None;
        };
        let open=|path:&str| {
            let mut app=App::new();
            app.start_repo_container(path).unwrap();
            app
        };
        let manifest=dir.join("model.tsv");
        let mut app=open(manifest.to_str().unwrap());
        check(&mut app);
        let state=app.repo_layers.as_ref().unwrap();
        let checked=state.registered_verdict.as_ref().expect(&app.status);
        assert_eq!(checked.handoff.theorem,bridge);
        let pins=state.witness.clone();
        key(&mut app,K::Char('e'));
        let saved=app.status.strip_prefix("Saved container: ").expect(&app.status).to_owned();
        let archive=repo_container_archive::saved_path(&saved).unwrap();
        let bytes=std::fs::read(&archive).unwrap();

        let mut history=open(&saved);
        let state=history.repo_layers.as_ref().unwrap();
        assert_eq!(state.witness,pins);
        assert_eq!(state.cursor,state.sources.len());
        assert!(state.has_prior_check && state.registered_verdict.is_none() && history.pending.is_none());
        assert!(repo_container_archive::save(state).is_err());
        let mut frame=Vec::new();
        paint(&mut history,&mut frame,140,34).unwrap();
        let frame=String::from_utf8(frame).unwrap();
        assert!(frame.contains("Historical Lean check, not rechecked"));
        assert!(frame.contains("Historical Rust comparison only") && !frame.contains("PROVED:"));
        check(&mut history);
        assert!(history.repo_layers.as_ref().unwrap().registered_verdict.is_some(),"{}",history.status);
        let mut frame=Vec::new();
        paint(&mut history,&mut frame,140,34).unwrap();
        let frame=String::from_utf8(frame).unwrap();
        assert!(frame.contains("PROVED: Exact Lean declaration") && frame.contains("not rerun or formally proved here"));

        let recorded=dir.join("tools/proof-view/r130-backward-rust-replay.txt");
        let original=std::fs::read(&recorded).unwrap();
        let mut changed=original.clone();
        changed.extend_from_slice(b"altered outside the pinned line\n");
        std::fs::write(&recorded,changed).unwrap();
        key(&mut history,K::Char('e'));
        assert!(history.fault && history.status.starts_with("Container not saved:"));
        let mut gated=open(&saved);
        check(&mut gated);
        assert!(gated.fault && gated.status.contains("r130-backward-rust-replay.txt"),"{}",gated.status);
        assert!(gated.repo_layers.as_ref().unwrap().registered_verdict.is_none());
        assert_eq!(std::fs::read(&archive).unwrap(),bytes);
        std::fs::write(recorded,original).unwrap();
        println!("Saved and reopened the exact recovery and historical Rust pins; changed receipt gated.");
        let relative=dir.strip_prefix(root).unwrap().join("local-additive-scope.lean");
        let (output,_)=run_checker(&["lean","--trust=0",relative.to_str().unwrap()],&[],&AtomicBool::new(false)).unwrap();
        let log=String::from_utf8_lossy(&output.stdout);
        assert!(output.status.success() && !log.contains("sorryAx"),"{log}");
        for name in ["viewer_saved_addend_recovers_two_digits","viewer_same_retained_sum_different_integers"] {
            assert!(log.contains(&format!("'SignalY.BackwardAdditiveRecovery.{name}' depends on axioms:")));
        }
        println!("Sum 0 with addend 8 recovers [1,0] mod 9, not a unique unrestricted integer.");
    }

    fn check_manuscript_residue_layer(mode:&str,manifest:&str,proof_line:usize,theorem:&str,local:&str) -> String {
        let root=repo_root();
        let stamp=std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos();
        let dir=root.join(format!(".lake/build/proof-view/r130-residue-{mode}-{}-{stamp}",std::process::id()));
        let extracted=Command::new("python").args(["tools/proof-view/pin-r130-residue-claim.py",mode])
            .arg(&dir).current_dir(root).output().unwrap();
        assert!(extracted.status.success(),"{}",String::from_utf8_lossy(&extracted.stderr));
        let status=check_manuscript_view(&dir.join(manifest),proof_line,theorem);
        let relative=dir.strip_prefix(root).unwrap().join(local);
        let (output,_)=run_checker(&["lean","--trust=0",relative.to_str().unwrap()],&[],&AtomicBool::new(false)).unwrap();
        let log=String::from_utf8_lossy(&output.stdout);
        assert!(output.status.success() && !log.contains("sorryAx"),"{log}");
        println!("{mode} -> embedded Lean line {proof_line}: {}",status);
        log.into_owned()
    }

    fn check_manuscript_view(path:&Path,proof_line:usize,theorem:&str) -> String {
        let mut app=App::new();
        app.focus=2;
        let key=|a:&mut App,c| assert!(a.key(c,KeyModifiers::NONE));
        key(&mut app,K::Char('a'));
        key(&mut app,K::Char('o'));
        for c in path.to_str().unwrap().chars() {key(&mut app,K::Char(c));}
        key(&mut app,K::Enter);
        let pins=app.repo_layers.as_ref().expect(&app.status).witness.clone();
        assert_eq!(pins[1].as_ref().unwrap().0,proof_line);
        for _ in 0..=pins.len() {key(&mut app,K::Enter);}
        let response=app.pending.take().expect(&app.status).recv_timeout(Duration::from_secs(90)).unwrap();
        app.accept(response);
        app.cancellation=None;
        let repo=app.repo_layers.as_ref().unwrap();
        let checked=repo.registered_verdict.as_ref().expect(&app.status);
        assert_eq!(checked.handoff.theorem,theorem);
        assert!(checked.external_evidence && repo.formation.is_none());
        assert_eq!(repo.witness,pins);
        assert!(app.step_pins.is_empty());
        app.status
    }

    #[test]
    #[ignore = "requires PyMuPDF, pinned public PDF, and locally built coordinate projection module"]
    fn manuscript_coordinate_projection_does_not_prove_positional_carry() {
        let root=repo_root();
        let stamp=std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos();
        let dir=root.join(format!(".lake/build/proof-view/r130-word-boundary-{}-{stamp}",std::process::id()));
        let extracted=Command::new("python").args(["tools/proof-view/pin-r130-residue-claim.py","--word-boundary"])
            .arg(&dir).current_dir(root).output().unwrap();
        assert!(extracted.status.success(),"{}",String::from_utf8_lossy(&extracted.stderr));
        for (file,line,theorem) in [
            ("projection.tsv",10,"Tracework.AffineGrowth.project_third"),
            ("hull.tsv",25,"Tracework.AffineGrowth.hull_projection"),
            ("carries.tsv",81,"SignalY.Manuscript.R130.WordBoundary.two_digit_operations_differ"),
        ] {
            println!("{file}: {}",check_manuscript_view(&dir.join(file),line,theorem));
        }
    }


    #[test]
    #[ignore = "requires the reviewed Rust Git object and locally built Lean carry modules"]
    fn signed_loop_contract_requires_the_exact_rust_source() {
        let root=repo_root();
        let stamp=std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos();
        let dir=root.join(format!(".lake/build/proof-view/signed-loop-{}-{stamp}",std::process::id()));
        let rust="rust/src/positional_word.rs";
        let lean="SignalY/PositionalCarryLoopContract.lean";
        let name="SignalY.PositionalCarryLoopContract.accepted_loop_contract";
        let pdf="tools/proof-view/r130-signed-pdf-pin.txt";
        let extracted=Command::new("python").args(["tools/proof-view/pin-r130-residue-claim.py","--word-boundary"])
            .arg(&dir).current_dir(root).output().unwrap();
        assert!(extracted.status.success(),"{}",String::from_utf8_lossy(&extracted.stderr));
        for path in [rust,lean] {
            let dest=dir.join(path);
            std::fs::create_dir_all(dest.parent().unwrap()).unwrap();
            std::fs::copy(root.join(path),dest).unwrap();
        }
        let manifest=dir.join("signed-loop.tsv");
        std::fs::copy(root.join("proof-view-signed-loop.tsv"),&manifest).unwrap();
        let open=|selection:&str,check:bool| {
            let mut app=App::new();
            app.focus=2;
            let key=|a:&mut App,k| assert!(a.key(k,KeyModifiers::NONE));
            key(&mut app,K::Char('a'));
            key(&mut app,K::Char('o'));
            for c in selection.chars() {key(&mut app,K::Char(c));}
            key(&mut app,K::Enter);
            let repo=app.repo_layers.as_ref().expect(&app.status);
            let pins=repo.witness.clone();
            assert_eq!(repo.sources.iter().map(|(_,file,_)|file.as_str()).collect::<Vec<_>>(),[pdf,rust,lean]);
            assert!(repo.registered_verdict.is_none() && app.pending.is_none());
            if !check {return app;}
            for _ in repo.cursor..=pins.len() {key(&mut app,K::Enter);}
            let response=app.pending.take().expect(&app.status).recv_timeout(Duration::from_secs(90)).unwrap();
            app.accept(response);
            app.cancellation=None;
            assert_eq!(app.repo_layers.as_ref().unwrap().witness,pins);
            assert!(app.step_pins.is_empty());
            app
        };
        let mut app=open(manifest.to_str().unwrap(),true);
        let checked=app.repo_layers.as_ref().unwrap().registered_verdict.as_ref().expect(&app.status);
        assert_eq!(checked.handoff.theorem,name);
        let mut frame=Vec::new();
        paint(&mut app,&mut frame,110,34).unwrap();
        let frame=String::from_utf8(frame).unwrap();
        assert!(frame.contains("RUST SOURCE MATCHED") && frame.contains("primitive contracts"));
        assert!(!frame.contains("PROVED: Exact finite formation"));
        app.key(K::Char('e'),KeyModifiers::NONE);
        let receipt=app.status.strip_prefix("Saved container: ").expect(&app.status).to_owned();
        let archive=repo_container_archive::saved_path(&receipt).unwrap();
        let bytes=std::fs::read(&archive).unwrap();
        drop(app);

        let mut history=open(&receipt,false);
        assert!(history.repo_layers.as_ref().unwrap().has_prior_check);
        let mut frame=Vec::new();
        paint(&mut history,&mut frame,110,34).unwrap();
        let frame=String::from_utf8(frame).unwrap();
        assert!(frame.contains("Historical Lean check, not rechecked") && !frame.contains("PROVED:"));
        let fresh=open(&receipt,true);
        assert!(fresh.repo_layers.as_ref().unwrap().registered_verdict.is_some(),"{}",fresh.status);
        assert_eq!(std::fs::read(&archive).unwrap(),bytes);

        let pdf_original=std::fs::read(dir.join(pdf)).unwrap();
        let mut altered=pdf_original.clone();
        altered.extend_from_slice(b"\nAudit-only PDF pin substitution.\n");
        std::fs::write(dir.join(pdf),altered).unwrap();
        let wrong_pdf=open(&receipt,true);
        assert!(wrong_pdf.fault && wrong_pdf.status.contains("PDF claim pin differs") &&
            wrong_pdf.status.contains("no Lean check was run"),"{}",wrong_pdf.status);
        assert_eq!(std::fs::read(&archive).unwrap(),bytes);
        std::fs::write(dir.join(pdf),pdf_original).unwrap();

        let original=std::fs::read(dir.join(rust)).unwrap();
        let mut changed=original.clone();
        changed.extend_from_slice(b"\n// Audit-only source substitution outside the pinned line.\n");
        std::fs::write(dir.join(rust),changed).unwrap();
        let wrong=open(&receipt,true);
        assert!(wrong.fault && wrong.status.contains("Rust source differs") && wrong.status.contains("no Lean check was run"),"{}",wrong.status);
        assert!(wrong.repo_layers.as_ref().unwrap().registered_verdict.is_none());
        assert_eq!(std::fs::read(&archive).unwrap(),bytes);
        std::fs::write(dir.join(rust),original).unwrap();
        let restored=open(&receipt,true);
        assert!(restored.repo_layers.as_ref().unwrap().registered_verdict.is_some(),"{}",restored.status);
        assert_eq!(std::fs::read(&archive).unwrap(),bytes);
        println!("SIGNED_ARCHIVE|{receipt}");
        println!("Reopened as history, rechecked both exact sources and PDF excerpt, rejected both substitutions.");

    }

    #[test]
    #[ignore = "temporarily rebuilds Lean in an explicitly authorized detached audit worktree"]
    fn formation_changed_build_windows_viewer() {
        use std::fs;
        let root = repo_root().canonicalize().unwrap();
        let authorized = std::path::PathBuf::from(env::var_os("SIGNAL_Y_BUILD_DRILL_WORKTREE")
            .expect("set the path of a disposable detached worktree")).canonicalize().unwrap();
        assert_eq!(root,authorized);
        let git = |args: &[&str]| Command::new("git").args(args).current_dir(&root).output().unwrap();
        assert_eq!(git(&["symbolic-ref","-q","HEAD"]).status.code(),Some(1),"requires detached HEAD");
        assert!(git(&["status","--porcelain"]).stdout.is_empty(),"requires a clean detached worktree");

        let key = |app: &mut App, code| assert!(app.key(code,KeyModifiers::NONE));
        let run = |app: &mut App| {
            let reply = app.pending.take().expect(&app.status).recv_timeout(Duration::from_secs(90)).unwrap();
            app.accept(reply);
            app.cancellation = None;
        };
        let open = |name: &str| {
            let mut app = App::new();
            app.focus = 2;
            key(&mut app,K::Char('a'));
            key(&mut app,K::Char('o'));
            for c in name.chars() { key(&mut app,K::Char(c)); }
            key(&mut app,K::Enter);
            assert!(app.repo_layers.is_some(),"{}",app.status);
            app
        };
        let save = |app: &mut App| {
            key(app,K::Char('e'));
            let name = app.status.strip_prefix("Saved container: ").expect(&app.status).to_owned();
            let path = repo_container_archive::saved_path(&name).unwrap();
            (name,path)
        };
        let check_fresh = |app: &mut App| {
            key(app,K::Enter);
            run(app);
            key(app,K::Char('g'));
            run(app);
            app.repo_layers.as_ref().unwrap().formation.as_ref().expect(&app.status).clone()
        };

        let manifest = repo_root().join("proof-view-recovery-fiber.tsv");
        let mut a = open(manifest.to_str().unwrap());
        let count = a.repo_layers.as_ref().unwrap().sources.len();
        for _ in 0..count { key(&mut a,K::Enter); }
        let a_live = check_fresh(&mut a);
        let (a_name,a_path) = save(&mut a);
        let a_bytes = fs::read(&a_path).unwrap();
        let original_pins = a.repo_layers.as_ref().unwrap().witness.clone();
        println!("A receipt: {a_name}; gate artifact {}",a_live.compiled[0]);

        struct Restore { path: std::path::PathBuf, bytes: Vec<u8> }
        impl Drop for Restore {
            fn drop(&mut self) {
                if let Err(err) = std::fs::write(&self.path,&self.bytes) {
                    eprintln!("Could not restore the audit-only Lean source: {err}");
                }
            }
        }
        let source = root.join("SignalY/ProofViewRepositoryProjection.lean");
        let restore = Restore {bytes:fs::read(&source).unwrap(),path:source};
        let mut changed = restore.bytes.clone();
        changed.extend_from_slice(b"\nnamespace SignalY.ProofView.RepositoryProjection\ndef receiptAuditBuildMarker : Nat := 20261211\nend SignalY.ProofView.RepositoryProjection\n");
        fs::write(&restore.path,changed).unwrap();
        let lake = || Command::new("lake").args(["build","+SignalY.ProofViewRepositoryProjection"])
            .current_dir(&root).output().unwrap();
        let built = lake();
        assert!(built.status.success(),"{} {}",String::from_utf8_lossy(&built.stdout),String::from_utf8_lossy(&built.stderr));

        let mut b = open(&a_name);
        key(&mut b,K::Enter);
        run(&mut b);
        let failed = b.repo_layers.as_ref().unwrap().formation_history_check.as_ref().unwrap().as_ref().unwrap_err();
        assert!(failed.contains("ProofViewRepositoryProjection.olean") && failed.contains("Lean was not run."));
        println!("Build B refused the A receipt: {failed}");
        key(&mut b,K::Esc);
        let b_live = check_fresh(&mut b);
        assert_eq!(a_live.result,b_live.result);
        assert_eq!(a_live.source_hashes,b_live.source_hashes);
        assert_eq!(a_live.reverse,b_live.reverse);
        assert_ne!(a_live.compiled[0],b_live.compiled[0]);
        assert_eq!(a_live.compiled[1..],b_live.compiled[1..]);
        assert_eq!(b.repo_layers.as_ref().unwrap().witness,original_pins);
        let (b_name,b_path) = save(&mut b);
        let b_bytes = fs::read(&b_path).unwrap();
        assert_ne!(a_path,b_path);
        assert_ne!(a_bytes,b_bytes);
        println!("B receipt: {b_name}; gate artifact {}",b_live.compiled[0]);
        let mut b_archive = open(&b_name);
        assert!(b_archive.pending.is_none());
        key(&mut b_archive,K::Enter);
        run(&mut b_archive);
        let reopened = b_archive.repo_layers.as_ref().unwrap();
        assert_eq!(reopened.formation_history_check,Some(Ok(())));
        assert_eq!(reopened.formation_history.as_ref(),Some(&b_live));
        assert!(reopened.formation.is_none());
        assert_eq!(fs::read(a_path).unwrap(),a_bytes);
        assert_eq!(fs::read(b_path).unwrap(),b_bytes);
        drop(restore);
        assert!(git(&["status","--porcelain"]).stdout.is_empty());
        assert!(lake().status.success(),"restore the original Lean artifact after the drill");
        println!("Fresh B receipt rechecked; both histories and pins preserved. Audit source restored.");
    }

    #[test]
    #[ignore = "requires a separate checkout and the viewer's pinned Lean toolchain"]
    fn registered_handoff_external_checkout() {
        use std::fs;
        let manifest = std::path::PathBuf::from(env::var_os("SIGNAL_Y_REGISTERED_DONOR_MANIFEST")
            .expect("absolute path to the example manifest in a separate checkout"));
        let app_for_manifest = |path: &Path| {
            let mut app = App::new();
            app.focus = 2;
            app.key(K::Char('a'),KeyModifiers::NONE);
            app.key(K::Char('o'),KeyModifiers::NONE);
            for c in path.to_str().unwrap().chars() { app.key(K::Char(c),KeyModifiers::NONE); }
            app.key(K::Enter,KeyModifiers::NONE);
            let model = app.repo_layers.as_ref().expect(&app.status);
            assert!(model.gate().is_none(),"{:?}",model.witness);
            assert_ne!(model.root,repo_root().canonicalize().unwrap());
            let count = model.sources.len();
            for _ in 0..=count { app.key(K::Enter,KeyModifiers::NONE); }
            let reply = app.pending.take().expect(&app.status).recv_timeout(Duration::from_secs(90)).unwrap();
            app.accept(reply);
            app.cancellation = None;
            app
        };
        let source = "SignalY/ProjectionBoundary.lean";
        let donor = manifest.parent().unwrap();
        let before = fs::read(donor.join(source)).unwrap();
        let trusted = fs::read(repo_root().join(source)).unwrap();
        let mut positive = app_for_manifest(&manifest);
        assert!(positive.repo_layers.as_ref().unwrap().registered_verdict.as_ref().expect(&positive.status).external_evidence);
        let mut out = Vec::new();
        paint(&mut positive,&mut out,110,34).unwrap();
        assert!(String::from_utf8(out).unwrap().contains("EXTERNAL EVIDENCE MATCHED"));
        assert!(positive.step_pins.is_empty());

        let stamp = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos();
        let sandbox = env::temp_dir().join(format!("signal-y-donor-{}-{stamp}",std::process::id()));
        fs::create_dir(&sandbox).unwrap();
        fs::create_dir(sandbox.join("SignalY")).unwrap();
        let copied = sandbox.join("handoff.tsv");
        fs::copy(repo_root().join("proof-view-shared-parent.tsv"),&copied).unwrap();
        fs::write(sandbox.join("lean-toolchain"),"not-a-toolchain\n").unwrap();
        fs::write(sandbox.join("lakefile.lean"),"not a Lake configuration\n").unwrap();
        fs::write(sandbox.join(source),&before).unwrap();
        let isolated = app_for_manifest(&copied);
        assert!(isolated.repo_layers.as_ref().unwrap().registered_verdict.is_some(),"{}",isolated.status);
        let mut altered = before.clone();
        altered.extend_from_slice(b"\n-- Changed elsewhere without changing the proof header.\n");
        fs::write(sandbox.join(source),&altered).unwrap();
        let rejected = app_for_manifest(&copied);
        fs::remove_dir_all(&sandbox).unwrap();
        assert!(rejected.repo_layers.as_ref().unwrap().registered_verdict.is_none());
        assert!(rejected.status.contains("no Lean check was run"),"{}",rejected.status);
        assert_eq!(fs::read(donor.join(source)).unwrap(),before);
        assert_eq!(fs::read(repo_root().join(source)).unwrap(),trusted);
        println!("Separate checkout verified; invalid donor toolchain was ignored; modified source was gated.");
    }


    #[test]
    fn held_result_discovers_only_supported_pins() {
        use std::fs;
        let stamp = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos();
        let root = env::temp_dir().join(format!("signal-y-result-{}-{stamp}",std::process::id()));
        fs::create_dir(&root).unwrap();
        let unknown = "The blue witness was recorded.";
        fs::write(root.join("README.md"),format!("Observed: {unknown}\n")).unwrap();
        fs::write(root.join("VERIFICATION.md"),format!("{unknown}\n{unknown}\n")).unwrap();
        let from = |result: &str| RepoLayers::from_result(&RepoIntake {
            result:result.into(),checkout:root.to_str().unwrap().into(),edit_checkout:false,
        }).unwrap();
        let matched = from(unknown);
        assert_eq!(matched.result,unknown);
        assert_eq!(matched.sources.len(),1,"Ambiguous wording must not create a pin.");
        assert_eq!(matched.sources[0].1,"README.md");
        assert!(matched.registered.is_none());
        let missing = from("No witness was retained for this result.");
        assert!(missing.sources.is_empty() && missing.registered.is_none());
        let known = from("A shared projected image need not have a shared original witness.");
        assert!(known.registered.is_none() && known.discovery_gate.unwrap().contains("missing or ambiguous"));
        fs::remove_dir_all(root).unwrap();
    }


    #[test]
    fn saved_containers_retain_witnesses_and_keep_gates() {
        use std::fs;
        let stamp = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos();
        let checkout = env::temp_dir().join(format!("signal-y-saved-layer-{}-{stamp}",std::process::id()));
        fs::create_dir(&checkout).unwrap();
        let result = "A witness was recorded here.";
        fs::write(checkout.join("README.md"),format!("Original observation:\t{result}\n")).unwrap();
        let build = |input: &str| RepoLayers::from_result(&RepoIntake {
            result:input.into(),checkout:checkout.to_str().unwrap().into(),edit_checkout:false,
        }).unwrap();
        let mut model = build(result);
        model.cursor = model.sources.len();
        let file = repo_container_archive::save(&model).unwrap();
        let original = fs::read(&file).unwrap();
        fs::write(checkout.join("README.md"),format!("Changed observation:\t{result}\n")).unwrap();
        let saved = RepoLayers::from_manifest(file.file_name().unwrap().to_str().unwrap(),None).unwrap();
        assert!(saved.reopened && !saved.has_prior_check && saved.registered_verdict.is_none());
        assert_eq!(saved.result,result);
        assert_eq!(saved.cursor,model.cursor);
        assert_eq!(saved.witness,model.witness);
        assert!(saved.gate().unwrap().contains("Source pin changed"));
        assert_eq!(fs::read(&file).unwrap(),original);
        assert!(repo_container_archive::open(&String::from_utf8(original).unwrap()
            .replace("prior_check=none","prior_check=gated")).is_err());
        fs::remove_file(file).unwrap();

        let empty = build("No evidence exists in the inspected docs.");
        assert!(empty.sources.is_empty());
        let file = repo_container_archive::save(&empty).unwrap();
        let reopened = RepoLayers::from_manifest(file.to_str().unwrap(),None).unwrap();
        assert!(reopened.sources.is_empty() && reopened.registered.is_none() && reopened.reopened);
        fs::remove_dir_all(&checkout).unwrap();
        assert!(reopened.gate().unwrap().contains("unavailable"));
        fs::remove_file(file).unwrap();
    }

    #[test]
    #[ignore = "requires the viewer's pinned Lean toolchain and built imports"]
    fn held_result_runs_through_windows_viewer() {
        let result = "A shared projected image need not have a shared original witness.";
        let mut app = App::new();
        app.focus = 2;
        let key = |app: &mut App, code| assert!(app.key(code,KeyModifiers::NONE));
        key(&mut app,K::Char('a'));
        key(&mut app,K::Char('n'));
        for c in result.chars() { key(&mut app,K::Char(c)); }
        let donor = env::var("SIGNAL_Y_RESULT_DONOR").ok();
        if let Some(checkout) = &donor {
            key(&mut app,K::Tab);
            for c in checkout.chars() { key(&mut app,K::Char(c)); }
        }
        key(&mut app,K::Enter);
        assert!(app.pending.is_none(),"Making suggestions must not run Lean.");
        let model = app.repo_layers.as_ref().expect(&app.status);
        assert_eq!(model.result,result);
        assert!(model.generated);
        assert!(model.sources.iter().any(|(_,path,_)|path=="SIGNAL-Y.md"));
        assert_eq!(model.sources.last().unwrap().1,"SignalY/ProjectionBoundary.lean");
        let count = model.sources.len();
        for _ in 0..=count { key(&mut app,K::Enter); }
        let verdict = app.pending.take().expect(&app.status).recv_timeout(Duration::from_secs(90)).unwrap();
        app.accept(verdict);
        let checked = app.repo_layers.as_ref().unwrap().registered_verdict.as_ref().expect(&app.status);
        assert_eq!(checked.external_evidence,donor.is_some());
        assert!(app.step_pins.is_empty());
        println!("Held wording produced a documented source pin and a Lean pin, then checked the exact declaration.");
        key(&mut app,K::Char('e'));
        let basename = app.status.strip_prefix("Saved container: ").expect(&app.status).to_owned();
        let file = repo_container_archive::saved_path(&basename).unwrap();
        let original = std::fs::read(&file).unwrap();
        let mut restored = App::new();
        restored.focus = 2;
        key(&mut restored,K::Char('a'));
        key(&mut restored,K::Char('o'));
        for c in basename.chars() { key(&mut restored,K::Char(c)); }
        key(&mut restored,K::Enter);
        let state = restored.repo_layers.as_ref().expect(&restored.status);
        assert!(state.reopened && state.has_prior_check && state.registered_verdict.is_none());
        assert!(restored.pending.is_none() && restored.step_pins.is_empty());
        assert_eq!(state.witness,app.repo_layers.as_ref().unwrap().witness);
        assert_eq!(state.cursor,count);
        let mut out = Vec::new();
        paint(&mut restored,&mut out,110,34).unwrap();
        let output = String::from_utf8(out).unwrap();
        assert!(output.contains("Historical Lean check, not rechecked") && !output.contains("PROVED:"));
        key(&mut restored,K::Enter);
        let reply = restored.pending.take().expect(&restored.status).recv_timeout(Duration::from_secs(90)).unwrap();
        restored.accept(reply);
        assert!(restored.repo_layers.as_ref().unwrap().registered_verdict.is_some(),"{}",restored.status);
        assert_eq!(std::fs::read(&file).unwrap(),original);
        std::fs::remove_file(file).unwrap();
        println!("Reopened at the saved handoff with history only; a separate Enter ran Lean again.");
    }


    #[test]
    #[ignore = "requires Lean and the prebuilt eventuality import"]
    fn withheld_replay_stops_before_the_selected_move() {
        let input = eventuality::Inputs { source:202, pin:1, budget:3, width:5 };
        let run = eventuality::run(input,&AtomicBool::new(false)).unwrap();
        let file = run.receipt.clone();
        let original = std::fs::read(&file).unwrap();
        let mut app = App::new();
        app.accept(Ok(Reply::ReverseMove(run,Some(2))));
        app.key(K::Char('g'),KeyModifiers::NONE);
        let result = app.pending.take().unwrap().recv_timeout(Duration::from_secs(30)).unwrap();
        app.cancellation = None;
        app.accept(result);
        let expected = "GATED at move 2 (withheld). Checked prefix: 202 -> 40.";
        assert_eq!(app.status,expected);
        assert_eq!(app.reverse_trace.as_ref().unwrap().current(),(13,3));
        assert_eq!(app.reverse_trace.as_ref().unwrap().steps().len(),3);
        assert!(app.step_pins.is_empty());
        assert_eq!(std::fs::read(&file).unwrap(),original);
        let mut frame = Vec::new();
        paint(&mut app,&mut frame,110,34).unwrap();
        assert!(String::from_utf8(frame).unwrap().contains(expected));
        println!("{expected}");
        app.key(K::Left,KeyModifiers::NONE);
        assert!(!app.status.starts_with("GATED at move"));
        std::fs::remove_file(file).unwrap();
    }

    #[test]
    #[ignore = "requires Lean and the prebuilt signed window module"]
    fn signed_intake_keeps_integers_and_word_codes_separate() {
        let mut app = App::new();
        for (input,candidate,word,projected,formed,compatible) in [
            ("signed 81 0 0",0,121,0,false,[-81,0,81]),
            ("signed 81 1 81",81,202,0,false,[-80,1,82]),
            ("signed -81 0 -81",-81,40,0,true,[-81,0,81]),
            ("signed -121 -40 -121",-121,0,-40,true,[-121,-40,41]),
            ("signed 121 40 40",40,161,40,false,[-41,40,121]),
            ("signed 81 0 81",81,202,0,true,[-81,0,81]),
        ] {
            app.key(K::Char('d'),KeyModifiers::NONE);
            assert!(matches!(app.file_prompt,Some((BundleFile::CheckWitness,_))));
            // Start from an explicit signed intake line, as pasted by a user.
            app.file_prompt=Some((BundleFile::CheckWitness,input.into()));
            app.key(K::Enter,KeyModifiers::NONE);
            let result=app.pending.take().unwrap().recv_timeout(Duration::from_secs(30)).unwrap();
            app.cancellation=None;
            app.accept(result);
            let Some((signed_window::Display::Witness(receipt),_))=app.signed_visible.as_ref() else {
                panic!("{}",app.status);
            };
            assert_eq!((receipt.input.candidate,receipt.candidate_word,receipt.projected,receipt.formed),(candidate,word,projected,formed));
            assert_eq!(receipt.compatible,compatible);
            let mut frame=Vec::new();
            paint(&mut app,&mut frame,110,34).unwrap();
            let frame=String::from_utf8(frame).unwrap();
            assert!(frame.contains(&format!("Candidate integer {candidate}  |  width-5 word code {word}")));
            assert!(frame.contains(if formed {"PROVED: Signed witness"} else {"GATED:"}));
            let [low,mid,high]=compatible;
            let list=format!("Compatible with held parent: {low}, {mid}, {high}");
            assert!(frame.contains(&list));
            assert!(frame.contains("Compatibility alone is not exact membership."));
            println!("{list}");
            assert!(app.step_pins.is_empty());
            println!("{input}: candidate {candidate}, word {word}, parent {projected}, formed {formed}");
        }
        // The last request left a retained source in the display. A parent-only
        // request must not inherit it or establish any new pin.
        for (query,compatible) in [("signed-parent 0 | no witness",[-81,0,81]),
            ("signed-parent -40",[-121,-40,41]),("signed-parent 40",[-41,40,121])] {
            app.key(K::Char('d'),KeyModifiers::NONE);
            assert!(matches!(app.file_prompt,Some((BundleFile::CheckWitness,_))));
            app.file_prompt=Some((BundleFile::CheckWitness,query.into()));
            app.key(K::Enter,KeyModifiers::NONE);
            let result=app.pending.take().unwrap().recv_timeout(Duration::from_secs(30)).unwrap();
            app.cancellation=None;
            app.accept(result);
            let Some((signed_window::Display::ParentOnly(receipt),note))=app.signed_visible.as_ref() else {
                panic!("{}",app.status);
            };
            assert_eq!(receipt.compatible,compatible);
            if query.contains('|') { assert_eq!(note.as_deref().map(str::trim),Some("no witness")); }
            let mut frame=Vec::new();
            paint(&mut app,&mut frame,110,34).unwrap();
            let frame=String::from_utf8(frame).unwrap();
            assert!(frame.contains("Retained source: none supplied"));
            assert!(frame.contains("GATED: No exact witness supplied. No flat formed."));
            assert!(!frame.contains("PROVED: Signed witness"));
            assert!(!frame.contains("Retained integer A="));
            assert!(app.step_pins.is_empty());
            println!("{query}: GATED NO WITNESS, compatible {compatible:?}");
        }
        app.key(K::Esc,KeyModifiers::NONE);
        assert!(app.signed_visible.is_none());
    }

    #[test]
    #[ignore = "requires Lean and the prebuilt signed fiber import"]
    fn signed_parent_archive_reopens_gated_without_rewriting() {
        let mut app=App::new();
        let finish=|app: &mut App| {
            let result=app.pending.take().unwrap().recv_timeout(Duration::from_secs(30)).unwrap();
            app.cancellation=None;
            app.accept(result);
        };
        app.check_witness("signed-parent 0 | original note").unwrap();
        finish(&mut app);
        app.key(K::Char('s'),KeyModifiers::NONE);
        let name=app.status.strip_prefix("Saved ").expect(&app.status).to_owned();
        let saved=repo_root().join(".lake/build/proof-view").join(&name);
        let original=std::fs::read(&saved).unwrap();
        let changed=saved.with_extension("changed.syparent");
        let altered=String::from_utf8(original.clone()).unwrap().replace("GATED|NO_WITNESS","FORMED|81|0");
        std::fs::write(&changed,altered.as_bytes()).unwrap();
        // Begin with an admitted witness in the same UI, then reopen from Y.
        app.check_witness("signed 81 0 81").unwrap();
        finish(&mut app);
        assert!(matches!(&app.signed_visible,Some((signed_window::Display::Witness(r),_)) if r.formed));
        for input in [changed.file_name().unwrap().to_str().unwrap(),&name] {
            app.key(K::Char('y'),KeyModifiers::NONE);
            assert!(matches!(app.file_prompt,Some((BundleFile::OpenWitnessReceipt,_))));
            app.file_prompt=Some((BundleFile::OpenWitnessReceipt,input.into()));
            app.key(K::Enter,KeyModifiers::NONE);
            finish(&mut app);
            if input!=name {
                assert!(app.fault);
                assert!(matches!(&app.signed_visible,Some((signed_window::Display::Witness(r),_)) if r.formed));
            }
        }
        let Some((signed_window::Display::ParentOnly(r),note))=&app.signed_visible else {panic!("{}",app.status)};
        assert_eq!((r.parent,r.compatible),(0,[-81,0,81]));
        assert_eq!(note.as_deref().map(str::trim),Some("original note"));
        assert!(app.status.contains("Reopened and rechecked in Lean"));
        let mut frame=Vec::new();
        paint(&mut app,&mut frame,110,34).unwrap();
        let frame=String::from_utf8(frame).unwrap();
        assert!(frame.contains("GATED: No exact witness supplied. No flat formed."));
        assert!(!frame.contains("PROVED: Signed witness"));
        assert!(app.step_pins.is_empty());
        assert_eq!(std::fs::read(&saved).unwrap(),original);
        assert_eq!(std::fs::read(&changed).unwrap(),altered.as_bytes());
        std::fs::remove_file(saved).unwrap();
        std::fs::remove_file(changed).unwrap();
        println!("PARENT ARCHIVE PASSED: fresh Lean gate unchanged; added witness rejected.");
    }

    #[test]
    #[ignore = "requires Lean and the prebuilt nested gate import"]
    fn standalone_outer_receipt_stays_gated_without_a_loaded_route() {
        let standard = repo_root().join("tools/proof-view/nested-outer-example.syouter");
        let bytes = std::fs::read(&standard).unwrap();
        let dir = repo_root().join(".lake/build/proof-view").join(format!("outer-drill-{}",std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let wrong = dir.join("different-projection.syouter");
        let added = dir.join("added-source.syouter");
        let text = std::str::from_utf8(&bytes).unwrap();
        std::fs::write(&wrong,text.replace("OUTER|3|13","OUTER|3|14")).unwrap();
        std::fs::write(&added,format!("{text}SOURCE|5|202\n")).unwrap();
        for (path,expected) in [
            (&standard,None),
            (&wrong,Some("the outer observation does not match the projection")),
            (&added,Some("Expected only middle and outer observations")),
        ] {
            let before=std::fs::read(path).unwrap();
            let mut app=App::new();
            app.key(K::Char('y'),KeyModifiers::NONE);
            assert!(matches!(app.file_prompt,Some((BundleFile::OpenWitnessReceipt,_))));
            for c in path.to_str().unwrap().chars() { app.key(K::Char(c),KeyModifiers::NONE); }
            app.key(K::Enter,KeyModifiers::NONE);
            let result=app.pending.take().unwrap().recv_timeout(Duration::from_secs(45)).unwrap();
            app.cancellation=None;
            app.accept(result);
            if let Some(reason)=expected {
                assert!(app.fault && app.status.contains(reason),"{}",app.status);
                assert!(app.nested_outer_visible.is_none());
            } else {
                let pair=app.nested_outer_visible.as_ref().expect(&app.status);
                assert_eq!((pair.mid_width,pair.middle,pair.outer_width,pair.outer),(4,40,3,13));
                let mut frame=Vec::new();
                paint(&mut app,&mut frame,110,34).unwrap();
                let frame=String::from_utf8(frame).unwrap();
                assert!(frame.contains("40 -> 13 (width 4 -> 3)"));
                assert!(frame.contains("GATED: Inner witness missing. No flat formed."));
                assert!(!frame.contains("PROVED"));
                app.key(K::Esc,KeyModifiers::NONE);
                assert!(app.nested_outer_visible.is_none());
            }
            assert!(app.reverse_trace.is_none() && app.eventual_run.is_none());
            assert!(app.step_pins.is_empty());
            assert_eq!(std::fs::read(path).unwrap(),before);
            println!("{}: {}",path.file_name().unwrap().to_string_lossy(),app.status);
        }
        std::fs::remove_file(wrong).unwrap();
        std::fs::remove_file(added).unwrap();
        std::fs::remove_dir(dir).unwrap();
    }

    #[test]
    #[ignore = "requires Lean and the prebuilt nested gate import"]
    fn saved_join_recovers_same_receipt_in_fresh_viewer() {
        let fixture=repo_root().join("tools/proof-view/nested-outer-example.syouter");
        let input=eventuality::Inputs{source:202,pin:1,budget:2,width:5};
        let cancel=AtomicBool::new(false);
        let route=eventuality::run(input,&cancel).unwrap();
        let other=eventuality::run(eventuality::Inputs{source:121,..input},&cancel).unwrap();
        let outer_bytes=std::fs::read(&fixture).unwrap();
        let inner_bytes=std::fs::read(&route.receipt).unwrap();
        let alternate=std::fs::read(&other.receipt).unwrap();
        let directory=repo_root().join(".lake/build/proof-view").join(format!("nested-address-drill-{}",std::process::id()));
        std::fs::create_dir_all(&directory).unwrap();
        let addressed=directory.join("exact-inner.txt");
        std::fs::write(&addressed,&inner_bytes).unwrap();
        let send=|app:&mut App,key:char,path:&Path| {
            app.key(K::Char(key),KeyModifiers::NONE);
            for c in path.to_str().unwrap().chars() { app.key(K::Char(c),KeyModifiers::NONE); }
            app.key(K::Enter,KeyModifiers::NONE);
            let result=app.pending.take().unwrap().recv_timeout(Duration::from_secs(75)).unwrap();
            app.cancellation=None;
            app.accept(result);
        };
        let mut app=App::new();
        send(&mut app,'y',&fixture);
        send(&mut app,'i',&addressed);
        assert!(app.nested_inner_attached.is_some(),"{}",app.status);
        app.key(K::Char('s'),KeyModifiers::NONE);
        let archive=repo_root().join(".lake/build/proof-view")
            .join(app.status.strip_prefix("Saved ").expect(&app.status));
        let archive_bytes=std::fs::read(&archive).unwrap();
        drop(app);
        for (state,expected) in [
            ("present",None),
            ("substituted",Some("inner receipt digest does not match")),
            ("missing",Some("unavailable receipt address")),
        ] {
            match state {
                "substituted"=>std::fs::write(&addressed,&alternate).unwrap(),
                "missing"=>std::fs::remove_file(&addressed).unwrap(),
                _=>{},
            }
            let mut fresh=App::new();
            send(&mut fresh,'y',&archive);
            if let Some(reason)=expected {
                assert!(fresh.fault && fresh.status.contains(reason),"{}",fresh.status);
                assert!(fresh.nested_outer_visible.is_none() && fresh.nested_inner_attached.is_none());
            } else {
                let r=fresh.nested_inner_attached.as_ref().expect(&fresh.status);
                assert_eq!((r.source,r.receipt.as_str()),(202,"exact-inner.txt"));
                let mut frame=Vec::new();
                paint(&mut fresh,&mut frame,110,34).unwrap();
                assert!(String::from_utf8(frame).unwrap().contains("PROVED: Nested finite flat 202 -> 40 -> 13"));
            }
            assert!(fresh.reverse_trace.is_none() && fresh.eventual_run.is_none() && fresh.step_pins.is_empty());
            assert_eq!(std::fs::read(&archive).unwrap(),archive_bytes);
            assert_eq!(std::fs::read(&fixture).unwrap(),outer_bytes);
            assert_eq!(std::fs::read(&route.receipt).unwrap(),inner_bytes);
            assert_eq!(std::fs::read(&other.receipt).unwrap(),alternate);
            println!("{state}: {}",fresh.status);
        }
        std::fs::remove_file(archive).unwrap();
        std::fs::remove_file(route.receipt).unwrap();
        std::fs::remove_file(other.receipt).unwrap();
        std::fs::remove_dir(directory).unwrap();
    }

    #[test]
    #[ignore = "requires Lean and the prebuilt nested gate import"]
    fn separate_inner_receipt_closes_exact_outer_pair_read_only() {
        let fixture=repo_root().join("tools/proof-view/nested-outer-example.syouter");
        let outer_before=std::fs::read(&fixture).unwrap();
        let cancel=AtomicBool::new(false);
        let input=eventuality::Inputs {source:202,pin:1,budget:2,width:5};
        let good=eventuality::run(input,&cancel).unwrap();
        let alternate=eventuality::run(eventuality::Inputs {source:121,..input},&cancel).unwrap();
        let wrong=eventuality::run(eventuality::Inputs {budget:1,..input},&cancel).unwrap();
        let saved=[&good,&alternate,&wrong].map(|run| std::fs::read(&run.receipt).unwrap());
        for run in [&good,&alternate] {
            let eventuality::Outcome::Reached(steps)=&run.outcome else {panic!("expected bounded route")};
            assert_eq!((steps[0].from,steps[0].to,steps[0].to_width),(run.input.source,40,4));
            assert!(!steps.iter().any(|s|(s.from,s.to)==(40,13)));
        }
        let finish=|app:&mut App| {
            let result=app.pending.take().unwrap().recv_timeout(Duration::from_secs(60)).unwrap();
            app.cancellation=None;
            app.accept(result);
        };
        let enter=|app:&mut App,path:&Path| {
            for c in path.to_str().unwrap().chars() { app.key(K::Char(c),KeyModifiers::NONE); }
            app.key(K::Enter,KeyModifiers::NONE);
            finish(app);
        };
        let mut app=App::new();
        app.key(K::Char('y'),KeyModifiers::NONE);
        enter(&mut app,&fixture);
        assert!(app.nested_outer_visible.is_some() && app.nested_inner_attached.is_none());
        for (run,expected) in [(&good,Some(202)),(&alternate,Some(121)),(&good,Some(202)),(&wrong,None)] {
            app.key(K::Char('i'),KeyModifiers::NONE);
            assert!(matches!(app.file_prompt,Some((BundleFile::AttachNestedInner,_))));
            enter(&mut app,&run.receipt);
            let mut frame=Vec::new();
            paint(&mut app,&mut frame,110,34).unwrap();
            let frame=String::from_utf8(frame).unwrap();
            assert!(frame.contains("40 -> 13 (width 4 -> 3)"));
            if let Some(source)=expected {
                let r=app.nested_inner_attached.as_ref().expect(&app.status);
                let other=if source==202 {121} else {202};
                assert_eq!((r.source,r.held),(source,1));
                assert_eq!(Some(r.receipt.as_str()),run.receipt.file_name().and_then(|n|n.to_str()));
                assert!(frame.contains(&format!("PROVED: Nested finite flat {source} -> 40 -> 13")));
                assert!(!frame.contains(&format!("PROVED: Nested finite flat {other} -> 40 -> 13")));
            } else {
                assert!(app.status.contains("exact middle word and width"),"{}",app.status);
                assert!(app.nested_inner_attached.is_none());
                assert!(!frame.contains("PROVED"));
            }
            assert!(app.reverse_trace.is_none() && app.eventual_run.is_none());
            assert!(app.step_pins.is_empty());
            for (receipt,original) in [&good,&alternate,&wrong].into_iter().zip(&saved) {
                assert_eq!(&std::fs::read(&receipt.receipt).unwrap(),original);
            }
            assert_eq!(std::fs::read(&fixture).unwrap(),outer_before);
            println!("source {}, budget {}: {}",run.input.source,run.input.budget,app.status);
        }
        app.key(K::Esc,KeyModifiers::NONE);
        assert!(app.nested_outer_visible.is_none() && app.nested_inner_attached.is_none());
        app.key(K::Char('y'),KeyModifiers::NONE);
        enter(&mut app,&fixture);
        assert!(app.nested_outer_visible.is_some() && app.nested_inner_attached.is_none());
        let mut frame=Vec::new();
        paint(&mut app,&mut frame,110,34).unwrap();
        let frame=String::from_utf8(frame).unwrap();
        assert!(frame.contains("GATED: Inner witness missing. No flat formed."));
        assert!(!frame.contains("PROVED"));
        assert_eq!(std::fs::read(&fixture).unwrap(),outer_before);
        std::fs::remove_file(alternate.receipt).unwrap();
        std::fs::remove_file(good.receipt).unwrap();
        std::fs::remove_file(wrong.receipt).unwrap();
    }

    #[test]
    #[ignore = "requires Lean and the prebuilt nested gate import"]
    fn reverse_nested_pairs_keep_both_witnesses() {
        for source in [202,121] {
            let input = eventuality::Inputs { source, pin:1, budget:3, width:5 };
            let run = eventuality::run(input,&AtomicBool::new(false)).unwrap();
            let file = run.receipt.clone();
            let original = std::fs::read(&file).unwrap();
            let mut app = App::new();
            app.accept(Ok(Reply::ReverseMove(run,Some(2))));
            for (candidate,expected) in [
                ("missing","GATED: 40 -> 13 lacks the inner witness. No flat formed."),
                ("67","GATED: 67 cannot replace retained 40. No nested flat formed."),
                ("40",&format!("PROVED: Nested finite flat {source} -> 40 -> 13.")),
            ] {
                app.key(K::Char('n'),KeyModifiers::NONE);
                assert!(matches!(app.file_prompt,Some((BundleFile::RecheckNested,_))));
                for c in candidate.chars() { app.key(K::Char(c),KeyModifiers::NONE); }
                app.key(K::Enter,KeyModifiers::NONE);
                let result = app.pending.take().unwrap().recv_timeout(Duration::from_secs(30)).unwrap();
                app.cancellation = None;
                app.accept(result);
                assert_eq!(app.status,expected);
                let trace = app.reverse_trace.as_ref().unwrap();
                assert_eq!(trace.current(),(13,3));
                assert_eq!(trace.steps()[0].from,source);
                assert_eq!(trace.steps()[1].from,40);
                assert_eq!(std::fs::read(&file).unwrap(),original);
                assert!(app.step_pins.is_empty());
                let mut frame = Vec::new();
                paint(&mut app,&mut frame,110,34).unwrap();
                assert!(String::from_utf8(frame).unwrap().contains(expected));
                println!("Locked source {source}: {expected}");
            }
            app.key(K::Left,KeyModifiers::NONE);
            assert_eq!(app.reverse_trace.as_ref().unwrap().current(),(40,4));
            assert!(!app.status.starts_with("PROVED: Nested"));
            std::fs::remove_file(file).unwrap();
        }
    }

    #[test]
    #[ignore = "requires Lean and the prebuilt eventuality import"]
    fn reverse_candidate_cannot_replace_the_retained_word() {
        let input = eventuality::Inputs { source:202, pin:1, budget:3, width:5 };
        let run = eventuality::run(input,&AtomicBool::new(false)).unwrap();
        let file = run.receipt.clone();
        let receipt = std::fs::read(&file).unwrap();
        let mut app = App::new();
        app.accept(Ok(Reply::ReverseMove(run,Some(1))));
        for (candidate,expected) in [
            ("121","GATED: 121 is not the retained source 202. No flat formed."),
            ("202","PROVED: Retained 202 -> 40 forms this finite flat."),
        ] {
            app.key(K::Char('x'),KeyModifiers::NONE);
            assert!(matches!(app.file_prompt,Some((BundleFile::RecheckReverseCandidate,_))));
            for c in candidate.chars() { app.key(K::Char(c),KeyModifiers::NONE); }
            app.key(K::Enter,KeyModifiers::NONE);
            let result = app.pending.take().unwrap().recv_timeout(Duration::from_secs(30)).unwrap();
            app.cancellation = None;
            app.accept(result);
            assert_eq!(app.status,expected);
            let trace = app.reverse_trace.as_ref().unwrap();
            assert_eq!(trace.current(),(40,4));
            assert_eq!(trace.back_step().unwrap().1.from,202);
            assert_eq!(std::fs::read(&file).unwrap(),receipt);
            assert!(app.step_pins.is_empty());
            let mut frame = Vec::new();
            paint(&mut app,&mut frame,110,34).unwrap();
            assert!(String::from_utf8(frame).unwrap().contains(expected));
            println!("{expected}");
        }
        app.key(K::Left,KeyModifiers::NONE);
        assert_eq!(app.reverse_trace.as_ref().unwrap().current(),(202,5));
        assert!(!app.status.starts_with("PROVED: Retained"));
        std::fs::remove_file(file).unwrap();
    }



    #[test]
    #[ignore = "requires Lean and the prebuilt ProofViewEventuality import"]
    fn live_witness_gate_forms_only_the_checked_layer() {
        use crossterm::event::KeyCode as K;
        for (input, candidates, expected) in [
            ("1 none", &[1,4,7][..], "GATED: No witness supplied. No flat formed."),
            ("1 none 1", &[1][..], "GATED: No witness supplied. No flat formed."),
            ("1 parity 0", &[1,7][..], "GATED: Witness leaves multiple sources. No flat formed."),
            ("1 high 2 3", &[][..], "GATED: No compatible source. No flat formed."),
            ("1 high 1", &[4][..], "PROVED: Finite flat formed for A=4, B=1."),
        ] {
            let mut app = App::new();
            let key = |app: &mut App, key| {
                app.key(key,crossterm::event::KeyModifiers::NONE);
            };
            // Use the same form submission as an interactive check.
            app.check_witness(input).unwrap();
            let start = std::time::Instant::now();
            while app.pending.is_some() && start.elapsed() < std::time::Duration::from_secs(30) {
                match app.pending.as_ref().unwrap().try_recv() {
                    Ok(result) => {
                        app.pending = None;
                        app.cancellation = None;
                        app.accept(result);
                    }
                    Err(mpsc::TryRecvError::Empty) => {}
                    Err(e) => panic!("{e}"),
                }
                std::thread::sleep(std::time::Duration::from_millis(20));
            }
            let (receipt, _) = app.witness_receipt.as_ref().expect(&app.status);
            assert_eq!(receipt.matches,candidates);
            let mut screen = Vec::new();
            paint(&mut app,&mut screen,110,34).unwrap();
            let frame = String::from_utf8(screen).unwrap();
            assert!(frame.contains(expected),"{input}: {expected}");
            println!("{input}: {expected}");
            key(&mut app,K::Esc);
        }
    }

    #[test]
    #[ignore = "requires Lean and the prebuilt relation recovery imports"]
    fn reviewer_handoff_requires_the_missing_pin() {
        use std::fs;
        let result = "When both encodings are injective, transport preserves and reflects the original relation.";
        let theorem = "SignalY.RelationRecovery.recover_relation";
        let source = "SignalY/RelationRecovery.lean";
        let stamp = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos();
        let donor = env::temp_dir().join(format!("signal-y-review-{}-{stamp}",std::process::id()));
        fs::create_dir(&donor).unwrap();
        fs::create_dir(donor.join("SignalY")).unwrap();
        fs::copy(repo_root().join("SIGNAL-Y.md"),donor.join("SIGNAL-Y.md")).unwrap();
        let keys = |app: &mut App, code| assert!(app.key(code,KeyModifiers::NONE));
        let intake = || {
            let mut app = App::new();
            app.focus = 2;
            keys(&mut app,K::Char('a'));
            keys(&mut app,K::Char('n'));
            for c in result.chars() { keys(&mut app,K::Char(c)); }
            keys(&mut app,K::Tab);
            for c in donor.to_str().unwrap().chars() { keys(&mut app,K::Char(c)); }
            keys(&mut app,K::Enter);
            app
        };
        let frame = |app: &mut App| {
            let mut screen = Vec::new();
            paint(app,&mut screen,110,34).unwrap();
            String::from_utf8(screen).unwrap()
        };
        let save = |app: &mut App| {
            keys(app,K::Char('e'));
            app.status.strip_prefix("Saved container: ").expect(&app.status).to_owned()
        };
        let load = |file: &str| {
            let mut app = App::new();
            app.focus = 2;
            keys(&mut app,K::Char('a'));
            keys(&mut app,K::Char('o'));
            for c in file.chars() { keys(&mut app,K::Char(c)); }
            keys(&mut app,K::Enter);
            app
        };
        let mut missing = intake();
        let state = missing.repo_layers.as_ref().expect(&missing.status);
        assert_eq!(state.result,result);
        assert_eq!(state.sources.len(),1);
        assert_eq!(state.sources[0].1,"SIGNAL-Y.md");
        assert!(state.registered.is_none());
        keys(&mut missing,K::Enter);
        keys(&mut missing,K::Enter);
        assert!(missing.pending.is_none() && missing.fault && frame(&mut missing).contains("GATED"));
        let missing_file = save(&mut missing);

        fs::copy(repo_root().join(source),donor.join(source)).unwrap();
        let mut earlier = load(&missing_file);
        keys(&mut earlier,K::Enter);
        assert!(earlier.pending.is_none() && earlier.fault);
        assert!(earlier.status.contains("not pinned in this saved container"));
        println!("Missing Lean witness gated. Restoring the source did not rewrite the older container.");

        let mut present = intake();
        let state = present.repo_layers.as_ref().expect(&present.status);
        assert_eq!(state.result,result);
        assert_eq!(state.sources.len(),2);
        assert_eq!(state.sources[1].1,source);
        for _ in 0..=state.sources.len() { keys(&mut present,K::Enter); }
        let reply = present.pending.take().expect(&present.status).recv_timeout(Duration::from_secs(90)).unwrap();
        present.accept(reply);
        let output = frame(&mut present);
        assert!(output.contains("PROVED: Exact Lean declaration") && output.contains(theorem));
        assert!(output.contains("Axiom audit: none.") && output.contains("EXTERNAL EVIDENCE MATCHED"));
        let proved_file = save(&mut present);
        let mut history = load(&proved_file);
        let output = frame(&mut history);
        assert!(history.pending.is_none() && !output.contains("PROVED:"));
        assert!(output.contains("Historical Lean check, not rechecked"));
        for name in [missing_file,proved_file] {
            fs::remove_file(repo_container_archive::saved_path(&name).unwrap()).unwrap();
        }
        fs::remove_dir_all(&donor).unwrap();
        println!("Restored Lean witness verified the exact conditional theorem; reopening displayed history only.");
    }

    // Read the sample with a clean App in a separate process. Only the
    // clipboard transport is substituted, so no system clipboard is touched.
    fn windows_walkthrough_reader(checked_only: bool, distinct_moves: bool) {
        use std::fs;
        let sample = std::env::current_dir().unwrap().parent().unwrap().to_path_buf();
        let bundle = sample.join(WALKTHROUGH_BUNDLE);
        let report = sample.join(WALKTHROUGH_REPORT);
        let initial = [fs::read(&bundle).unwrap(),fs::read(&report).unwrap()];
        let original = export::open_reverse_comparison(report.to_str().unwrap()).unwrap();
        let mut rejected = App::new();
        let missing = std::env::current_dir().unwrap().join("missing-pair");
        fs::create_dir(&missing).unwrap();
        let must_reject = |app: &mut App,folder: &Path,message: &str| {
            let err = app.start_walkthrough(folder).unwrap_err();
            assert!(err.contains(message),"{err}");
            assert!(app.pending.is_none() && app.step_pins.is_empty() && app.historical_comparison.is_none());
        };
        must_reject(&mut rejected,&missing,WALKTHROUGH_BUNDLE);
        fs::copy(&bundle,missing.join(WALKTHROUGH_BUNDLE)).unwrap();
        must_reject(&mut rejected,&missing,WALKTHROUGH_REPORT);
        let inputs = original.inputs.unwrap();
        let mut altered = inputs.clone();
        let edge = altered[0].lines().find(|row|row.starts_with("edge=[")).unwrap().to_owned();
        altered[0] = altered[0].replacen(&edge,"edge=[body] Demo.UnrelatedStarterEdge",1);
        let other = export::save_reverse_comparison(&eventuality::ReversePathComparison {
            summary:String::new(),report:original.report,inputs:altered,
        }).unwrap();
        let wrong_report = missing.join(WALKTHROUGH_REPORT);
        fs::rename(other,&wrong_report).unwrap();
        must_reject(&mut rejected,&missing,"Starter and report do not match");
        rejected.walkthrough_report = Some((wrong_report.to_str().unwrap().to_owned(),inputs));
        assert!(rejected.read_comparison_report(wrong_report.to_str().unwrap()).err().unwrap().contains("changed after startup"));

        let mut app = App::new();
        assert!(app.bundles.is_empty() && app.step_pins.is_empty() && app.reverse_trace.is_none());
        let key = |app: &mut App,code| assert!(app.key(code,KeyModifiers::NONE));
        let flush = |app: &mut App| {
            if let Some(rx) = app.pending.take() {
                loop {
                    let reply = rx.recv_timeout(Duration::from_secs(90)).unwrap();
                    let done = !matches!(reply,Ok(Reply::Progress(_)));
                    app.accept(reply);
                    if done {break;}
                }
                app.cancellation = None;
            }
        };
        let frame = |app: &mut App| {
            let mut out = Vec::new();
            paint(app,&mut out,110,34).unwrap();
            String::from_utf8(out).unwrap()
        };
        // Each guided action must be visible at the viewer's minimum size.
        let cue = |app: &mut App,code: K,modifiers: KeyModifiers,label: &str| {
            let mut small = Vec::new();
            paint(app,&mut small,85,21).unwrap();
            assert!(String::from_utf8(small).unwrap().contains(label),"missing on-screen cue: {label}");
            assert!(app.key(code,modifiers));
        };
        // Exercise a worker failure without altering the real compiled artifact.
        let mut gated = App::new();
        gated.walkthrough_check = Some(("report.txt".into(),["held".into(),"pasted".into()]));
        gated.accept(Ok(Reply::Progress("Checking starter".into())));
        assert!(gated.walkthrough_check.is_some() && gated.walkthrough_verdict.is_none());
        gated.accept(Err("Lean worker ended without a result.".into()));
        let failed = frame(&mut gated);
        assert!(failed.contains("STARTER RECHECK | GATED"));
        assert!(failed.contains("Lean worker ended without a result."));
        assert!(gated.step_pins.is_empty() && gated.walkthrough_report.is_none());
        key(&mut gated,K::Enter);
        assert!(gated.walkthrough_verdict.is_none() && gated.historical_comparison.is_none());

        let mut cancelled = App::new();
        cancelled.start_walkthrough(&sample).unwrap();
        key(&mut cancelled,K::Esc);
        assert!(cancelled.pending.is_none() && cancelled.step_pins.is_empty() && cancelled.walkthrough_review.is_none());

        app.start_walkthrough(&sample).unwrap();
        assert!(app.pending.is_none() && app.historical_comparison.is_none() && app.step_pins.is_empty());
        let review = frame(&mut app);
        assert!(review.contains("RECORDS MATCH | LEAN NOT RUN"));
        assert!(review.contains("Held receipt: B=1 A=202") && review.contains("Forward step 2: 40 -> 1"));
        assert!(review.contains("Exact labeled dependency path:") && review.contains("Recorded Lean artifact SHA-256:"));
        fs::write(sample.join("00-pairing-review.ansi"),&review).unwrap();
        cue(&mut app,K::Enter,KeyModifiers::NONE,"ENTER recheck starter in Lean");
        assert!(app.pending.is_some() && app.historical_comparison.is_none());
        assert!(app.step_pins.is_empty(),"no pending bundle may be shown as checked");
        flush(&mut app);
        assert!(!app.fault && app.status.contains("attached moves rechecked in Lean"),"{}",app.status);
        let verdict = frame(&mut app);
        assert!(verdict.contains("STARTER LEAN RECHECK | PASSED"));
        assert!(verdict.contains("Historical report: not opened or rechecked."));
        assert!(app.historical_comparison.is_none() && app.pending.is_none());
        assert!(!app.step_pins.is_empty());
        fs::write(sample.join("01-starter-verdict.ansi"),verdict).unwrap();
        key(&mut app,K::Char('o'));
        assert!(app.file_prompt.is_none() && app.walkthrough_verdict.is_some());
        cue(&mut app,K::Enter,KeyModifiers::NONE,"ENTER open checked bundle");
        let target = app.walkthrough_move_row().unwrap();
        assert!(app.rows()[target].1.starts_with("MOVE B=1 | A=202"));
        assert_eq!(app.cursor[0],target);
        let selected_bundle = frame(&mut app);
        assert!(selected_bundle.contains("NEXT: Shift+R to trace the paired MOVE backward from B"));
        let pins = app.step_pins.clone();
        let cursor = app.cursor;
        let raw = match &app.bundle_rows()[app.rows()[target].0] {
            BundleRow::Move(pin) => pin.machine.clone(),
            _ => panic!("Expected the paired MOVE"),
        };
        cue(&mut app,K::Char('P'),KeyModifiers::SHIFT,"Shift+P receipt");
        assert!(app.pending.is_none() && app.historical_comparison.is_none());
        assert_eq!(app.pinned_receipt.as_ref().unwrap().0.machine,raw);
        let receipt = frame(&mut app);
        assert!(receipt.contains("PINNED MOVE RECEIPT") && receipt.contains("40 -> 1"));
        assert!(receipt.contains("No new Lean check.") && receipt.contains("selected_route_id=width-v1:5-4-1"));
        fs::write(sample.join("01-pinned-move-receipt.ansi"),receipt).unwrap();
        cue(&mut app,K::Esc,KeyModifiers::NONE,"ESC same pin");
        assert_eq!(app.cursor,cursor);
        assert_eq!(app.step_pins,pins);
        assert_eq!(frame(&mut app),selected_bundle);
        if distinct_moves {
            cue(&mut app,K::Char('M'),KeyModifiers::SHIFT,"Shift+M mark a MOVE to compare");
            let other = app.rows().iter().position(|(_,label)|label.starts_with("MOVE") && label.contains("13 -> 1")).unwrap();
            while app.cursor[0] != other {
                let direction = if app.cursor[0]<other {K::Down} else {K::Up};
                key(&mut app,direction);
            }
            cue(&mut app,K::Char('M'),KeyModifiers::SHIFT,"Shift+M compare second MOVE");
            let compared = frame(&mut app);
            assert!(compared.contains("COMPARE PINNED MOVES") && compared.contains("No new Lean check."));
            assert!(compared.contains("40 -> 1") && compared.contains("13 -> 1"));
            assert!(compared.contains("Same held B") && compared.contains("Different numeric moves"));
            assert!(compared.contains("Shared labeled Lean prefix: 1 edge(s)"));
            assert!(app.pending.is_none() && app.historical_comparison.is_none());
            fs::write(sample.join("01-compare-pinned-moves.ansi"),&compared).unwrap();
            let records = app.pin_comparison.as_ref().unwrap().each_ref().map(|pin|pin.machine.clone());
            for (side,arrow,hint,route) in [
                (0,K::Left,"LEFT  | First receipt","width-v1:5-4-1"),
                (1,K::Right,"RIGHT | Second receipt","width-v1:5-4-3-1"),
            ] {
                cue(&mut app,arrow,KeyModifiers::NONE,hint);
                assert_eq!(app.pinned_receipt.as_ref().unwrap().0.machine,records[side]);
                assert!(app.pending.is_none() && app.historical_comparison.is_none());
                let receipt = frame(&mut app);
                assert!(receipt.contains("PINNED MOVE RECEIPT") && receipt.contains(&format!("selected_route_id={route}")));
                key(&mut app,K::End);
                assert!(frame(&mut app).contains("artifact_sha256="));
                fs::write(sample.join(format!("02-pinned-receipt-{side}.ansi")),receipt).unwrap();
                cue(&mut app,K::Esc,KeyModifiers::NONE,"ESC comparison");
                assert_eq!(frame(&mut app),compared);
            }
            cue(&mut app,K::Esc,KeyModifiers::NONE,"ESC return to the same bundle row");
            assert_eq!(app.cursor[0],other);
            assert_eq!(app.step_pins,pins);
            key(&mut app,K::Tab);
            key(&mut app,K::Tab);
            assert_eq!(app.focus,2);
            cue(&mut app,K::Char('a'),KeyModifiers::NONE,"A: open flat list");
            let catalog = frame(&mut app);
            assert!(catalog.contains("ADDED FLATS") && catalog.contains("40 -> 13") && catalog.contains("13 -> 1"));
            let intermediate = app.added_layers.as_ref().unwrap().pins.iter().position(|pin|pin.from==40 && pin.to==13).unwrap();
            for _ in 0..intermediate { key(&mut app,K::Down); }
            cue(&mut app,K::Enter,KeyModifiers::NONE,"ENTER reverse into move");
            flush(&mut app);
            let trace = frame(&mut app);
            assert!(trace.contains("Held B=1") && trace.contains("Current: 13 (width 3)"));
            assert!(trace.contains("NEXT: K opens Lean for forward step 2: 40 -> 13"));
            fs::write(sample.join("01-added-layer-entry.ansi"),trace).unwrap();
            key(&mut app,K::Char('k'));
            flush(&mut app);
            assert!(frame(&mut app).contains("Forward step 2: 40 -> 13"));
            key(&mut app,K::Esc);
            cue(&mut app,K::Esc,KeyModifiers::NONE,"ESC flats");
            assert_eq!(app.added_layers.as_ref().unwrap().cursor,intermediate);
            cue(&mut app,K::Char('c'),KeyModifiers::NONE,"C repo container");
            assert!(app.repo_layers.as_ref().unwrap().witness.iter().all(Result::is_ok));
            let original = app.repo_layers.as_ref().unwrap().witness[0].clone();
            app.repo_layers.as_mut().unwrap().witness[0] = Err("Missing test witness".into());
            cue(&mut app,K::Enter,KeyModifiers::NONE,"ENTER next source pin");
            assert!(app.pending.is_none() && app.reverse_trace.is_none() && app.fault);
            assert_eq!(app.repo_layers.as_ref().unwrap().cursor,0);
            app.repo_layers.as_mut().unwrap().witness[0] = original;
            for _ in &PROOF_VIEW_LAYERS {
                cue(&mut app,K::Enter,KeyModifiers::NONE,"ENTER next source pin");
            }
            let sources = frame(&mut app);
            assert!(sources.contains("REPOSITORY FLAT CONTAINER") && sources.contains("Lean declaration") && sources.contains("40 -> 13"));
            fs::write(sample.join("01-repo-container.ansi"),sources).unwrap();
            cue(&mut app,K::Enter,KeyModifiers::NONE,"ENTER reverse into move");
            flush(&mut app);
            assert!(frame(&mut app).contains("NEXT: K opens Lean for forward step 2: 40 -> 13"));
            key(&mut app,K::Char('k'));
            flush(&mut app);
            assert!(frame(&mut app).contains(eventuality::STEP));
            key(&mut app,K::Esc);
            cue(&mut app,K::Esc,KeyModifiers::NONE,"ESC repo container");
            assert_eq!(frame(&mut app),fs::read_to_string(sample.join("01-repo-container.ansi")).unwrap());
            key(&mut app,K::Esc);
            let second = sample.join("second-repo");
            fs::create_dir(&second).unwrap();
            assert!(Command::new("git").args(["init","--quiet"]).current_dir(&second).status().unwrap().success());
            fs::write(second.join("README.md"),"# Route bridge\nUse bridge.txt to reach the move receipt.\n").unwrap();
            fs::write(second.join("bridge.txt"),format!("Lean handoff: {}\n",eventuality::STEP)).unwrap();
            let source_only = if let Some(chosen) = env::var_os("SIGNAL_Y_SOURCE_ONLY_MANIFEST") {
                Path::new(&chosen).to_owned()
            } else {
                let fixture = second.join("source-only.tsv");
                fs::write(&fixture,"signal-y-repo-layers-v1\nresult=Source pins without a Lean handoff\nmath=gated\nOverview\tREADME.md\tUse bridge.txt\n").unwrap();
                fixture
            };
            let mut source_app = App::new();
            source_app.focus = 2;
            cue(&mut source_app,K::Char('a'),KeyModifiers::NONE,"A: open flat list");
            cue(&mut source_app,K::Char('o'),KeyModifiers::NONE,"O open manifest");
            for c in source_only.to_str().unwrap().chars() { key(&mut source_app,K::Char(c)); }
            cue(&mut source_app,K::Enter,KeyModifiers::NONE,"ENTER open manifest");
            let source = source_app.repo_layers.as_ref().expect(&source_app.status);
            assert!(source.witness.iter().all(Result::is_ok),"{:?}",source.witness);
            let before: Vec<_> = source.sources.iter().map(|(_,path,_)|
                (source.root.join(path),fs::read(source.root.join(path)).unwrap())).collect();
            let count = source.sources.len();
            let source_frame = frame(&mut source_app);
            assert!(source_frame.contains("MATH HANDOFF GATED"));
            for _ in 0..count { cue(&mut source_app,K::Enter,KeyModifiers::NONE,"ENTER next source pin"); }
            assert!(!frame(&mut source_app).contains("ENTER reverse into move"));
            key(&mut source_app,K::Enter);
            let blocked = frame(&mut source_app);
            assert!(blocked.contains("GATED: No checked Lean move is attached"));
            assert!(source_app.fault && source_app.pending.is_none() && source_app.reverse_trace.is_none());
            assert_eq!(source_app.repo_layers.as_ref().unwrap().cursor,count);
            assert!(source_app.step_pins.is_empty());
            assert!(before.iter().all(|(path,bytes)|fs::read(path).unwrap()==*bytes));
            key(&mut source_app,K::Backspace);
            assert_eq!(source_app.repo_layers.as_ref().unwrap().cursor,count-1);
            cue(&mut source_app,K::Enter,KeyModifiers::NONE,"ENTER next source pin");
            key(&mut source_app,K::Enter);
            println!("Traversed {count} source pins, then stopped before Lean without modifying any source.");
            fs::write(sample.join("01-source-only-gated.ansi"),frame(&mut source_app)).unwrap();
            if let Ok(manifest) = env::var("SIGNAL_Y_TRACEWORK_CERT_MANIFEST") {
                key(&mut source_app,K::Esc);
                cue(&mut source_app,K::Char('o'),KeyModifiers::NONE,"O open manifest");
                for c in manifest.chars() { key(&mut source_app,K::Char(c)); }
                cue(&mut source_app,K::Enter,KeyModifiers::NONE,"ENTER open manifest");
                let repo = source_app.repo_layers.as_ref().expect(&source_app.status);
                assert!(repo.tracework_certificate && repo.pin.is_none());
                let count = repo.sources.len();
                let witness_path = repo.root.join(tracework_certificate::SOURCE_HASHES[0].0);
                let original = fs::read(&witness_path).unwrap();
                for _ in 0..count { cue(&mut source_app,K::Enter,KeyModifiers::NONE,"ENTER next source pin"); }
                cue(&mut source_app,K::Enter,KeyModifiers::NONE,"ENTER check the Lean certificate");
                flush(&mut source_app);
                let verdict = frame(&mut source_app);
                assert!(verdict.contains("PROVED: Exported finite tables only"));
                assert!(verdict.contains(tracework_certificate::NAME) && verdict.contains("SOURCE REPLAY"));
                assert!(verdict.contains("Python implementation and simultaneous A/B conjugacy are not proved."));
                fs::write(sample.join("02-tracework-lean-certificate.ansi"),verdict).unwrap();
                cue(&mut source_app,K::Esc,KeyModifiers::NONE,"ESC return to the same math handoff");
                assert_eq!(source_app.repo_layers.as_ref().unwrap().cursor,count);
                let mut mutated = original.clone();
                mutated.push(b'\n');
                fs::write(&witness_path,&mutated).unwrap();
                cue(&mut source_app,K::Enter,KeyModifiers::NONE,"ENTER check the Lean certificate");
                flush(&mut source_app);
                fs::write(&witness_path,&original).unwrap();
                assert!(source_app.fault && source_app.status.contains("Evidence digest mismatch"));
                assert!(source_app.repo_layers.as_ref().unwrap().certificate_verdict.is_none());
                assert!(source_app.step_pins.is_empty() && source_app.reverse_trace.is_none());
                let mut direct = App::new();
                assert!(direct.start_repo_container("").is_err());
                assert!(direct.repo_layers.is_none());
                direct.start_repo_container(&manifest).unwrap();
                assert!(direct.added_layers.is_none() && direct.pending.is_none()
                    && direct.step_pins.is_empty() && direct.bundles.is_empty());
                let start = frame(&mut direct);
                assert!(start.contains("REPOSITORY FLAT CONTAINER") && start.contains("ESC viewer"));
                fs::write(sample.join("00-direct-tracework.ansi"),start).unwrap();
                for _ in 0..count { cue(&mut direct,K::Enter,KeyModifiers::NONE,"ENTER next source pin"); }
                cue(&mut direct,K::Enter,KeyModifiers::NONE,"ENTER check the Lean certificate");
                flush(&mut direct);
                assert!(frame(&mut direct).contains("PROVED: Exported finite tables only"));
                cue(&mut direct,K::Char('e'),KeyModifiers::NONE,"E save receipt");
                let receipt_path = repo_root().join(".lake/build/proof-view")
                    .join(direct.status.strip_prefix("Receipt saved: ").expect(&direct.status));
                let text = fs::read_to_string(&receipt_path).unwrap();
                assert!(text.contains("result=PROVED_EXPORTED_FINITE_TABLES_ONLY"));
                assert!(text.contains(tracework_certificate::TABLE_SHA) && text.contains("axioms=propext"));
                assert_eq!(text.matches("matched_source_sha256=").count(),2);
                assert!(text.contains("lean_input_sha256=") && text.contains("Historical check"));
                cue(&mut direct,K::Char('e'),KeyModifiers::NONE,"E save receipt");
                assert_ne!(direct.status.strip_prefix("Receipt saved: ").unwrap(),receipt_path.file_name().unwrap().to_str().unwrap());
                assert_eq!(fs::read_to_string(&receipt_path).unwrap(),text);
                assert!(direct.pending.is_none() && direct.step_pins.is_empty());
                cue(&mut direct,K::Esc,KeyModifiers::NONE,"ESC return to the same math handoff");
                assert_eq!(direct.repo_layers.as_ref().unwrap().cursor,count);
                cue(&mut direct,K::Char('o'),KeyModifiers::NONE,"O open receipt");
                for c in receipt_path.file_name().unwrap().to_str().unwrap().chars() { key(&mut direct,K::Char(c)); }
                cue(&mut direct,K::Enter,KeyModifiers::NONE,"ENTER open as history");
                let history = frame(&mut direct);
                assert!(history.contains("HISTORICAL TRACEWORK RECEIPT") && history.contains("NOT RECHECKED"));
                assert!(!history.contains("PROVED: Exported finite tables only") && !history.contains("E save receipt"));
                assert!(direct.pending.is_none() && direct.repo_layers.as_ref().unwrap().certificate_verdict.is_none());
                assert_eq!(direct.repo_layers.as_ref().unwrap().certificate_history.as_ref().unwrap().text,text);
                key(&mut direct,K::End);
                assert!(frame(&mut direct).contains("NOT RECHECKED"));
                cue(&mut direct,K::Esc,KeyModifiers::NONE,"ESC math handoff");
                assert_eq!(direct.repo_layers.as_ref().unwrap().cursor,count);
                assert_eq!(fs::read_to_string(&receipt_path).unwrap(),text);
                cue(&mut direct,K::Esc,KeyModifiers::NONE,"ESC viewer");
                assert!(direct.repo_layers.is_none() && direct.step_pins.is_empty());
                println!("Tracework certificate passed from direct startup with no bundle; changed source digest stayed gated.");
            }
            let arbitrary = app.added_layers.as_ref().unwrap().pins[intermediate].clone();
            assert!(RepoLayers::from_manifest(source_only.to_str().unwrap(),Some(arbitrary)).unwrap().pin.is_none());
            let manifest = second.join("layers.tsv");
            fs::write(&manifest,format!("signal-y-repo-layers-v1\nresult=Route bridge example\nmath={}\nOverview\tREADME.md\tUse bridge.txt\nMath handoff\tbridge.txt\t{}\n",eventuality::STEP,eventuality::STEP)).unwrap();
            cue(&mut app,K::Char('o'),KeyModifiers::NONE,"O open manifest");
            for c in manifest.to_str().unwrap().chars() { key(&mut app,K::Char(c)); }
            cue(&mut app,K::Enter,KeyModifiers::NONE,"ENTER open manifest");
            let second_view = frame(&mut app);
            assert!(second_view.contains("Route bridge example") && second_view.contains("README.md:2") && second_view.contains("bridge.txt:1"));
            assert!(!second_view.contains("Rust entry point"));
            fs::write(sample.join("01-second-repo-container.ansi"),second_view).unwrap();
            cue(&mut app,K::Enter,KeyModifiers::NONE,"ENTER next source pin");
            fs::write(second.join("bridge.txt"),"This source handoff was removed.\n").unwrap();
            cue(&mut app,K::Enter,KeyModifiers::NONE,"ENTER next source pin");
            assert!(app.fault && app.pending.is_none() && app.reverse_trace.is_none());
            assert_eq!(app.repo_layers.as_ref().unwrap().cursor,1);
            fs::write(second.join("bridge.txt"),format!("Lean handoff: {}\n",eventuality::STEP)).unwrap();
            cue(&mut app,K::Enter,KeyModifiers::NONE,"ENTER next source pin");
            cue(&mut app,K::Enter,KeyModifiers::NONE,"ENTER reverse into move");
            flush(&mut app);
            assert!(frame(&mut app).contains("NEXT: K opens Lean for forward step 2: 40 -> 13"));
            cue(&mut app,K::Esc,KeyModifiers::NONE,"ESC repo container");
            key(&mut app,K::Esc);
            if let Ok(manifest) = env::var("SIGNAL_Y_REPO_HANDOFF_MANIFEST") {
                cue(&mut app,K::Char('o'),KeyModifiers::NONE,"O open manifest");
                for c in manifest.chars() { key(&mut app,K::Char(c)); }
                cue(&mut app,K::Enter,KeyModifiers::NONE,"ENTER open manifest");
                let repo = app.repo_layers.as_ref().expect(&app.status);
                assert!(repo.witness.iter().all(Result::is_ok),"{:?}",repo.witness);
                let before: Vec<_> = repo.sources.iter().map(|(_,path,_)|
                    (repo.root.join(path),fs::read(repo.root.join(path)).unwrap())).collect();
                let count = repo.sources.len();
                for _ in 0..count { cue(&mut app,K::Enter,KeyModifiers::NONE,"ENTER next source pin"); }
                fs::write(sample.join("01-existing-repo-container.ansi"),frame(&mut app)).unwrap();
                cue(&mut app,K::Enter,KeyModifiers::NONE,"ENTER reverse into move");
                flush(&mut app);
                assert!(frame(&mut app).contains("NEXT: K opens Lean for forward step 2: 40 -> 13"));
                key(&mut app,K::Char('k'));
                flush(&mut app);
                let declaration = frame(&mut app);
                assert!(declaration.contains("Forward step 2: 40 -> 13") && declaration.contains(eventuality::STEP));
                fs::write(sample.join("02-existing-repo-lean.ansi"),declaration).unwrap();
                key(&mut app,K::Esc);
                cue(&mut app,K::Esc,KeyModifiers::NONE,"ESC repo container");
                assert_eq!(app.repo_layers.as_ref().unwrap().cursor,count);
                key(&mut app,K::Esc);
                assert!(before.iter().all(|(path,bytes)|fs::read(path).unwrap()==*bytes));
                println!("Existing repository source pins stayed unchanged after traversal to 40 -> 13.");
            }
            key(&mut app,K::Esc);
            assert_eq!(app.focus,2);
            assert_eq!(app.step_pins,pins);
            key(&mut app,K::Tab);
            while app.cursor[0] != target {
                let direction = if app.cursor[0]<target {K::Down} else {K::Up};
                key(&mut app,direction);
            }
        }
        assert!(target>0);
        key(&mut app,K::Up);
        assert!(frame(&mut app).contains("NEXT: Down to the paired MOVE"));
        key(&mut app,K::Down);
        assert_eq!(app.cursor[0],target);
        assert_eq!(app.walkthrough_bundle_hint(),Some("  NEXT: Shift+R to trace the paired MOVE backward from B"));
        cue(&mut app,K::Char('R'),KeyModifiers::SHIFT,"NEXT: Shift+R to trace the paired MOVE backward from B");
        flush(&mut app);
        let trace = frame(&mut app);
        assert!(trace.contains("TRACE BACKWARD FROM B"));
        assert!(trace.contains("NEXT: K opens Lean for forward step 2: 40 -> 1"));
        key(&mut app,K::Left);
        assert!(frame(&mut app).contains("NEXT: K opens Lean for forward step 1: 202 -> 40"));
        key(&mut app,K::Left);
        let at_source = frame(&mut app);
        assert!(at_source.contains("Reached retained witness A=202") && !at_source.contains("NEXT: K"));
        key(&mut app,K::Home);
        assert!(frame(&mut app).contains("NEXT: K opens Lean for forward step 2: 40 -> 1"));
        cue(&mut app,K::Char('k'),KeyModifiers::NONE,"NEXT: K opens Lean for forward step 2: 40 -> 1");
        assert!(!frame(&mut app).contains("NEXT: K"),"do not offer the key while Lean is running");
        flush(&mut app);
        let declaration = frame(&mut app);
        assert!(declaration.contains("LEAN DECLARATION") && declaration.contains("Forward step 2: 40 -> 1"));
        assert!(declaration.contains("NEXT: Tab shows the path from the step theorem to this declaration"));
        fs::write(sample.join("01-lean-declaration.ansi"),&declaration).unwrap();
        let held = app.reverse_trace.as_ref().unwrap().path_receipt().unwrap();
        cue(&mut app,K::Tab,KeyModifiers::NONE,"NEXT: Tab shows the path from the step theorem to this declaration");
        let path = frame(&mut app);
        assert!(path.contains("LEAN DEPENDENCY PATH") && path.contains("Forward step 2: 40 -> 1"));
        assert!(path.contains(eventuality::STEP) && !path.contains("NEXT: Tab shows"));
        assert!(path.contains("NEXT: O opens the saved comparison without rechecking it"));
        fs::write(sample.join("01-dependency-path.ansi"),&path).unwrap();
        key(&mut app,K::Tab);
        assert_eq!(frame(&mut app),declaration);
        assert_eq!(app.reverse_trace.as_ref().unwrap().path_receipt().as_deref(),Some(held.as_str()));
        key(&mut app,K::Tab);
        key(&mut app,K::Char('o'));
        assert!(matches!(app.file_prompt.as_ref(),Some((BundleFile::OpenReverseComparison,path)) if Path::new(path).ends_with(WALKTHROUGH_REPORT)));
        let prompt = frame(&mut app);
        assert!(prompt.contains("Enter opens without rechecking") && !prompt.contains("NEXT: O"));
        key(&mut app,K::Esc);
        assert_eq!(frame(&mut app),path);
        assert!(app.pending.is_none() && app.historical_comparison.is_none());
        cue(&mut app,K::Char('o'),KeyModifiers::NONE,"NEXT: O opens the saved comparison without rechecking it");
        cue(&mut app,K::Enter,KeyModifiers::NONE,"Enter opens without rechecking");
        assert!(app.pending.is_none(),"opening history is not a Lean check");
        let before = frame(&mut app);
        assert!(before.contains("HISTORICAL COMPARISON") && before.contains("NOT RECHECKED"));
        assert!(before.contains("H recheck held receipt in Lean") && before.contains("P recheck pasted receipt in Lean"));
        fs::write(sample.join("01-recheck-receipts.ansi"),&before).unwrap();
        cue(&mut app,K::Char('h'),KeyModifiers::NONE,"H recheck held receipt in Lean");
        let held_pending = frame(&mut app);
        assert!(held_pending.contains("Rechecking archived held receipt in Lean") && !held_pending.contains("P recheck pasted"));
        flush(&mut app);
        let held_only = &app.historical_comparison.as_ref().unwrap().checks;
        assert!(held_only[0].as_ref().unwrap().is_ok() && held_only[1].is_none());
        cue(&mut app,K::Char('p'),KeyModifiers::NONE,"P recheck pasted receipt in Lean");
        let pasted_pending = frame(&mut app);
        assert!(pasted_pending.contains("Rechecking archived pasted receipt in Lean") && !pasted_pending.contains("H recheck held"));
        flush(&mut app);
        let history = app.historical_comparison.as_ref().unwrap();
        assert!(history.checks[0].as_ref().unwrap().is_ok());
        let pasted_check = history.checks[1].as_ref().unwrap();
        if checked_only {
            assert!(pasted_check.is_ok(),"{pasted_check:?}");
            if !distinct_moves {
                assert_ne!(history.highlighted(0,1).unwrap().name,history.highlighted(1,1).unwrap().name);
            }
        } else {
            assert_eq!(eventuality::PathMismatch::from_error(pasted_check.as_ref().unwrap_err()).unwrap().index,2);
        }
        if distinct_moves {
            let (summary,focus) = history.focus();
            assert!(summary.contains("DIFFERENT ROUTE STEPS | 1 shared checked Lean edge(s)"));
            assert_eq!(focus.unwrap().index,Some(1),"Open the last shared checked edge");
            let comparison = frame(&mut app);
            assert!(comparison.contains("THE SAME LEAN PATH DOES NOT MAKE THE SAME MOVE"));
            assert!(comparison.contains("40 -> 1") && comparison.contains("13 -> 1"));
            fs::write(sample.join("01-distinct-moves.ansi"),&comparison).unwrap();
            let pins = app.step_pins.clone();
            for (side,arrow,preview,move_text,route) in [
                (0,K::Left,"HELD | LEFT opens shared edge 1","40 -> 1","width-v1:5-4-1"),
                (1,K::Right,"PASTED | RIGHT opens shared edge 1","13 -> 1","width-v1:5-4-3-1"),
            ] {
                cue(&mut app,arrow,KeyModifiers::NONE,preview);
                let checked = frame(&mut app);
                assert!(checked.contains("CHECKED ARCHIVED DECLARATION") && checked.contains("SignalY.ThreeLatticeSequence.cycle"));
                assert!(checked.contains(&format!("Receipt: B=1 A=202 | {route}")) && checked.contains(move_text));
                let history = app.historical_comparison.as_ref().unwrap();
                let excerpt = history.copy_selected().unwrap();
                assert!(excerpt.contains(route) && excerpt.contains(move_text));
                assert_eq!(history.match_excerpt(&excerpt),Ok((side,1)));
                fs::write(sample.join(format!("02-shared-declaration-{side}.ansi")), &checked).unwrap();
                cue(&mut app,K::Char('r'),KeyModifiers::NONE,"R original receipt");
                assert!(app.pending.is_none(),"direct jump must not launch Lean");
                let receipt = frame(&mut app);
                assert!(receipt.contains("ORIGINAL RECEIPT IN THIS REPORT") && receipt.contains("MATCHED EDGE 1"));
                assert!(receipt.contains("Declaration points to checked edge 1. No new Lean check."));
                assert!(receipt.contains(route) && receipt.contains(move_text));
                assert_eq!(app.historical_comparison.as_ref().unwrap().source.unwrap().0,side);
                fs::write(sample.join(format!("03-original-receipt-{side}.ansi")),receipt).unwrap();
                cue(&mut app,K::Esc,KeyModifiers::NONE,"ESC declaration");
                assert_eq!(frame(&mut app),checked);
                cue(&mut app,K::Esc,KeyModifiers::NONE,"ESC comparison");
                assert_eq!(frame(&mut app),comparison);
            }
            key(&mut app,K::Esc);
            assert_eq!(frame(&mut app),path);
            assert_eq!(app.reverse_trace.as_ref().unwrap().path_receipt().as_deref(),Some(held.as_str()));
            assert_eq!(app.step_pins,pins);
            assert_eq!([fs::read(bundle).unwrap(),fs::read(report).unwrap()],initial);
            println!("Fresh reader checked 40 -> 1 and 13 -> 1 independently with the same Lean dependency.");
            return;
        }
        let targets: [String;2] = [0,1].map(|side|history.highlighted(side,1).unwrap().name.clone());
        let comparison = frame(&mut app);
        assert!(comparison.contains("FIRST DIFFERING CHECKED EDGE | 1"));
        assert!(comparison.contains("HELD | LEFT opens edge 1") && comparison.contains("PASTED | RIGHT opens edge 1"));
        fs::write(sample.join("01-declaration-keys.ansi"),&comparison).unwrap();
        let pins = app.step_pins.clone();
        let held = app.reverse_trace.as_ref().unwrap().path_receipt().unwrap();
        key(&mut app,K::Left);
        let left = frame(&mut app);
        assert!(left.contains("HELD | Edge 1") && left.contains(&targets[0]));
        key(&mut app,K::Esc);
        assert_eq!(frame(&mut app),comparison);
        cue(&mut app,K::Right,KeyModifiers::NONE,"PASTED | RIGHT opens edge 1");
        let right = frame(&mut app);
        assert!(right.contains("CHECKED ARCHIVED DECLARATION"));
        assert!(right.contains("PASTED | Edge 1") && right.contains(&targets[1]));
        thread_local! { static SAMPLE_CLIP: std::cell::RefCell<String> = const { std::cell::RefCell::new(String::new()) }; }
        app.path_clipboard = |text| {
            SAMPLE_CLIP.with(|slot|*slot.borrow_mut()=text.to_owned());
            Ok(())
        };
        // The input handler reads the clipboard on a worker, so pass the
        // captured text through a Send + Sync callback like the OS reader.
        cue(&mut app,K::Char('c'),KeyModifiers::NONE,"C copy declaration + address");
        let excerpt = SAMPLE_CLIP.with(|slot|slot.take());
        assert_eq!(excerpt,fs::read_to_string(sample.join("copied-excerpt.txt")).unwrap());
        app.path_paste = Arc::new(move||Ok(excerpt.clone()));
        cue(&mut app,K::Esc,KeyModifiers::NONE,"ESC comparison");
        cue(&mut app,K::Char('v'),KeyModifiers::NONE,"V trace excerpt");
        flush(&mut app);
        let matched = frame(&mut app);
        assert!(matched.contains("MATCHED EDGE 1"));
        if checked_only {
            assert!(matched.contains("1 checked edge(s) in this receipt.") && !matched.contains("G gate"));
            cue(&mut app,K::Home,KeyModifiers::NONE,"HOME receipt start");
            assert!(frame(&mut app).contains(eventuality::REVERSE_PATH_SCHEMA));
            cue(&mut app,K::Char('j'),KeyModifiers::NONE,"J matched edge");
        } else {
            cue(&mut app,K::Char('g'),KeyModifiers::NONE,"G gate");
            let gate = frame(&mut app);
            assert!(gate.contains("GATED EDGE 2") && gate.contains("Lean: reference absent") && gate.contains("NOT CHECKED EDGE 3"));
            cue(&mut app,K::Char('j'),KeyModifiers::NONE,"J match");
        }
        assert_eq!(frame(&mut app),matched);
        assert_eq!(app.reverse_trace.as_ref().unwrap().path_receipt().as_deref(),Some(held.as_str()));
        assert_eq!(app.step_pins,pins);
        assert_eq!([fs::read(bundle).unwrap(),fs::read(report).unwrap()],initial);
        println!("Fresh reader started with one sample folder, checked the bundle, then opened and rechecked the paired archived receipts separately.");
    }

    #[test]
    #[ignore = "requires the built Lean module and Windows proof-view runtime"]
    fn windows_excerpt_walkthrough() {
        use std::fs;
        let distinct_moves = env::var_os("SIGNAL_Y_WALKTHROUGH_DISTINCT_MOVES").is_some();
        let checked_only = distinct_moves || env::var_os("SIGNAL_Y_WALKTHROUGH_CHECKED_ONLY").is_some();
        if env::var_os("SIGNAL_Y_WALKTHROUGH_READER").is_some() {
            windows_walkthrough_reader(checked_only,distinct_moves);
            return;
        }
        let root = repo_root().join(".lake/build/proof-view");
        let input = eventuality::inputs("1 202 2 5").unwrap();
        let run = eventuality::run(input,&AtomicBool::new(false)).unwrap();
        let view = Box::new(eventuality::step_query(&run)().unwrap());
        let cycle = "SignalY.ThreeLatticeSequence.cycle";
        let refs = &view.nodes[&view.root].refs;
        let pasted_ref = refs.iter().position(|(_,name)|name==cycle).unwrap();
        let held_ref = refs.iter().position(|(_,name)|name!=cycle && name!=&view.root
            && view.nodes.get(name).is_some_and(|node|!node.kind.is_empty())).unwrap();
        let other = eventuality::run(eventuality::inputs("1 202 3 5").unwrap(),&AtomicBool::new(false)).unwrap();
        let mut app = App::new();
        let mut browser = ReverseDeclaration::new(view);
        browser.path[0].selected = pasted_ref;
        assert!(browser.follow().unwrap());
        browser.path_offset = Some(0);
        app.reverse_trace = Some(ReverseTrace {run,position:2,declaration:Some(browser)});
        let trace = app.reverse_trace.as_mut().unwrap();
        let pasted = if distinct_moves {
            let mut other_browser = ReverseDeclaration::new(trace.declaration.as_ref().unwrap().view.clone());
            other_browser.path[0].selected = pasted_ref;
            assert!(other_browser.follow().unwrap());
            let alternate = ReverseTrace {run:other.clone(),position:3,declaration:Some(other_browser)};
            assert_eq!(alternate.back_step().map(|(_,step)|(step.from,step.to)),Some((13,1)));
            alternate.path_receipt().unwrap()
        } else { trace.path_receipt().unwrap() };
        let pasted = if checked_only {pasted} else {
            pasted.replace(eventuality::REVERSE_PATH_SCOPE,
                &format!("edge=[body] Demo.MissingWitness\nedge=[body] Demo.AfterGate\n{}",eventuality::REVERSE_PATH_SCOPE))
        };
        let browser = trace.declaration.as_mut().unwrap();
        browser.path.pop();
        browser.path[0].selected = if distinct_moves {pasted_ref} else {held_ref};
        assert!(browser.follow().unwrap());
        let held = trace.path_receipt().unwrap();
        let flavor = if distinct_moves {"walkthrough-distinct-moves"} else if checked_only {"walkthrough-checked"} else {"walkthrough"};
        let out = root.join(format!("{flavor}-{}",std::process::id()));
        fs::create_dir(&out).unwrap();
        let trace = app.reverse_trace.as_ref().unwrap();
        let pair = eventuality::Comparison {runs:[trace.run.clone(),other]};
        let held_browser = trace.declaration.as_ref().unwrap();
        let proof = StepProof {step:1,view:held_browser.view.clone(),
            path:held_browser.path.iter().map(|frame|frame.name.clone()).collect(),selected:0};
        let pin = eventuality::attach_step(&pair,0,&proof).unwrap();
        let bundle = BTreeMap::from([
            (eventuality::STEP.to_owned(),BTreeSet::from([Vec::new()])),
            (pin.referent.clone(),BTreeSet::from([pin.route.clone()])),
        ]);
        let tsv = bundle_tsv("walkthrough-starter",eventuality::STEP,&bundle);
        let mut starter_pins = BTreeSet::from([pin]);
        if distinct_moves {
            let alternate = StepProof {step:2,view:proof.view.clone(),path:proof.path.clone(),selected:0};
            starter_pins.insert(eventuality::attach_step(&pair,1,&alternate).unwrap());
            let intermediate = StepProof {step:1,..alternate};
            starter_pins.insert(eventuality::attach_step(&pair,1,&intermediate).unwrap());
        }
        let starter = eventuality::encode_bundle(&tsv,&starter_pins).unwrap();
        fs::write(out.join("Signal Y starter.sybundle"),starter).unwrap();
        let drain = |app: &mut App| {
            let rx = app.pending.take().unwrap();
            app.accept(rx.recv_timeout(Duration::from_secs(90)).unwrap());
        };
        let capture = |app:&mut App,filename:&str,required:&[&str]| {
            let mut bytes = Vec::new();
            paint(app,&mut bytes,110,34).unwrap();
            let frame = String::from_utf8(bytes).unwrap();
            for item in required { assert!(frame.contains(item),"{filename} missing {item}"); }
            fs::write(out.join(filename),frame).unwrap();
        };
        app.path_paste = Arc::new(move ||Ok(pasted.clone()));
        app.key(K::Char('v'),KeyModifiers::NONE);
        drain(&mut app);
        let verdict = &app.path_verdict.as_ref().unwrap().0;
        assert_eq!(verdict.is_ok(),checked_only,"{verdict:?}");
        app.key(K::Char('e'),KeyModifiers::NONE);
        let local_report = app.status.strip_prefix("Saved ").unwrap();
        let report = out.join("walkthrough-comparison.txt");
        fs::rename(local_report,&report).unwrap();
        let report_bytes = fs::read(&report).unwrap();
        app.key(K::Char('o'),KeyModifiers::NONE);
        for c in report.to_str().unwrap().chars() {app.key(K::Char(c),KeyModifiers::NONE);}
        app.key(K::Enter,KeyModifiers::NONE);
        assert!(app.historical_comparison.is_some(),"{}",app.status);
        for key in ['h','p'] {
            app.key(K::Char(key),KeyModifiers::NONE);
            drain(&mut app);
        }
        let history = app.historical_comparison.as_ref().unwrap();
        assert!(history.checks[0].as_ref().unwrap().is_ok());
        assert_eq!(history.checks[1].as_ref().unwrap().is_ok(),checked_only);
        if distinct_moves {
            capture(&mut app,"01-comparison.ansi",&["DIFFERENT ROUTE STEPS | 1 shared checked Lean edge(s)","40 -> 1","13 -> 1"]);
        } else {
            capture(&mut app,"01-comparison.ansi",&["FIRST DIFFERING CHECKED EDGE"]);
            app.key(K::Right,KeyModifiers::NONE);
            capture(&mut app,"02-checked-declaration.ansi",&["CHECKED ARCHIVED DECLARATION",cycle]);
            thread_local! { static COPY: std::cell::RefCell<String> = const { std::cell::RefCell::new(String::new()) }; }
            app.path_clipboard = |text| {
                COPY.with(|slot|*slot.borrow_mut()=text.into());
                Ok(())
            };
            app.key(K::Char('c'),KeyModifiers::NONE);
            let excerpt = COPY.with(|slot|slot.take());
            assert!(excerpt.contains("Archived side: pasted") && excerpt.contains(cycle));
            fs::write(out.join("copied-excerpt.txt"),&excerpt).unwrap();
            app.key(K::Esc,KeyModifiers::NONE);
            app.path_paste = Arc::new(move ||Ok(excerpt.clone()));
            app.key(K::Char('v'),KeyModifiers::NONE);
            drain(&mut app);
            if checked_only {
                capture(&mut app,"03-matched-edge.ansi",&["MATCHED EDGE 1","1 checked edge(s) in this receipt."]);
                app.key(K::Home,KeyModifiers::NONE);
                capture(&mut app,"04-receipt-start.ansi",&[eventuality::REVERSE_PATH_SCHEMA]);
            } else {
                capture(&mut app,"03-matched-edge.ansi",&["MATCHED EDGE 1","GATED EDGE 2","NOT CHECKED EDGE 3"]);
                app.key(K::Char('g'),KeyModifiers::NONE);
                capture(&mut app,"04-gate.ansi",&["GATED EDGE 2","Lean: reference absent","NOT CHECKED EDGE 3"]);
            }
            app.key(K::Char('j'),KeyModifiers::NONE);
            let mut back = Vec::new();
            paint(&mut app,&mut back,110,34).unwrap();
            assert_eq!(back,fs::read(out.join("03-matched-edge.ansi")).unwrap());
        }
        assert_eq!(fs::read(&report).unwrap(),report_bytes);
        assert_eq!(app.reverse_trace.as_ref().unwrap().path_receipt().as_deref(),Some(held.as_str()));
        assert!(app.step_pins.is_empty());
        let reader_dir = out.join("fresh-viewer-empty");
        fs::create_dir(&reader_dir).unwrap();
        let reader = Command::new(env::current_exe().unwrap())
            .args(["gui::tests::windows_excerpt_walkthrough","--exact","--ignored","--nocapture"])
            .current_dir(&reader_dir).env("SIGNAL_Y_WALKTHROUGH_READER","1").output().unwrap();
        print!("{}",String::from_utf8_lossy(&reader.stdout));
        assert!(reader.status.success(),"Fresh reader: {}",String::from_utf8_lossy(&reader.stderr));
        println!("Walkthrough captured in .lake/build/proof-view/{}",out.file_name().unwrap().to_string_lossy());
    }

    #[test]
    #[ignore = "requires the built Lean module and Windows proof-view runtime"]
    fn repo_proof_bundle_handoff() {
        use std::fs;
        const TARGET: &str = "SignalY.ThreeLatticeSequence.cycle";
        const LONG: &str = "width-v1:5-4-3-1";
        const SHORT: &str = "width-v1:5-4-1";
        const ORIGINAL: &str = "repo-width-original";
        const ORIGINAL_FILE: &str = "signal-y-bundle-repo-width-original.sybundle";
        let alternate = env::var_os("SIGNAL_Y_HANDOFF_ALTERNATE").is_some();
        let name = if alternate {"repo-width-routes"} else {"repo-handoff"};
        let input = format!("signal-y-bundle-{name}.sybundle");
        let receipt = format!("signal-y-bundle-{name}-receipt.html");
        let drain = |app: &mut App| {
            if let Some(rx) = app.pending.take() {
                loop {
                    let reply = rx.recv_timeout(Duration::from_secs(60)).unwrap();
                    let done = !matches!(reply,Ok(Reply::Progress(_)));
                    app.accept(reply);
                    if done { break; }
                }
                app.cancellation = None;
            }
        };
        let command = |app: &mut App, key: char, argument: &str| {
            let mods = if key.is_uppercase() { KeyModifiers::SHIFT } else { KeyModifiers::NONE };
            app.key(K::Char(key), mods);
            for c in argument.chars() { app.key(K::Char(c),KeyModifiers::NONE); }
            app.key(K::Enter,KeyModifiers::NONE);
            drain(app);
        };
        let named = |app: &mut App, key: char, argument: &str| {
            command(app, key, argument);
            assert!(!app.fault,"{}",app.status);
        };
        let phase = env::var("SIGNAL_Y_HANDOFF_PHASE");
        match phase.as_deref() {
            Ok("sender") => {
                let cancel = AtomicBool::new(false);
                let run = |input|eventuality::run(eventuality::inputs(input).unwrap(),&cancel).unwrap();
                let pair = eventuality::Comparison {runs:[run("1 202 3 5"),run(if alternate {"1 202 2 5"} else {"1 205 3 5"})]};
                let originals = pair.runs.each_ref().map(|r|r.receipt.clone());
                let original_bytes = originals.each_ref().map(|p|fs::read(p).unwrap());
                let root = eventuality::STEP.to_owned();
                let view = eventuality::step_query(&pair.runs[0])().unwrap();
                let mut app = App::new();
                if alternate {
                    named(&mut app,'X',&format!("{} | {}",originals[0].display(),originals[1].display()));
                } else {
                    app.accept(Ok(Reply::ComparedRuns(Box::new(pair))));
                }
                let mut original_pin = None;
                let mut original_bundle = None;
                for side in [0,1] {
                    app.key(K::Char(if side==0 {'1'} else {'2'}),KeyModifiers::NONE);
                    if !alternate { app.key(K::Down,KeyModifiers::NONE); }
                    app.accept(Ok(Reply::StepProof(usize::from(!alternate),Box::new(view.clone()))));
                    let edge = view.nodes[&root].refs.iter().position(|(_,to)|to==TARGET).unwrap();
                    for _ in 0..edge {app.key(K::Down,KeyModifiers::NONE);}
                    app.key(K::Enter,KeyModifiers::NONE);
                    app.key(K::Char('p'),KeyModifiers::NONE);
                    assert!(!app.fault,"{}",app.status);
                    if alternate && side == 0 {
                        original_pin = app.step_pins[&root].first().cloned();
                        app.key(K::Char('b'),KeyModifiers::NONE);
                        named(&mut app,'s',ORIGINAL);
                        original_bundle = Some(fs::read(ORIGINAL_FILE).unwrap());
                        app.key(K::Char('z'),KeyModifiers::NONE);
                    }
                }
                app.key(K::Char('b'),KeyModifiers::NONE);
                named(&mut app,'s',name);
                let saved = fs::read_to_string(&input).unwrap();
                if alternate {
                    assert_eq!(app.step_pins[&root].len(),2);
                    assert!(app.step_pins[&root].contains(&original_pin.unwrap()));
                    assert_eq!(fs::read(ORIGINAL_FILE).unwrap(),original_bundle.unwrap());
                    for id in [LONG,SHORT] {
                        assert_eq!(saved.matches(&format!("selected_route_id={id}")).count(),1);
                        assert_eq!(saved.matches(&format!("other_route_id={id}")).count(),1);
                    }
                    for (p,bytes) in originals.iter().zip(original_bytes) { assert_eq!(fs::read(p).unwrap(),bytes); }
                    println!("Sender pinned both routes separately without rewriting either run receipt or the original one-pin bundle.");
                } else {
                    assert_eq!(saved.matches("selected_route_id=width-v1:5-4-3-1").count(),2);
                    assert_eq!(saved.matches("other_route_id=width-v1:5-4-3-1").count(),2);
                }
                if !alternate || env::var_os("SIGNAL_Y_HANDOFF_KEEP").is_none() {
                    for path in originals {fs::remove_file(&path).unwrap();assert!(!path.exists());}
                }
            }
            Ok("receiver" | "receiver-rebuilt" | "receiver-incompatible" | "receiver-width") => {
                assert_eq!(fs::read_dir(".").unwrap().count(),1);
                let received = fs::read(&input).unwrap();
                let mut app = App::new();
                // Match the production startup path, including its initial
                // theorem and a pin that belongs to this recipient.
                app.pin(DEFAULT.into());
                drain(&mut app);
                assert!(!app.fault,"{}",app.status);
                let startup = app.view.as_ref().unwrap().root.clone();
                assert_ne!(startup,eventuality::STEP);
                app.key(K::Char('p'),KeyModifiers::NONE);
                let original_pins = app.bundles[&startup].clone();
                let incompatible = phase.as_deref() == Ok("receiver-incompatible");
                let changed_width = phase.as_deref() == Ok("receiver-width");
                let load_name = if incompatible || changed_width || phase.as_deref() == Ok("receiver-rebuilt") {
                    const NEW: &str = "repo-handoff-rebuilt";
                    let copy = format!("signal-y-bundle-{NEW}.sybundle");
                    command(&mut app,'l',name);
                    assert!(app.fault && app.status.contains("Shift+L"),"{}",app.status);
                    assert_eq!(app.view.as_ref().unwrap().root,startup);
                    assert_eq!(app.bundles[&startup],original_pins);
                    assert!(!app.bundles.contains_key(eventuality::STEP));
                    let progress = &app.gate_report.as_ref().unwrap().progress;
                    assert_eq!((progress.paths,progress.witness_runs,progress.moves),(0,0,0));
                    assert_eq!(fs::read_dir(".").unwrap().count(),1);
                    assert_eq!(fs::read(&input).unwrap(),received);
                    println!("Ordinary reopen gated on the actual build mismatch; no pins installed and no new files.");

                    if incompatible || changed_width {
                        // The coordinate case passes the run parser before
                        // the saved-move gate; a changed width fails earlier.
                        command(&mut app,'L',&format!("{name} | {NEW}"));
                        assert!(app.fault,"{}",app.status);
                        let (details,counts,action) = if changed_width {
                            (["B=1","A=205","step 2","expected 4 -> 3; Lean returned 4 -> 2"],(Some(2),2,1,0),"complete Lean run")
                        } else {
                            (["B=1 A=205","step 2","saved 43 -> 16","Lean returned 43 -> 19"],(Some(2),2,2,1),"named witness")
                        };
                        for detail in details {
                            assert!(app.status.contains(detail),"missing {detail}: {}",app.status);
                        }
                        if changed_width {
                            // Do not misattribute an off-route companion run
                            // to the first attachment's selected witness.
                            assert!(!app.status.contains("A=202"),"{}",app.status);
                        }
                        let progress = &app.gate_report.as_ref().unwrap().progress;
                        assert_eq!((progress.attachments,progress.paths,progress.witness_runs,progress.moves),counts);
                        assert!(progress.stage.next_evidence().contains(action));
                        assert_eq!(app.view.as_ref().unwrap().root,startup);
                        assert_eq!(app.bundles[&startup],original_pins);
                        assert!(!app.bundles.contains_key(eventuality::STEP));
                        assert!(!Path::new(&copy).exists());
                        assert_eq!(fs::read_dir(".").unwrap().count(),1);
                        assert_eq!(fs::read(&input).unwrap(),received);
                        println!("Live Lean traversal gated: {}",app.status);
                        return;
                    }

                    named(&mut app,'L',&format!("{name} | {NEW}"));
                    assert!(app.status.contains("2 attached moves"),"{}",app.status);
                    assert_eq!(fs::read_dir(".").unwrap().count(),2);
                    assert_eq!(fs::read(&input).unwrap(),received);
                    let old_sha = env::var("SIGNAL_Y_HANDOFF_OLD_SHA").unwrap();
                    let new_sha = env::var("SIGNAL_Y_HANDOFF_NEW_SHA").unwrap();
                    assert_ne!(old_sha,new_sha);
                    let original = String::from_utf8(received.clone()).unwrap();
                    let rebuilt = fs::read_to_string(&copy).unwrap();
                    assert_eq!(original.matches(&format!("artifact_sha256={old_sha}")).count(),2);
                    assert_eq!(rebuilt.matches(&format!("artifact_sha256={new_sha}")).count(),2);
                    assert!(!rebuilt.contains(&old_sha));
                    println!("Explicit recheck saved a separate copy with both live build fingerprints.");
                    NEW
                } else {
                    name
                };
                named(&mut app,'l',load_name);
                assert_eq!(app.bundles[&startup],original_pins);
                let mut rendered = Vec::new();
                paint(&mut app,&mut rendered,146,35).unwrap();
                let rendered = String::from_utf8(rendered).unwrap();
                assert!(rendered.contains("MOVE B=1 | A=202"));
                if alternate {
                    for id in ["w5-4-3-1","w5-4-1"] { assert!(rendered.contains(&format!("MOVE B=1 | A=202 | {id}"))); }
                    assert!(rendered.contains("FIRST WIDTH SPLIT | STEP 2"));
                    assert!(rendered.contains("B=1 A=202: 4 -> 1 vs 4 -> 3"));
                    assert!(rendered.contains("CHECKED MOVES AT SPLIT"));
                    assert!(rendered.contains("Shared prefix: 202 -> 40"));
                    assert!(rendered.contains("To B=1: 40 -> 13 -> 1") && rendered.contains("To B=1: 40 -> 1"));
                    assert!(rendered.contains("w5-4-3-1: 40 -> 13") && rendered.contains("w5-4-1: 40 -> 1"));
                    assert!(app.pending.is_none() && app.eventual_side.is_none());
                } else {
                    assert!(rendered.contains("MOVE B=1 | A=205"));
                    assert!(!rendered.contains("FIRST WIDTH SPLIT"));
                }
                let cases = if alternate {[(202,202,202,40,0,LONG),(202,202,202,40,0,SHORT)]}
                    else {[(202,205,40,13,1,LONG),(205,202,43,16,1,LONG)]};
                for (witness,other,from,to,step,id) in cases {
                    let label_start = format!("MOVE B=1 | A={witness} | w{} | ",id.strip_prefix("width-v1:").unwrap());
                    let position = app.rows().iter().position(|(_,label)|label.starts_with(&label_start)).unwrap();
                    let key = if position < app.cursor[0] {K::Up} else {K::Down};
                    for _ in 0..app.cursor[0].abs_diff(position) {app.key(key,KeyModifiers::NONE);}
                    if alternate {
                        let cursor = app.cursor;
                        let pins = app.step_pins.clone();
                        app.key(K::Char('R'),KeyModifiers::SHIFT);
                        drain(&mut app);
                        let trace = app.reverse_trace.as_ref().expect(&app.status);
                        assert_eq!((trace.run.route_id().as_str(),trace.current()),(id,(1,1)));
                        let mut screen = Vec::new();
                        paint(&mut app,&mut screen,146,35).unwrap();
                        let screen = String::from_utf8(screen).unwrap();
                        let first_back = if id==LONG {13} else {40};
                        assert!(screen.contains("TRACE BACKWARD FROM B") && screen.contains("Current: 1 (width 1)"));
                        assert!(screen.contains(&format!("Next backward: 1 -> {first_back}")));
                        app.key(K::Char('k'),KeyModifiers::NONE);
                        drain(&mut app);
                        assert!(!app.fault,"{}",app.status);
                        let trace = app.reverse_trace.as_ref().unwrap();
                        let view = &trace.declaration.as_ref().unwrap().view;
                        assert_eq!(view.root,eventuality::STEP);
                        assert!(!view.nodes[&view.root].statement.is_empty());
                        let child = "SignalY.ThreeLatticeSequence.cycle";
                        let selected = view.nodes[eventuality::STEP].refs.iter()
                            .position(|(kind,name)|kind=="body" && name==child).unwrap();
                        let mut proof_screen = Vec::new();
                        paint(&mut app,&mut proof_screen,100,21).unwrap();
                        let proof_screen = String::from_utf8(proof_screen).unwrap();
                        assert!(proof_screen.contains(&format!("Reading backward: 1 -> {first_back}")));
                        assert!(proof_screen.contains("not a proof of invertibility"));
                        for _ in 0..selected {app.key(K::Down,KeyModifiers::NONE);}
                        app.key(K::Enter,KeyModifiers::NONE);
                        assert!(app.pending.is_none() && !app.fault,"{}",app.status);
                        let trace = app.reverse_trace.as_ref().unwrap();
                        let frame = trace.declaration.as_ref().unwrap().path.last().unwrap();
                        assert_eq!((frame.name.as_str(),frame.edge.as_deref()),(child,Some("body")));
                        let mut dependency_screen = Vec::new();
                        paint(&mut app,&mut dependency_screen,85,21).unwrap();
                        let rendered = String::from_utf8(dependency_screen).unwrap();
                        assert!(rendered.contains(child) && rendered.contains("Depth 1 | via body"));
                        app.key(K::Tab,KeyModifiers::NONE);
                        let mut path_screen = Vec::new();
                        paint(&mut app,&mut path_screen,85,21).unwrap();
                        let path_screen = String::from_utf8(path_screen).unwrap();
                        assert!(path_screen.contains("LEAN DEPENDENCY PATH"));
                        assert!(path_screen.contains(&format!("[step theorem] {}",eventuality::STEP)));
                        assert!(path_screen.contains(&format!("[body] {child}")));
                        assert!(path_screen.contains(&format!("Reading backward: 1 -> {first_back}")));
                        thread_local! { static COPIED: std::cell::RefCell<String> = const { std::cell::RefCell::new(String::new()) }; }
                        app.path_clipboard = |text| {
                            COPIED.with(|s| *s.borrow_mut() = text.into());
                            Ok(())
                        };
                        app.key(K::End,KeyModifiers::NONE);
                        app.key(K::Char('c'),KeyModifiers::NONE);
                        let copied = COPIED.with(|s| s.take());
                        assert!(copied.contains(&format!("route_id={id}\nheld_b=1\nretained_a=202\n")));
                        assert!(copied.contains(&format!("forward_move={first_back} -> 1\n")));
                        assert!(copied.contains(&format!("read_backward=1 -> {first_back}\n")));
                        assert!(copied.contains(&format!("root={}\nedge=[body] {child}\n",eventuality::STEP)));
                        let receipt_path = Path::new(if id==LONG {"reverse-long.txt"} else {"reverse-short.txt"});
                        std::fs::write(receipt_path,&copied).unwrap();
                        assert!(!app.fault && app.status.starts_with("Copied exact Lean path."));
                        let snapshot = |app: &App| {
                            let trace = app.reverse_trace.as_ref().unwrap();
                            let browser = trace.declaration.as_ref().unwrap();
                            (trace.position,trace.run.route_id(),browser.path_offset,
                             browser.path.iter().map(|f|(f.name.clone(),f.selected,f.offset)).collect::<Vec<_>>(),
                             app.cursor,app.step_pins.clone())
                        };
                        let before_paste = snapshot(&app);
                        let payload = copied.clone();
                        app.path_paste = Arc::new(move || Ok(payload.clone()));
                        app.key(K::Char('v'),KeyModifiers::NONE);
                        drain(&mut app);
                        let live = app.path_verdict.as_ref().unwrap().0.as_ref().unwrap();
                        assert!(app.path_verdict.as_ref().unwrap().2.as_ref().unwrap().summary
                            .starts_with("SAME ROUTE STEP | 1 shared labeled Lean edge(s)."));
                        assert!(live.contains("MATCHED IN LEAN") && live.contains(id) && live.contains(child));
                        let mut verdict = Vec::new();
                        paint(&mut app,&mut verdict,110,24).unwrap();
                        let verdict = String::from_utf8(verdict).unwrap();
                        assert!(verdict.contains("PASTED LEAN RECEIPT") && verdict.contains("MATCHED IN LEAN"));
                        app.key(K::Left,KeyModifiers::NONE);
                        app.key(K::Esc,KeyModifiers::NONE);
                        assert!(app.path_verdict.is_none());
                        assert!(snapshot(&app)==before_paste);
                        if id==SHORT {
                            let other = fs::read_to_string("reverse-long.txt").unwrap();
                            let other_original = other.clone();
                            app.path_paste = Arc::new(move || Ok(other.clone()));
                            app.key(K::Char('v'),KeyModifiers::NONE);
                            drain(&mut app);
                            assert!(app.path_verdict.as_ref().unwrap().0.is_ok());
                            let mut comparison = Vec::new();
                            paint(&mut app,&mut comparison,110,30).unwrap();
                            let comparison = String::from_utf8(comparison).unwrap();
                            assert!(comparison.contains("DIFFERENT ROUTE STEP | 1 shared labeled Lean edge(s)."));
                            assert!(comparison.contains("40 -> 1") && comparison.contains("13 -> 1"));
                            assert!(comparison.contains("E save report"));
                            app.key(K::Char('e'),KeyModifiers::NONE);
                            let report = app.status.strip_prefix("Saved ").unwrap().to_owned();
                            let first = fs::read_to_string(&report).unwrap();
                            assert!(first.contains("HELD ROUTE\n") && first.contains("PASTED ROUTE\n"));
                            assert!(first.contains("40 -> 1") && first.contains("13 -> 1"));
                            assert!(first.contains("DIFFERENT ROUTE STEP") && first.contains("MATCHED IN LEAN"));
                            assert!(first.contains("not a new proof"));
                            app.key(K::Char('e'),KeyModifiers::NONE);
                            let second = app.status.strip_prefix("Saved ").unwrap();
                            assert_ne!(report,second);
                            assert_eq!(fs::read_to_string(&report).unwrap(),first);
                            assert_eq!(fs::read_to_string(second).unwrap(),first);
                            assert_eq!(fs::read_to_string("reverse-long.txt").unwrap(),other_original);
                            assert_eq!(fs::read_to_string("reverse-short.txt").unwrap(),copied);
                            named(&mut app,'o',&report);
                            assert!(app.pending.is_none() && app.path_verdict.is_some());
                            let saved = &app.historical_comparison.as_ref().unwrap().saved;
                            assert_eq!(saved.inputs.as_ref().unwrap(),&[copied.clone(),other_original.clone()]);
                            assert!(first.starts_with(&saved.report));
                            let mut history = Vec::new();
                            paint(&mut app,&mut history,110,40).unwrap();
                            let history = String::from_utf8(history).unwrap();
                            assert!(history.contains("HISTORICAL COMPARISON") && history.contains("NOT RECHECKED"));
                            assert!(history.contains("Forward step 2: 40 -> 1") && history.contains("13 -> 1"));
                            app.key(K::Char('v'),KeyModifiers::NONE);
                            assert!(app.pending.is_none());
                            app.key(K::Char('h'),KeyModifiers::NONE);
                            drain(&mut app);
                            let history = app.historical_comparison.as_ref().unwrap();
                            assert!(history.checks[0].as_ref().unwrap().as_ref().unwrap().contains("40 -> 1"));
                            assert!(history.checks[1].is_none());
                            app.key(K::Char('p'),KeyModifiers::NONE);
                            drain(&mut app);
                            let history = app.historical_comparison.as_ref().unwrap();
                            assert!(history.checks[1].as_ref().unwrap().as_ref().unwrap().contains("13 -> 1"));
                            assert!(history.checks[0].as_ref().unwrap().as_ref().unwrap().contains("40 -> 1"));
                            let mut side_by_side = Vec::new();
                            paint(&mut app,&mut side_by_side,100,36).unwrap();
                            let view = String::from_utf8(side_by_side).unwrap();
                            assert!(view.contains("DIFFERENT ROUTE STEPS | 1 shared checked Lean edge(s)"));
                            assert!(view.contains("ARCHIVED HELD INPUT") && view.contains("ARCHIVED PASTED INPUT"));
                            let (fresh,_) = view.split_once("SAVED REPORT (HISTORICAL)").unwrap();
                            assert_eq!(fresh.matches("MATCHED IN LEAN").count(),2);
                            let excerpt = app.historical_comparison.as_ref().unwrap().excerpt(0,1).unwrap();
                            app.path_paste = Arc::new(move || Ok(excerpt.clone()));
                            app.key(K::Char('v'),KeyModifiers::NONE);
                            drain(&mut app);
                            let mut source = Vec::new();
                            paint(&mut app,&mut source,100,34).unwrap();
                            let source = String::from_utf8(source).unwrap();
                            assert!(source.contains("ORIGINAL RECEIPT IN THIS REPORT"));
                            assert!(source.contains("HELD | Excerpt matched checked edge 1. No new Lean check."));
                            assert!(source.contains("MATCHED EDGE 1") && !source.contains(eventuality::REVERSE_PATH_SCHEMA));
                            app.key(K::Char('g'),KeyModifiers::NONE);
                            let mut no_gate = Vec::new();
                            paint(&mut app,&mut no_gate,100,34).unwrap();
                            assert_eq!(no_gate,source.as_bytes());
                            app.key(K::Home,KeyModifiers::NONE);
                            let mut header = Vec::new();
                            paint(&mut app,&mut header,100,34).unwrap();
                            let header = String::from_utf8(header).unwrap();
                            assert!(header.contains(eventuality::REVERSE_PATH_SCHEMA) && header.contains(SHORT));
                            app.key(K::Char('j'),KeyModifiers::NONE);
                            let mut jumped = Vec::new();
                            paint(&mut app,&mut jumped,100,34).unwrap();
                            assert_eq!(jumped,source.as_bytes());
                            app.key(K::Esc,KeyModifiers::NONE);
                            assert!(app.historical_comparison.as_ref().unwrap().source.is_none());
                            assert_eq!(fs::read_to_string(&report).unwrap(),first);
                            assert!(snapshot(&app)==before_paste && app.path_verdict.is_some());
                            app.key(K::Esc,KeyModifiers::NONE);
                            assert!(app.historical_comparison.is_none() && app.path_verdict.is_some());
                            app.key(K::Esc,KeyModifiers::NONE);
                            assert!(snapshot(&app)==before_paste);
                            app.key(K::Char('o'),KeyModifiers::NONE);
                            for ch in "reverse-short.txt".chars() { app.key(K::Char(ch),KeyModifiers::NONE); }
                            app.key(K::Enter,KeyModifiers::NONE);
                            assert!(app.historical_comparison.is_none() && app.fault);
                            assert!(app.status.contains("not a saved reverse-path comparison report"));
                            assert_eq!(fs::read_to_string(&report).unwrap(),first);
                            assert!(snapshot(&app)==before_paste);
                        }
                        let changed = if id==LONG {
                            copied.replace(&format!("forward_move={first_back} -> 1"),"forward_move=2 -> 1")
                                  .replace(&format!("read_backward=1 -> {first_back}"),"read_backward=1 -> 2")
                        } else {
                            copied.replace(eventuality::REVERSE_PATH_SCOPE,
                                &format!("edge=[body] Demo.Unconfirmed\nedge=[body] Demo.AfterGate\n{}",eventuality::REVERSE_PATH_SCOPE))
                        };
                        app.path_paste = Arc::new(move || Ok(changed.clone()));
                        app.key(K::Char('v'),KeyModifiers::NONE);
                        drain(&mut app);
                        let err = app.path_verdict.as_ref().unwrap().0.as_ref().unwrap_err();
                        let detail = err.get_ref().and_then(|e|e.downcast_ref::<eventuality::PathMismatch>());
                        if id==LONG {
                            assert!(err.to_string().contains("Step 3 differs") && detail.is_none(),"{err}");
                        } else {
                            let first = detail.expect("reference mismatch includes the first failing edge");
                            assert_eq!((first.index,first.from.as_str(),first.kind.as_str(),first.to.as_str()),
                                (2,child,"body","Demo.Unconfirmed"));
                            assert!(first.reason.contains("reference absent"));
                        }
                        let mut verdict = Vec::new();
                        paint(&mut app,&mut verdict,100,24).unwrap();
                        let verdict = String::from_utf8(verdict).unwrap();
                        assert!(verdict.contains("GATED:"));
                        if id==LONG { assert!(!verdict.contains("FIRST MISMATCH AT EDGE")); }
                        else {
                            assert!(verdict.contains("FIRST MISMATCH AT EDGE 2"));
                            assert!(verdict.contains("Pasted: [body] Demo.Unconfirmed"));
                            assert!(verdict.contains("Lean: reference absent"));
                            assert!(verdict.contains("M matched links"));
                            assert!(verdict.contains("SAME ROUTE STEP | 1 shared labeled Lean edge(s)."));
                            app.key(K::Char('e'),KeyModifiers::NONE);
                            let file = app.status.strip_prefix("Saved ").unwrap();
                            let report = fs::read_to_string(file).unwrap();
                            assert!(report.contains("GATED:") && report.contains("edge 2"));
                            assert!(report.contains("Later pasted links were not checked."));
                            let checked = report.lines().find(|line|line.starts_with("Checked path: ")).unwrap();
                            assert!(checked.contains(child) && !checked.contains("Demo.Unconfirmed"));
                            let file = file.to_owned();
                            named(&mut app,'o',&file);
                            app.key(K::Char('p'),KeyModifiers::NONE);
                            drain(&mut app);
                            let history = app.historical_comparison.as_ref().unwrap();
                            assert!(history.checks[0].is_none());
                            let gated = history.checks[1].as_ref().unwrap().as_ref().unwrap_err();
                            assert!(gated.to_string().contains("edge 2") && gated.to_string().contains("Demo.Unconfirmed"));
                            app.key(K::Char('h'),KeyModifiers::NONE);
                            drain(&mut app);
                            let mut side_by_side = Vec::new();
                            paint(&mut app,&mut side_by_side,100,32).unwrap();
                            let view = String::from_utf8(side_by_side).unwrap();
                            assert!(view.contains("SAME ROUTE STEP | 1 shared checked Lean edge(s) | Before gate only"));
                            assert!(view.contains("COMPARISON GATED AT EDGE 2"));
                            assert!(view.contains("HELD | No checked edge at this position."));
                            assert!(view.contains("PASTED | GATED: [body] Demo.Unconfirmed"));
                            assert!(!view.contains("FIRST DIFFERING CHECKED EDGE"));
                            assert!(view.contains("MATCHED IN LEAN") && view.contains("GATED:"));
                            app.key(K::Right,KeyModifiers::NONE);
                            assert!(app.historical_comparison.as_ref().unwrap().opened.is_none());
                            assert!(app.pending.is_none() && snapshot(&app)==before_paste);
                            let gated_excerpt = app.historical_comparison.as_ref().unwrap().excerpt(1,1).unwrap();
                            app.path_paste = Arc::new(move || Ok(gated_excerpt.clone()));
                            app.key(K::Char('v'),KeyModifiers::NONE);
                            drain(&mut app);
                            let mut source = Vec::new();
                            paint(&mut app,&mut source,100,32).unwrap();
                            let source = String::from_utf8(source).unwrap();
                            assert!(source.contains("MATCHED EDGE 1") && source.contains("GATED EDGE 2") && source.contains("NOT CHECKED EDGE 3"));
                            assert!(source.contains("Demo.Unconfirmed") && source.contains("Demo.AfterGate"));
                            assert!(source.contains("PASTED | Excerpt matched checked edge 1. No new Lean check."));
                            app.key(K::Char('g'),KeyModifiers::NONE);
                            let mut at_gate = Vec::new();
                            paint(&mut app,&mut at_gate,100,32).unwrap();
                            let at_gate = String::from_utf8(at_gate).unwrap();
                            assert!(at_gate.contains("GATED EDGE 2") && at_gate.contains("Lean: reference absent"));
                            assert!(at_gate.contains("NOT CHECKED EDGE 3") && !at_gate.contains("MATCHED EDGE 1"));
                            app.key(K::Right,KeyModifiers::NONE);
                            app.key(K::Enter,KeyModifiers::NONE);
                            assert!(app.pending.is_none() && app.historical_comparison.as_ref().unwrap().opened.is_none());
                            assert!(snapshot(&app)==before_paste);
                            app.key(K::Char('j'),KeyModifiers::NONE);
                            let mut back = Vec::new();
                            paint(&mut app,&mut back,100,32).unwrap();
                            assert_eq!(back,source.as_bytes());
                            assert_eq!(fs::read_to_string(&file).unwrap(),report);
                            app.key(K::Esc,KeyModifiers::NONE);
                            app.key(K::Esc,KeyModifiers::NONE);
                        }
                        app.key(K::Char('m'),KeyModifiers::NONE);
                        if id==LONG { assert!(app.prefix_cursor.is_none()); }
                        else {
                            assert_eq!(app.prefix_cursor,Some((0,0)));
                            app.key(K::Right,KeyModifiers::NONE);
                            app.key(K::Right,KeyModifiers::NONE);
                            app.key(K::Enter,KeyModifiers::NONE);
                            assert_eq!(app.prefix_cursor,Some((1,0)));
                            let mut prefix = Vec::new();
                            paint(&mut app,&mut prefix,100,24).unwrap();
                            let prefix = String::from_utf8(prefix).unwrap();
                            assert!(prefix.contains("MATCHED LEAN PREFIX") && prefix.contains(child));
                            assert!(prefix.contains("edge 2 remains gated") && !prefix.contains("Demo.Unconfirmed"));
                            assert!(app.pending.is_none() && snapshot(&app)==before_paste);
                            app.key(K::Esc,KeyModifiers::NONE);
                            assert!(app.prefix_cursor.is_none() && app.path_verdict.is_some());
                        }
                        app.key(K::Esc,KeyModifiers::NONE);
                        assert!(app.path_verdict.is_none() && snapshot(&app)==before_paste);
                        assert_eq!(std::fs::read_to_string(receipt_path).unwrap(),copied);
                        assert_eq!(app.step_pins,pins);
                        app.path_clipboard = |_| Err(io::Error::other("clipboard locked"));
                        app.key(K::Char('c'),KeyModifiers::NONE);
                        assert!(app.fault && app.status.contains("clipboard locked"));
                        assert!(!app.status.contains("Copied"));
                        app.key(K::Tab,KeyModifiers::NONE);
                        assert_eq!(app.reverse_trace.as_ref().unwrap().declaration.as_ref().unwrap().path.last().unwrap().name,child);
                        app.key(K::Backspace,KeyModifiers::NONE);
                        let trace = app.reverse_trace.as_ref().unwrap();
                        let browser = trace.declaration.as_ref().unwrap();
                        assert_eq!(browser.path.len(),1);
                        assert_eq!(browser.path[0].selected,selected);
                        app.key(K::Enter,KeyModifiers::NONE);
                        app.key(K::Tab,KeyModifiers::NONE);
                        app.key(K::Left,KeyModifiers::NONE);
                        app.key(K::Esc,KeyModifiers::NONE);
                        let trace = app.reverse_trace.as_ref().unwrap();
                        assert!(trace.declaration.is_none());
                        assert_eq!((trace.run.route_id().as_str(),trace.current()),(id,(1,1)));
                        let expected: &[(u16,u8)] = if id==LONG {&[(13,3),(40,4),(202,5)]} else {&[(40,4),(202,5)]};
                        for &state in expected {
                            app.key(K::Left,KeyModifiers::NONE);
                            app.key(K::Char('2'),KeyModifiers::NONE);
                            let trace = app.reverse_trace.as_ref().unwrap();
                            assert_eq!(trace.current(),state);
                            assert_eq!(trace.run.route_id(),id);
                        }
                        app.key(K::Left,KeyModifiers::NONE);
                        assert_eq!(app.reverse_trace.as_ref().unwrap().current(),(202,5));
                        app.key(K::Char('k'),KeyModifiers::NONE);
                        assert!(app.pending.is_none() && app.fault && app.status.contains("no earlier step"));
                        app.key(K::Home,KeyModifiers::NONE);
                        assert_eq!(app.reverse_trace.as_ref().unwrap().current(),(1,1));
                        assert!(!app.fault);
                        app.key(K::Esc,KeyModifiers::NONE);
                        assert!(app.reverse_trace.is_none() && app.eventual_pair.is_none());
                        assert_eq!(app.cursor,cursor);
                        assert_eq!(app.step_pins,pins);
                    }
                    app.key(K::Enter,KeyModifiers::NONE);
                    drain(&mut app);
                    assert!(!app.fault,"{}",app.status);
                    let side = app.eventual_side.unwrap();
                    let pair = app.eventual_pair.as_ref().unwrap();
                    assert_eq!((pair.runs[side].input.pin,pair.runs[side].input.source,pair.runs[1-side].input.source),(1,witness,other));
                    let proof = app.step_proof.as_ref().unwrap();
                    let eventuality::Outcome::Reached(steps) = &pair.runs[side].outcome else {panic!("witness gated");};
                    assert_eq!((proof.step,steps[proof.step].from,steps[proof.step].to),(step,from,to));
                    assert_eq!(pair.runs[side].route_id(),id);
                    if alternate {
                        let last = steps.last().unwrap();
                        assert_eq!((steps.len(),last.from,last.to),if id==LONG {(3,13,1)} else {(2,40,1)});
                    }
                    assert_eq!(proof.path.last().unwrap(),TARGET);
                    println!("Recipient: B=1 A={witness}, {id}, step {} {from} -> {to}, exact edge to {TARGET}",step+1);
                    app.key(K::Char('b'),KeyModifiers::NONE);
                }
                app.key(K::Char('g'),KeyModifiers::NONE);
                drain(&mut app);
                assert!(!app.fault,"{}",app.status);
                let batch = app.last_batch.as_ref().unwrap();
                assert_eq!((batch.passed(),batch.modules.len(),batch.steps.len()),(2,2,2));
                named(&mut app,'e',name);
                let html = fs::read_to_string(&receipt).unwrap();
                assert!(html.contains("Attached eventuality moves"));
                if alternate {
                    assert!(html.contains(LONG) && html.contains(SHORT) && html.contains("202 -&gt; 40"));
                    assert_eq!(html.matches("FIRST WIDTH SPLIT | STEP 2").count(),1);
                    assert!(html.contains("B=1 A=202: 4 -&gt; 1 vs 4 -&gt; 3"));
                    assert!(html.contains("does not rerun Lean or add a new verification claim"));
                    let (_,comparison) = html.split_once("<h2 id=width-splits>").unwrap();
                    let (split,_) = comparison.split_once("</section>").unwrap();
                    assert!(split.contains("Shared checked prefix: <code>202 -&gt; 40</code>"));
                    let mut ids = BTreeSet::new();
                    for n in 1..=2 {
                        assert_eq!(html.matches(&format!("id=\"move-{n}\"")).count(),1);
                        let (_,label) = split.split_once(&format!("href=\"#move-{n}\">Move pin {n}: <code>")).unwrap();
                        let (id,entry) = label.split_once("</code>").unwrap();
                        let (entry,_) = entry.split_once("</li>").unwrap();
                        let expected = if id==LONG {"40 -&gt; 13 (width 4 -&gt; 3)"} else {"40 -&gt; 1 (width 4 -&gt; 1)"};
                        assert!(entry.contains(&format!("Move at split: <code>{expected}</code>")));
                        let tail = if id==LONG {"40 -&gt; 13 -&gt; 1"} else {"40 -&gt; 1"};
                        assert!(entry.contains(&format!("Return to B=1: <code>{tail}</code>")));
                        assert!(!entry.contains("202 -&gt; 40"));
                        ids.insert(id);
                        let (_,card) = html.split_once(&format!("id=\"move-{n}\"")).unwrap();
                        let (_,title) = card.split_once("<h3>").unwrap();
                        let (title,_) = title.split_once("</h3>").unwrap();
                        assert!(title.contains(&format!("| w{} |",id.strip_prefix("width-v1:").unwrap())));
                    }
                    assert_eq!(ids,BTreeSet::from([LONG,SHORT]));
                    let path = route_text(eventuality::STEP,&vec![("body".into(),TARGET.into())]);
                    assert!(split.contains(&format!("Shared exact Lean path: <code>{}</code>",path.replace('<',"&lt;").replace('>',"&gt;"))));
                    assert!(!html.contains("<script"));
                } else {
                    assert!(html.contains("40 -&gt; 13") && html.contains("43 -&gt; 16"));
                    assert!(!html.contains("Width route comparison"));
                }
                assert_eq!(fs::read(&input).unwrap(),received);
                println!("Recipient: 2/2 module checks, fresh HTML receipt, incoming bundle unchanged.");
            }
            Ok(other) => panic!("unknown handoff phase: {other}"),
            Err(_) => {
                let base = repo_root().join(".lake/build/proof-view").join(format!("handoff-{}",std::process::id()));
                let sender = base.join("sender");
                let receiver = base.join("receiver");
                fs::create_dir(&base).unwrap();
                fs::create_dir(&sender).unwrap();
                fs::create_dir(&receiver).unwrap();
                let launch = |phase:&str,dir:&Path| {
                    let output = Command::new(env::current_exe().unwrap())
                        .args(["gui::tests::repo_proof_bundle_handoff","--exact","--ignored","--nocapture"])
                        .current_dir(dir).env("SIGNAL_Y_HANDOFF_PHASE",phase).output().unwrap();
                    print!("{}",String::from_utf8_lossy(&output.stdout));
                    assert!(output.status.success(),"{}: {}",phase,String::from_utf8_lossy(&output.stderr));
                };
                launch("sender",&sender);
                fs::copy(sender.join(&input),receiver.join(&input)).unwrap();
                launch("receiver",&receiver);
                if env::var_os("SIGNAL_Y_HANDOFF_KEEP").is_some() {
                    println!("Sample bundle and receipt retained under {}",base.file_name().unwrap().to_string_lossy());
                } else {
                    fs::remove_dir_all(base).unwrap();
                }
            }
        }
    }

    #[test]
    #[ignore = "requires the built Lean module and Windows proof-view runtime"]
    fn rebuild_rechecks_into_new_copy_without_overwriting_original() {
        use std::fs;
        let cancel = AtomicBool::new(false);
        let run = |text| eventuality::run(eventuality::inputs(text).unwrap(),&cancel).unwrap();
        let pair = eventuality::Comparison {runs:[run("1 202 3 5"),run("1 205 3 5")]};
        let view = eventuality::step_query(&pair.runs[0])().unwrap();
        let target = "SignalY.ThreeLatticeSequence.cycle";
        let proof = StepProof {step:1, view:Box::new(view.clone()),
            path:vec![eventuality::STEP.into(),target.into()],selected:0};
        let pins = BTreeSet::from([eventuality::attach_step(&pair,0,&proof).unwrap(),
            eventuality::attach_step(&pair,1,&proof).unwrap()]);
        let route = pins.first().unwrap().route.clone();
        let bundle = BTreeMap::from([(eventuality::STEP.into(),BTreeSet::from([vec![]])),
            (target.into(),BTreeSet::from([route]))]);
        let pid = std::process::id();
        let old = format!("rebuild-old-{pid}");
        let new = format!("rebuild-new-{pid}");
        let rejected = format!("rebuild-rejected-{pid}");
        let file = |name: &str| format!("signal-y-bundle-{name}.sybundle");
        let old_path = file(&old);
        let new_path = file(&new);
        let rejected_path = file(&rejected);
        let actual_sha = &pair.runs[0].sha;
        let earlier_sha = if actual_sha=="f".repeat(64).as_str() {"0".repeat(64)} else {"f".repeat(64)};
        let original = eventuality::encode_bundle(&bundle_tsv(&old,eventuality::STEP,&bundle),&pins).unwrap()
            .replace(&format!("artifact_sha256={actual_sha}"),&format!("artifact_sha256={earlier_sha}"));
        let save_source = |body: &str| {
            let mut f = OpenOptions::new().create_new(true).write(true).open(&old_path).unwrap();
            f.write_all(body.as_bytes()).unwrap();
        };
        save_source(&original);

        let command = |app: &mut App,key:char,arg:&str| {
            app.key(K::Char(key), if key.is_uppercase() {KeyModifiers::SHIFT} else {KeyModifiers::NONE});
            for c in arg.chars() { app.key(K::Char(c),KeyModifiers::NONE); }
            app.key(K::Enter,KeyModifiers::NONE);
            if let Some(job) = app.pending.take() {
                let result = job.recv_timeout(Duration::from_secs(55)).unwrap();
                app.cancellation = None;
                app.accept(result);
            }
        };
        let mut app = App::new();
        app.key(K::Char('h'),KeyModifiers::NONE);
        assert!(app.file_prompt.is_none() && app.gate_report.is_none());
        command(&mut app,'l',&old);
        assert!(app.fault && app.status.contains("Shift+L") && app.view.is_none(),"{}",app.status);
        let progress = &app.gate_report.as_ref().unwrap().progress;
        assert_eq!((progress.attachments,progress.paths,progress.witness_runs,progress.moves),(None,0,0,0));
        assert!(progress.stage.next_evidence().contains("recorded Lean build"));
        command(&mut app,'L',&format!("{old} | {}",old.to_uppercase()));
        assert!(app.fault && app.status.contains("two different"),"{}",app.status);
        command(&mut app,'L',&format!("{old} | {new}"));
        assert!(!app.fault && app.status.contains("2 attached moves") && app.view.is_none(),"{}",app.status);
        assert_eq!(fs::read_to_string(&old_path).unwrap(),original);
        let copy = fs::read_to_string(&new_path).unwrap();
        assert!(!copy.contains(&earlier_sha) && copy.matches(&format!("artifact_sha256={actual_sha}")).count()==2);
        command(&mut app,'L',&format!("{old} | {new}"));
        assert!(app.fault && app.status.contains("already exists"),"{}",app.status);
        assert_eq!(fs::read_to_string(&new_path).unwrap(),copy);

        let wrong_route = original.replacen("other_route_id=width-v1:5-4-3-1","other_route_id=width-v1:5-4-2-1",1);
        assert_ne!(wrong_route,original);
        fs::write(&old_path,&wrong_route).unwrap();
        command(&mut app,'L',&format!("{old} | {rejected}"));
        assert!(app.fault && app.status.contains("A=205") &&
            app.status.contains("saved width-v1:5-4-2-1; Lean returned width-v1:5-4-3-1"),"{}",app.status);
        assert!(app.gate_report.as_ref().unwrap().progress.stage.next_evidence().contains("both recorded width routes"));
        assert!(!Path::new(&rejected_path).exists());
        assert_eq!(fs::read_to_string(&old_path).unwrap(),wrong_route);

        let corrupted = original.replace("move=43\t16\t4\t3","move=43\t17\t4\t3");
        assert_ne!(corrupted,original);
        fs::write(&old_path,&corrupted).unwrap();
        command(&mut app,'L',&format!("{old} | {rejected}"));
        assert!(app.fault && app.status.contains("saved move does not match"),"{}",app.status);
        assert!(!Path::new(&rejected_path).exists());
        assert_eq!(fs::read_to_string(&old_path).unwrap(),corrupted);
        for detail in ["B=1 A=205", "step 2", "saved 43 -> 17", "Lean returned 43 -> 16"] {
            assert!(app.status.contains(detail),"missing {detail}: {}",app.status);
        }
        let mut frame = Vec::new();
        paint(&mut app,&mut frame,85,23).unwrap();
        let frame = String::from_utf8(frame).unwrap();
        assert!(frame.contains("GATE DETAILS") && frame.contains("43 -> 16"));
        assert!(frame.contains("h export last bundle gate report"));
        let report_name = format!("rebuild-move-{pid}");
        let report_file = format!("signal-y-gate-{report_name}-report.html");
        // Deliberately remove the fixture after capturing the gate. Export
        // cannot reopen the source bundle or rerun its failed transfer.
        fs::remove_file(&old_path).unwrap();
        command(&mut app,'h',&report_name);
        assert!(!app.fault && app.status.starts_with("Exported "),"{}",app.status);
        let html = fs::read_to_string(&report_file).unwrap();
        for needle in ["GATED / No result admitted",&old,&rejected,"B=1 A=205","step 2",
            "saved 43 -&gt; 17","Lean returned 43 -&gt; 16","not written by this attempt",
            "Matched 2/2 exact Lean paths","1/2 saved moves","2 distinct witness runs",
            "Check the named witness at the saved step"] {
            assert!(html.contains(needle),"missing {needle}: {html}");
        }
        assert!(!Path::new(&old_path).exists() && !Path::new(&rejected_path).exists());
        command(&mut app,'h',&report_name);
        assert!(app.fault && app.status.contains("already exists"),"{}",app.status);
        assert_eq!(fs::read_to_string(&report_file).unwrap(),html);
        command(&mut app,'H',&report_name);
        assert!(!app.fault && app.status.ends_with("-report.txt"),"{}",app.status);
        let txt_file = format!("signal-y-gate-{report_name}-report.txt");
        let plain = fs::read_to_string(&txt_file).unwrap();
        for needle in ["GATED / No result admitted",&old,&rejected,"Matched 2/2 exact Lean paths",
            "1/2 saved moves","Check the named witness at the saved step","Lean returned 43 -> 16"] {
            assert!(plain.contains(needle),"missing {needle}: {plain}");
        }
        assert!(!Path::new(&old_path).exists() && !Path::new(&rejected_path).exists());
        command(&mut app,'H',&report_name);
        assert!(app.fault && app.status.contains("already exists"),"{}",app.status);
        assert_eq!(fs::read_to_string(&txt_file).unwrap(),plain);
        assert_eq!(fs::read_to_string(&report_file).unwrap(),html);
        fs::remove_file(txt_file).unwrap();
        fs::remove_file(report_file).unwrap();

        let edge = original.replacen("edge=body\tSignalY.ThreeLatticeSequence.cycle",
            "edge=type only\tSignalY.ThreeLatticeSequence.cycle",1);
        assert_ne!(edge,original);
        fs::write(&old_path,&edge).unwrap();
        command(&mut app,'L',&format!("{old} | {rejected}"));
        for detail in ["B=1 A=202","step 2","edge 1: SignalY.ProofView.Eventuality.step_from",
            "-[type only]-> SignalY.ThreeLatticeSequence.cycle","Lean reports [body]"] {
            assert!(app.fault && app.status.contains(detail),"missing {detail}: {}",app.status);
        }
        assert!(!Path::new(&rejected_path).exists());
        assert_eq!(fs::read_to_string(&old_path).unwrap(),edge);

        let gated = original.replacen("selected=202\t5\t3","selected=201\t5\t3",1);
        assert_ne!(gated,original);
        fs::write(&old_path,&gated).unwrap();
        command(&mut app,'L',&format!("{old} | {rejected}"));
        assert!(app.fault && app.status.contains("B=1 A=201") && app.status.contains("projected 0"),"{}",app.status);
        assert!(!Path::new(&rejected_path).exists());
        assert_eq!(fs::read_to_string(&old_path).unwrap(),gated);
        command(&mut app,'l',&new);
        assert!(!app.fault && app.status.contains("2 attached moves"),"{}",app.status);
        assert!(app.gate_report.is_none(),"successful reopen should not offer the old gate");
        assert_eq!(app.step_pins[eventuality::STEP].iter().map(|p|(p.held,p.witness,p.from,p.to)).collect::<Vec<_>>(),
            [(1,202,40,13),(1,205,43,16)]);
        assert_eq!(app.bundles[eventuality::STEP],bundle);
        for path in [&old_path,&new_path] {fs::remove_file(path).unwrap();}
        for run in pair.runs {fs::remove_file(run.receipt).unwrap();}
    }

    #[test]
    #[ignore = "requires the built Lean module and Windows proof-view runtime"]
    fn portable_step_receipt_requires_the_move_and_exact_reference() {
        use std::fs;
        let cancel = AtomicBool::new(false);
        let run = |text| eventuality::run(eventuality::inputs(text).unwrap(),&cancel).unwrap();
        let pair = eventuality::Comparison {runs:[run("1 202 3 5"),run("1 205 3 5")]};
        let view = eventuality::step_query(&pair.runs[0])().unwrap();
        let target = "SignalY.ThreeLatticeSequence.cycle";
        let proof = StepProof { step:1,view:Box::new(view),path:vec![eventuality::STEP.into(),target.into()],selected:0 };
        let name = format!("portable-step-test-{}",std::process::id());
        let file = export::save_step(&pair,0,&proof,&name).unwrap();
        let dir = repo_root().join(".lake/build/proof-view");
        let path = dir.join(file);
        let original = fs::read_to_string(&path).unwrap();

        let reopen = |app: &mut App, path: &str| {
            app.key(K::Char('E'),KeyModifiers::SHIFT);
            for c in path.chars() { app.key(K::Char(c),KeyModifiers::NONE); }
            app.key(K::Enter,KeyModifiers::NONE);
            let output=app.pending.take().expect("portable reopen did not start").recv_timeout(Duration::from_secs(35)).unwrap();
            app.cancellation=None;
            app.accept(output);
        };
        let mut app = App::new();
        reopen(&mut app,&name);
        assert!(!app.fault && app.eventual_side==Some(0),"{}",app.status);
        assert_eq!(app.step_proof.as_ref().unwrap().path.last().unwrap(),target);
        let mut frame = Vec::new();
        paint(&mut app,&mut frame,146,35).unwrap();
        let frame = String::from_utf8(frame).unwrap();
        assert!(frame.contains("STEP 2: 40 -> 13") && frame.contains("OTHER WITNESS A=205 RETAINED"));
        app.key(K::Char('p'),KeyModifiers::NONE);
        app.key(K::Char('p'),KeyModifiers::NONE);
        assert_eq!(app.step_pins[eventuality::STEP].len(),1);
        assert_eq!(app.bundles[eventuality::STEP][target].len(),1);
        app.key(K::Char('2'),KeyModifiers::NONE);
        app.key(K::Down,KeyModifiers::NONE);
        app.key(K::Enter,KeyModifiers::NONE);
        let checked=app.pending.take().unwrap().recv_timeout(Duration::from_secs(25)).unwrap();
        app.accept(checked);
        let index=app.step_proof.as_ref().unwrap().view.nodes[eventuality::STEP].refs.iter().position(|(_,to)|to==target).unwrap();
        for _ in 0..index { app.key(K::Down,KeyModifiers::NONE); }
        app.key(K::Enter,KeyModifiers::NONE);
        app.key(K::Char('p'),KeyModifiers::NONE);
        let pins=&app.step_pins[eventuality::STEP];
        assert_eq!(pins.iter().map(|p|(p.held,p.witness,p.from,p.to)).collect::<Vec<_>>(),[(1,202,40,13),(1,205,43,16)]);
        assert_eq!(app.bundles[eventuality::STEP][target].len(),1);
        app.key(K::Char('b'),KeyModifiers::NONE);
        assert!(app.step_bundle_open);
        let mut visible = Vec::new();
        paint(&mut app,&mut visible,146,35).unwrap();
        let visible = String::from_utf8(visible).unwrap();
        assert!(visible.contains("ATTACHED MOVE WITNESSES") && visible.contains("A=202") && visible.contains("A=205"));
        let enter_name = |gui:&mut App,key:char| {
            gui.key(K::Char(key),KeyModifiers::NONE);
            for c in name.chars() { gui.key(K::Char(c),KeyModifiers::NONE); }
            gui.key(K::Enter,KeyModifiers::NONE);
        };
        enter_name(&mut app,'s');
        assert!(!app.fault && app.status.contains(".sybundle"),"{}",app.status);
        let saved = std::path::PathBuf::from(format!("signal-y-bundle-{name}.sybundle"));
        let data = fs::read_to_string(&saved).unwrap();
        enter_name(&mut app,'s');
        assert!(app.fault && fs::read_to_string(&saved).unwrap()==data);
        fs::remove_file(&path).unwrap();
        let mut fresh = App::new();
        enter_name(&mut fresh,'l');
        let result = fresh.pending.take().expect("bundle reopen did not start").recv_timeout(Duration::from_secs(50)).unwrap();
        fresh.cancellation = None;
        fresh.accept(result);
        assert!(!fresh.fault && fresh.status.contains("2 attached moves"),"{}",fresh.status);
        assert_eq!(fresh.bundles,app.bundles);
        assert_eq!(fresh.step_pins[eventuality::STEP].iter().map(|p|(p.held,p.witness,p.from,p.to)).collect::<Vec<_>>(),[(1,202,40,13),(1,205,43,16)]);
        // Once reopened, the bundle carries the checked numeric routes.
        // Neither the bundle file nor the original step HTML is needed to navigate.
        fs::remove_file(&saved).unwrap();
        let mut frame = Vec::new();
        paint(&mut fresh,&mut frame,146,35).unwrap();
        let frame = String::from_utf8(frame).unwrap();
        assert!(frame.contains("MOVE B=1 | A=202") && frame.contains("MOVE B=1 | A=205"));
        for (side,witness,other,movement) in [(0,202,205,"40 -> 13"),(1,205,202,"43 -> 16")] {
            let row = fresh.rows().iter().position(|(_,label)|label.starts_with(&format!("MOVE B=1 | A={witness}"))).unwrap();
            fresh.key(K::Home,KeyModifiers::NONE);
            fresh.focus = 0;
            fresh.cursor[0] = 0;
            for _ in 0..row { fresh.key(K::Down,KeyModifiers::NONE); }
            fresh.key(K::Enter,KeyModifiers::NONE);
            let result = fresh.pending.take().expect("move open did not start").recv_timeout(Duration::from_secs(25)).unwrap();
            fresh.cancellation = None;
            fresh.accept(result);
            assert!(!fresh.fault && fresh.eventual_side==Some(side),"{}",fresh.status);
            assert_eq!(fresh.step_proof.as_ref().unwrap().path.last().unwrap(),target);
            assert_eq!(fresh.eventual_pair.as_ref().unwrap().runs[1-side].input.source,other);
            let mut frame = Vec::new();
            paint(&mut fresh,&mut frame,146,35).unwrap();
            let frame = String::from_utf8(frame).unwrap();
            assert!(frame.contains(movement) && frame.contains(&format!("OTHER WITNESS A={other} RETAINED")));
            fresh.key(K::Char('z'),KeyModifiers::NONE);
            assert!(fresh.step_proof.is_none() && fresh.eventual_side==Some(side));
            fresh.key(K::Char('z'),KeyModifiers::NONE);
            assert!(fresh.eventual_pair.is_some() && fresh.eventual_side.is_none());
            fresh.key(K::Char('b'),KeyModifiers::NONE);
            assert!(fresh.eventual_pair.is_none() && fresh.bundle_anchor.is_none());
            assert_eq!(fresh.cursor[0],row);
            assert_eq!(fresh.step_pins[eventuality::STEP].len(),2);
        }
        let changed = data.replace("move=43\t16\t4\t3","move=43\t17\t4\t3");
        assert_ne!(data,changed);
        fs::write(&saved,&changed).unwrap();
        enter_name(&mut fresh,'l');
        let result = fresh.pending.take().unwrap().recv_timeout(Duration::from_secs(50)).unwrap();
        fresh.cancellation = None;
        fresh.accept(result);
        assert!(fresh.fault && fresh.status.contains("saved move does not match"),"{}",fresh.status);
        assert_eq!(fresh.step_pins[eventuality::STEP].len(),2);
        assert_eq!(fs::read_to_string(&saved).unwrap(),changed);
        let (truncated,_) = data.rsplit_once("\n--checked-step--\n").unwrap();
        fs::write(&saved,truncated).unwrap();
        enter_name(&mut fresh,'l');
        let result = fresh.pending.take().unwrap().recv_timeout(Duration::from_secs(20)).unwrap();
        fresh.cancellation = None;
        fresh.accept(result);
        assert!(fresh.fault && fresh.status.contains("Invalid checked bundle"),"{}",fresh.status);
        assert_eq!(fresh.step_pins[eventuality::STEP].len(),2);
        let mut source = OpenOptions::new().write(true).create_new(true).open(&path).unwrap();
        source.write_all(original.as_bytes()).unwrap();
        drop(source);
        fs::remove_file(saved).unwrap();
        app.key(K::Char('g'),KeyModifiers::NONE);
        let receiver = app.pending.take().unwrap();
        loop {
            let result = receiver.recv_timeout(Duration::from_secs(35)).unwrap();
            let done=matches!(&result,Ok(Reply::Batch(_)));
            app.accept(result);
            if done { break; }
        }
        app.cancellation = None;
        let batch=app.last_batch.as_ref().unwrap();
        assert_eq!(batch.passed(),2);
        let receipt=Path::new(".").join(format!("signal-y-bundle-{name}-receipt.html"));
        assert!(app.bundle_file(BundleFile::Export,&name).unwrap().starts_with("Exported "));
        let bundle_html=fs::read_to_string(&receipt).unwrap();
        for label in ["Attached eventuality moves","A=202","A=205","40 -&gt; 13","43 -&gt; 16","&lt;-[body]- SignalY.ThreeLatticeSequence.cycle"]{
            assert!(bundle_html.contains(label),"bundle missing {label}");
        }
        fs::remove_file(receipt).unwrap();
        app.key(K::Char('z'),KeyModifiers::NONE);
        assert!(!app.step_bundle_open && app.eventual_side==Some(1) && app.step_proof.as_ref().unwrap().path.last().unwrap()==target);

        for (suffix,changed,message) in [
            ("move",original.replace("move=40\t13\t4\t3","move=40\t14\t4\t3"),"saved move does not match"),
            ("edge",original.replace("edge=body\tSignalY.ThreeLatticeSequence.cycle","edge=type only\tSignalY.ThreeLatticeSequence.cycle"),"reference path does not match"),
            ("build",original.replace(&format!("artifact_sha256={}",pair.runs[0].sha),&format!("artifact_sha256={}","f".repeat(64))),"Build differs"),
        ] {
            assert_ne!(changed,original);
            let edited=dir.join(format!("{name}-{suffix}.html"));
            let mut file=OpenOptions::new().write(true).create_new(true).open(&edited).unwrap();
            file.write_all(changed.as_bytes()).unwrap();
            drop(file);
            reopen(&mut app,edited.file_name().unwrap().to_str().unwrap());
            assert!(app.fault && app.step_proof.is_none() && app.eventual_pair.is_none() && app.status.contains(message),"{}",app.status);
            assert_eq!(fs::read_to_string(&edited).unwrap(),changed);
            fs::remove_file(edited).unwrap();
        }
        assert_eq!(fs::read_to_string(&path).unwrap(),original);
        fs::remove_file(path).unwrap();
    }

    #[test]
    #[ignore = "requires the built Lean module and Windows proof-view runtime"]
    fn compare_saved_eventuality_routes_in_terminal() {
        use std::fs;
        let repo = repo_root();
        let mut app = App::new();
        fn enter(app: &mut App, text: &str) {
            for c in text.chars() { app.key(K::Char(c), KeyModifiers::NONE); }
            app.key(K::Enter, KeyModifiers::NONE);
            let output = app.pending.take().expect("task not launched").recv_timeout(Duration::from_secs(35)).unwrap();
            app.cancellation = None;
            app.accept(output);
        }
        fn compare(app: &mut App, a: &Path, b: &Path) {
            app.key(K::Char('X'), KeyModifiers::SHIFT);
            enter(app,&format!("{} | {}",a.file_name().unwrap().to_str().unwrap(),b.file_name().unwrap().to_str().unwrap()));
        }
        let mut files = Vec::new();
        for spec in ["1 202 3 5","1 202 1 5","1 205 3 5","2 202 3 5","1 203 3 5"] {
            app.key(K::Char('u'),KeyModifiers::NONE);
            enter(&mut app,spec);
            let path = app.eventual_run.as_ref().expect(&app.status).receipt.clone();
            let content = fs::read_to_string(&path).unwrap();
            files.push((path,content));
        }
        let [a,b,c,d,e] = files.as_slice() else { panic!("five test receipts required"); };
        compare(&mut app,&a.0,&b.0);
        assert!(app.eventual_pair.as_ref().expect(&app.status).summary().contains("only the budget changed"));
        let mut screen = Vec::new();
        paint(&mut app,&mut screen,146,35).unwrap();
        let screen = String::from_utf8(screen).unwrap();
        assert!(screen.contains("202 -> 40 -> 13 -> 1") && screen.contains("REACHED  202 -> 1"));
        compare(&mut app,&a.0,&c.0);
        assert!(app.eventual_pair.as_ref().expect(&app.status).summary().contains("Different retained witnesses"));
        for (key,label,witness,other) in [('1',"LEFT ROUTE",202,205),('2',"RIGHT ROUTE",205,202)] {
            app.key(K::Char(key),KeyModifiers::NONE);
            assert!(app.pending.is_none());
            let selected = &app.eventual_pair.as_ref().unwrap().runs[app.eventual_side.unwrap()];
            assert_eq!((selected.input.pin,selected.input.source),(1,witness));
            let mut frame = Vec::new();
            paint(&mut app,&mut frame,146,35).unwrap();
            let frame = String::from_utf8(frame).unwrap();
            assert!(frame.contains(label) && frame.contains(&format!("OTHER WITNESS A={other} RETAINED")));
            assert!(frame.contains(&format!("first witness A={witness}")) && frame.contains("FRESH LEAN RECHECK"));
        }
        app.key(K::Char('1'),KeyModifiers::NONE);
        app.key(K::Down,KeyModifiers::NONE);
        app.key(K::Enter,KeyModifiers::NONE);
        let output = app.pending.take().expect("step proof was not queried").recv_timeout(Duration::from_secs(25)).unwrap();
        app.accept(output);
        let proof = app.step_proof.as_ref().expect(&app.status);
        assert_eq!(proof.step,1);
        assert_eq!(proof.view.root,eventuality::STEP);
        let cycle = "SignalY.ThreeLatticeSequence.cycle";
        let r = proof.view.nodes[eventuality::STEP].refs.iter().position(|(_,name)|name == cycle).unwrap();
        for _ in 0..r { app.key(K::Down,KeyModifiers::NONE); }
        app.key(K::Enter,KeyModifiers::NONE);
        assert_eq!(app.step_proof.as_ref().unwrap().path.last().unwrap(),cycle);
        let mut frame = Vec::new();
        paint(&mut app,&mut frame,146,35).unwrap();
        let frame = String::from_utf8(frame).unwrap();
        assert!(frame.contains("B=1 HELD") && frame.contains("STEP 2: 40 -> 13"));
        assert!(frame.contains("OTHER WITNESS A=205 RETAINED") && frame.contains("AT  SignalY.ThreeLatticeSequence.cycle"));
        let file_name = format!("step-test-{}",std::process::id());
        let output = repo.join(".lake/build/proof-view").join(format!("signal-y-step-{file_name}-receipt.html"));
        let export = |app: &mut App| {
            app.key(K::Char('e'),KeyModifiers::NONE);
            for c in file_name.chars() { app.key(K::Char(c),KeyModifiers::NONE); }
            app.key(K::Enter,KeyModifiers::NONE);
        };
        export(&mut app);
        assert!(!app.fault && app.status.starts_with("Exported"),"{}",app.status);
        let html = fs::read_to_string(&output).unwrap();
        for text in ["Held B=1","Left route","40 &rarr; 13","Other witness A=205",
            eventuality::STEP,"[body] <code>SignalY.ThreeLatticeSequence.cycle</code>","schema=signal-y-step-pin-v2",
            "selected_route_id=width-v1:5-4-3-1","other_route_id=width-v1:",
            &app.eventual_pair.as_ref().unwrap().runs[0].sha] { assert!(html.contains(text),"receipt missing {text}"); }
        assert!(!html.contains("<script") && !html.contains(&repo.to_string_lossy().to_string()));
        export(&mut app);
        assert!(app.fault && app.status.contains("not overwritten"),"{}",app.status);
        assert_eq!(fs::read_to_string(&output).unwrap(),html);
        fs::remove_file(output).unwrap();

        app.key(K::Backspace,KeyModifiers::NONE);
        assert_eq!(app.step_proof.as_ref().unwrap().path,[eventuality::STEP]);
        app.key(K::Char('z'),KeyModifiers::NONE);
        assert!(app.step_proof.is_none() && app.eventual_side == Some(0) && app.eventual_step == 1);
        app.key(K::Char('z'),KeyModifiers::NONE);
        assert!(app.eventual_side.is_none());
        let held = app.eventual_pair.as_ref().unwrap();
        assert_eq!((&held.runs[0].receipt,&held.runs[1].receipt),(&a.0,&c.0));
        compare(&mut app,&a.0,&e.0);
        let checked_pair = app.eventual_pair.as_ref().expect(&app.status);
        assert!(matches!(checked_pair.runs[0].outcome,eventuality::Outcome::Reached(_)) && matches!(checked_pair.runs[1].outcome,eventuality::Outcome::Gated{..}));
        app.key(K::Char('2'),KeyModifiers::NONE);
        assert!(app.fault && app.pending.is_none());
        app.key(K::Enter,KeyModifiers::NONE);
        assert!(app.step_proof.is_none() && app.pending.is_none() && app.status.contains("no step proof"));
        let mut gated_frame = Vec::new();
        paint(&mut app,&mut gated_frame,146,35).unwrap();
        let gated_frame = String::from_utf8(gated_frame).unwrap();
        assert!(gated_frame.contains("GATED AT THE RETAINED WITNESS") && !gated_frame.contains("PROVED  /  TARGET REACHED"));
        app.key(K::Esc,KeyModifiers::NONE);
        assert!(app.eventual_side.is_none() && app.eventual_pair.is_some());
        compare(&mut app,&a.0,&d.0);
        assert!(app.eventual_pair.is_none() && app.fault && app.status.contains("Hold one B"),"{}",app.status);

        let changed = b.1.lines().map(|line| {
            if line.starts_with("sha256=") { format!("sha256={}","f".repeat(64)) } else { line.into() }
        }).collect::<Vec<_>>().join("\n");
        let stale = repo.join(".lake/build/proof-view").join(format!("{}-stale.txt",b.0.file_stem().unwrap().to_str().unwrap()));
        let mut file = OpenOptions::new().write(true).create_new(true).open(&stale).unwrap();
        file.write_all(changed.as_bytes()).unwrap();
        drop(file);
        compare(&mut app,&a.0,&stale);
        assert!(app.eventual_pair.is_none() && app.fault && app.status.contains("Build differs"),"{}",app.status);
        assert_eq!(fs::read_to_string(&stale).unwrap(),changed);
        fs::remove_file(stale).unwrap();
        for (path,data) in files { assert_eq!(fs::read_to_string(path).unwrap(),data); }
    }

    #[test]
    #[ignore = "requires the built Lean module and Windows proof-view runtime"]
    fn saved_eventuality_reopen_through_terminal_commands() {
        fn key(app: &mut App, key: K) { assert!(app.key(key,KeyModifiers::NONE)); }
        fn type_in(app: &mut App, text: &str) {
            for c in text.chars() { key(app,K::Char(c)); }
            key(app,K::Enter);
        }
        fn wait(app: &mut App) {
            let result = app.pending.take().expect("no task launched").recv_timeout(Duration::from_secs(30)).unwrap();
            app.cancellation = None;
            app.accept(result);
        }
        fn reopen(app: &mut App, name: &str) {
            key(app,K::Char('U'));
            type_in(app,name);
            assert!(!app.run_visible);
            wait(app);
        }
        let mut a = App::new();
        key(&mut a,K::Char('u'));
        type_in(&mut a,"1 202 3 5");
        wait(&mut a);
        let r = a.eventual_run.as_ref().expect(&a.status);
        let original = r.receipt.clone();
        let sha = r.sha.clone();
        let data = std::fs::read_to_string(&original).unwrap();
        reopen(&mut a,original.file_name().unwrap().to_str().unwrap());
        assert!(a.run_visible && !a.fault && a.status.contains("Fresh recheck: PROVED"),"{}",a.status);
        let mut frame = Vec::new();
        paint(&mut a,&mut frame,146,35).unwrap();
        let frame = String::from_utf8(frame).unwrap();
        assert!(frame.contains("FRESH LEAN RECHECK") && frame.contains(&sha[..12]));
        assert_eq!(std::fs::read_to_string(&original).unwrap(),data);

        let stem = original.file_stem().unwrap().to_str().unwrap();
        for (suffix,body,expected) in [
            ("stale", data.replacen(&format!("sha256={sha}"), &format!("sha256={}","f".repeat(64)),1), "Build differs"),
            ("changed", data.replace("5|4|202|40|","5|4|202|41|").replace("4|3|40|13|","4|3|41|13|"), "Fresh Lean events differ"),
            ("crlf", data.replace("\n","\r\n"), "Fresh recheck: PROVED"),
        ] {
            let name = format!("{stem}-{suffix}.txt");
            let path = original.with_file_name(&name);
            let mut out = OpenOptions::new().write(true).create_new(true).open(&path).unwrap();
            out.write_all(body.as_bytes()).unwrap();
            drop(out);
            reopen(&mut a,&name);
            assert_eq!(std::fs::read_to_string(&path).unwrap(),body);
            std::fs::remove_file(path).unwrap();
            assert!(a.status.contains(expected),"{}",a.status);
            if suffix == "crlf" { assert!(!a.fault && a.run_visible); }
            else { assert!(a.fault && !a.run_visible && a.eventual_run.is_none()); }
        }
        key(&mut a,K::Char('u'));
        type_in(&mut a,"2 202 3 5");
        wait(&mut a);
        let gated = a.eventual_run.as_ref().expect(&a.status).receipt.clone();
        let content = std::fs::read_to_string(&gated).unwrap();
        reopen(&mut a,gated.to_str().unwrap());
        assert!(a.run_visible && a.fault && a.status.contains("Fresh recheck: GATED"),"{}",a.status);
        assert_eq!(std::fs::read_to_string(gated).unwrap(),content);
    }


    #[test]
    fn frame_crops_controls_and_counts_wide_columns() {
        assert_eq!(clip("a\u{1b}\u{754c}b", 3), "a\u{754c}");
        assert_eq!(wrap("a\u{754c}b", 3), ["a\u{754c}", "b"]);
    }
}

fn paint_referent_ball(ball: &referent_ball::Ball, out: &mut impl Write, w: u16, rows: u16) -> io::Result<()> {
    let left=w*27/100;
    let mid=w*40/100;
    let mx=left+1;
    let rx=mx+mid+1;
    let end=rows-4;
    line(out,0,0,w,"  SIGNAL Y / DISCRETE REFERENT BALL",VIOLET,TOP)?;
    for y in 4..end {
        line(out,left,y,1,"\u{2502}",RULE,BASE)?;
        line(out,rx-1,y,1,"\u{2502}",RULE,BASE)?;
    }
    line(out,0,4,left,"01  WORKFLOW",VIOLET,PANEL)?;
    line(out,mx,4,mid,"02  REFERENT",CYAN,ACTIVE)?;
    line(out,rx,4,w-rx,"03  LEAN CHECK",BLUE,PANEL)?;
    for (i,item) in ["State the referent","Enter A B r shift","Check the affine lock"].iter().enumerate() {
        line(out,0,6+i as u16,left,item,INK,BASE)?;
    }
    let mut rows_center=Vec::new();
    if let Some(stated)=&ball.stated {
        rows_center.push("STATED".into());
        rows_center.push(stated.referent.clone());
        rows_center.push("Four integers: A B r shift".into());
        rows_center.push(format!("> {}_",ball.move_input));
        if let Some([a,b,r,s])=ball.submitted.map(|v|v.map(i64::from)) {
            rows_center.push(String::new());
            rows_center.push("SUBMITTED MOVE   before -> after".into());
            rows_center.push(format!("A: {a} -> {}",a+s));
            rows_center.push(format!("B: {b} -> {}",b+s));
            rows_center.push(format!("Shift: {s:+}   Claimed r: {r:+}"));
            rows_center.push(format!("Actual B - A: {:+} -> {:+}",b-a,(b+s)-(a+s)));
        }
    } else {
        rows_center.push("EMPTY / NO REFERENT".into());
        rows_center.push("State what you want to learn or build.".into());
        rows_center.push(format!("> {}_",ball.input));
    }
    for (i,part) in rows_center.iter().flat_map(|s|wrap(s,mid as usize)).take((end-6) as usize).enumerate() {
        line(out,mx,6+i as u16,mid,&part,INK,BASE)?;
    }
    let status=if ball.status.is_empty() {"No Lean verdict."} else {&ball.status};
    for (i,part) in wrap(status,(w-rx) as usize).iter().take((end-6) as usize).enumerate() {
        line(out,rx,6+i as u16,w-rx,part,if ball.pending.is_some(){GOLD}else{INK},BASE)?;
    }
    line(out,0,end+1,w,if ball.stated.is_some() {
        "  Enter checks the move   Esc returns   Ctrl+C exits"
    } else {"  Enter states the referent   Esc returns   Ctrl+C exits"},INK,BASE)?;
    line(out,0,end+2,w,"  This checks the affine displacement only, not membership or residue.",DIM,BASE)?;
    queue!(out,ResetColor)?;
    out.flush()
}

#[cfg(test)]
#[test]
#[ignore = "requires the pinned local Windows Lean toolchain"]
fn public_referent_ball_keyboard_and_lean() {
    let root=std::env::temp_dir().join(format!("sy-public-ball-test-{}",std::process::id()));
    let mut app=App::new();
    assert!(app.key(K::F(6),KeyModifiers::NONE));
    let mut frame=Vec::new();
    paint(&mut app,&mut frame,110,25).unwrap();
    assert!(String::from_utf8(frame).unwrap().contains("EMPTY / NO REFERENT"));
    app.referent_ball.input="Integer pair shifted together".into();
    app.referent_ball.state_in(&root).unwrap();
    for c in "-1 1 2 -4".chars(){app.key(K::Char(c),KeyModifiers::NONE);}
    assert!(app.key(K::Enter,KeyModifiers::NONE));
    let mut frame=Vec::new();
    paint(&mut app,&mut frame,110,25).unwrap();
    assert!(String::from_utf8(frame).unwrap().contains("Orbiting now"));
    let deadline=Instant::now()+Duration::from_secs(90);
    while app.referent_ball.pending.is_some() && Instant::now()<deadline {
        app.referent_ball.poll();
        std::thread::sleep(Duration::from_millis(20));
    }
    assert!(app.referent_ball.status.starts_with("Lean checked"),"{}",app.referent_ball.status);
    let mut frame=Vec::new();
    paint(&mut app,&mut frame,110,25).unwrap();
    let frame=String::from_utf8(frame).unwrap();
    assert!(frame.contains("Lean checked") && !frame.contains("Orbiting now"));
    assert!(frame.contains("A: -1 -> -5") && frame.contains("B: 1 -> -3"));
    assert!(frame.contains("Actual B - A: +2 -> +2"));
    assert_eq!(app.referent_ball.submitted,Some([-1,1,2,-4]));
    let capture=std::env::var_os("SIGNAL_Y_VIEWER_TEST_CAPTURE").map(std::path::PathBuf::from);
    if let Some(dir)=&capture {std::fs::write(dir.join("03-locked.ansi"),frame.as_bytes()).unwrap();}
    for _ in 0..app.referent_ball.move_input.len(){app.key(K::Backspace,KeyModifiers::NONE);}
    for c in "-1 1 3 -4".chars(){app.key(K::Char(c),KeyModifiers::NONE);}
    let mut edited=Vec::new();
    paint(&mut app,&mut edited,110,25).unwrap();
    let edited=String::from_utf8(edited).unwrap();
    assert!(edited.contains("Edited input. Not checked.") && !edited.contains("Lean checked"));
    assert!(!edited.contains("SUBMITTED MOVE") && app.referent_ball.submitted.is_none());
    if let Some(dir)=&capture {std::fs::write(dir.join("06-edited.ansi"),edited.as_bytes()).unwrap();}
    app.key(K::Enter,KeyModifiers::NONE);
    let deadline=Instant::now()+Duration::from_secs(90);
    while app.referent_ball.pending.is_some() && Instant::now()<deadline {
        app.referent_ball.poll();
        std::thread::sleep(Duration::from_millis(20));
    }
    let mut rejected=Vec::new();
    paint(&mut app,&mut rejected,110,25).unwrap();
    let rejected=String::from_utf8(rejected).unwrap();
    assert!(rejected.contains("Lean rejected") && rejected.contains("Claimed r: +3"));
    assert!(rejected.contains("Actual B - A: +2 -> +2"));
    assert_eq!(app.referent_ball.submitted,Some([-1,1,3,-4]));
    if let Some(dir)=&capture {std::fs::write(dir.join("04-rejected.ansi"),rejected.as_bytes()).unwrap();}
    let folder=root.join(&app.referent_ball.stated.as_ref().unwrap().id);
    let records:Vec<_>=std::fs::read_dir(folder).unwrap().filter_map(Result::ok)
        .filter_map(|e|std::fs::read_to_string(e.path().join("result.txt")).ok()).collect();
    assert_eq!(records.len(),2);
    assert!(records.iter().any(|v|v.trim()=="checked-affine-only"));
    assert!(records.iter().any(|v|v.trim()=="rejected"));
    assert!(app.key(K::Esc,KeyModifiers::NONE));
    assert!(!app.referent_ball.visible);
    std::fs::remove_dir_all(root).unwrap();
}


use super::*;
use batch::{Batch, ResultRow};
use std::fmt::Write as FmtWrite;

const SCOPE: &str = "This report records exact module replays of existing compiled Lean artifacts. A module pass is not a newly derived proof, a fresh replay of every import, or proof that the compiled artifact matches the checkout revision. It is not a signed attestation.";

fn esc(s: &str) -> String {
    let mut out = String::new();
    for c in s.chars() {
        match c {
            '&' => out.push_str("&amp;"),
            '<' => out.push_str("&lt;"),
            '>' => out.push_str("&gt;"),
            '"' => out.push_str("&quot;"),
            '\'' => out.push_str("&#39;"),
            '\n' | '\t' => out.push(c),
            c if !c.is_control() => out.push(c),
            _ => {}
        }
    }
    out
}

fn scrub_diagnostic(s: &str) -> String {
    let mut out = s.to_owned();
    let repo = repo_root().to_string_lossy();
    let mut paths = vec![(repo.into_owned(), "[checkout]")];
    for key in ["USERPROFILE", "HOME"] {
        if let Ok(a) = env::var(key) {
            let a = a.trim().to_owned();
            if a.len() > 3 && Path::new(&a).is_absolute() { paths.push((a, "[home]")); }
        }
    }
    for (a, label) in paths {
        if a.len() > 3 {
            let variants = [a.clone(), a.replace('\\', "/")];
            for variant in variants {
                if cfg!(windows) {
                    while let Some(i) = out.to_ascii_lowercase().find(&variant.to_ascii_lowercase()) {
                        out.replace_range(i..i+variant.len(), label);
                    }
                } else {
                    out = out.replace(&variant, label);
                }
            }
        }
    }
    out.chars().filter(|c| matches!(c,'\n'|'\t') || !c.is_control()).collect()
}

fn diagnostic(s: &str) -> String {
    esc(&scrub_diagnostic(s))
}

fn status_class(s: &str) -> &str {
    match s { "PASS" | "MODULE PASS" => "pass", "FAIL" | "MODULE FAIL" => "fail", _ => "gate" }
}

fn html_start(title: &str) -> String {
    let mut html = String::from(r#"<!doctype html><html lang="en"><meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1">
<meta http-equiv="Content-Security-Policy" content="default-src 'none'; style-src 'unsafe-inline'; base-uri 'none'; form-action 'none'">
"#);
    let _ = write!(html,"<title>Signal Y | {}</title>",esc(title));
    html.push_str(r#"<style>
:root{color-scheme:dark;background:#101923;color:#e3edf4;font:16px/1.5 system-ui,sans-serif}
body{max-width:62rem;margin:auto;padding:2rem 1rem 4rem} h1,h2,p{margin:0 0 .8rem} h1{font-size:clamp(1.7rem,6vw,2.8rem)}
header{border-bottom:1px solid #456078;padding-bottom:1.2rem;margin-bottom:1.5rem}
.eyebrow,h2,a{color:#72e2dd} .eyebrow{font-size:.85rem;letter-spacing:.1em}
.card{background:#182839;border:1px solid #36516b;border-radius:.5rem;padding:1rem;margin:.6rem 0}
.metrics{display:flex;flex-wrap:wrap;gap:.8rem;color:#b4ccd9;margin:1rem 0}
.metrics span{border:1px solid #36516b;border-radius:.3rem;padding:.35rem .6rem}
.pass{color:#99e6ad}.fail{color:#ff9ba4}.gate{color:#fac376}.muted{color:#b2c9d7}
code{overflow-wrap:anywhere} pre{white-space:pre-wrap;overflow-wrap:anywhere}
details{margin:.6rem 0} summary{cursor:pointer} li{margin:.4rem 0} section{margin:1.6rem 0}
</style><body>"#);
    html
}

pub(super) fn render(b: &Batch, name: &str) -> String {
    let mut html = html_start("Bundle check receipt");
    let _ = write!(html, "<header><p class=eyebrow>SIGNAL Y / PROOF OBSERVATORY</p><h1>Bundle check receipt</h1>\
        <p>{}</p><p>Held result: <code>{}</code></p><p class=muted>{}</p>\
        <div class=metrics><span>{}/{} pins covered by a passing module</span><span>{} module result(s)</span><span>{}</span></div>\
        <p class=muted>Run started at Unix time {} · checkout HEAD (not a build identity): <code>{}</code> · pinned toolchain: <code>{}</code></p></header>",
        esc(name), esc(&b.root), SCOPE, b.passed(), b.pins.len(), b.modules.len(),
        if b.cancelled { "Cancelled; partial results" } else { "Run finished" },
        b.started.map_or_else(|| "unavailable".into(), |n| n.to_string()), esc(b.revision.as_deref().unwrap_or("unavailable")),
        esc(b.toolchain.as_deref().unwrap_or("unavailable")));
    let anchors: BTreeMap<&str, usize> = b.modules.keys().enumerate().map(|(i,n)| (n.as_str(),i+1)).collect();
    html.push_str("<main><section><h2>Referent pins and exact routes</h2>");
    for pin in &b.pins {
        let (status, _, reason) = b.label(pin);
        let _ = write!(html,"<article class=card><p><strong class={}>{}</strong> <code>{}</code></p>\
            <p class=muted>Defining module: <code>{}</code> · {} recorded route(s)</p>",
            status_class(status),status,esc(&pin.name),esc(&pin.module),pin.routes);
        if pin.gate.is_none() {
            if let Some(anchor) = anchors.get(pin.module.as_str()) {
                let _ = write!(html, "<p><a href=\"#module-{anchor}\">Shared module receipt</a></p>");
            }
        }
        if let Some(reason) = reason {
            let _ = write!(html, "<p class=gate>{}</p>", diagnostic(reason));
        }
        if let Some(routes) = b.recorded.get(&pin.name) {
            let _ = write!(html,"<details open><summary>Exact recorded routes{}</summary><ol>", if pin.gate.is_some() { " (gated)" } else { "" });
            for r in routes {
                let _ = write!(html,"<li><code>{}</code></li>",esc(&route_text(&b.root,r)));
            }
            html.push_str("</ol></details>");
        }
        html.push_str("</article>");
    }
    let splits = eventuality::width_splits(&b.steps);
    if !splits.is_empty() {
        html.push_str("</section><section aria-labelledby=width-splits><h2 id=width-splits>Width route comparison</h2><p class=muted>Compared from the attached, checked width sequences. This summary does not rerun Lean or add a new verification claim.</p>");
        for split in splits {
            let _ = write!(html,"<article class=card><h3>{}</h3><p><code>{}</code></p>",
                esc(&split.heading()),esc(&split.detail()));
            if split.routes>2 {
                let _ = write!(html,"<p>{} distinct width routes.</p>",split.routes);
            }
            let prefix = split.shared_prefix();
            if let Some((_,text)) = &prefix {
                let _ = write!(html,"<p>Shared checked prefix: <code>{}</code></p>",esc(text));
            } else {
                html.push_str("<p>Shared checked prefix: not available from complete checked runs.</p>");
            }
            let _ = write!(html,"<p>Shared exact Lean path: <code>{}</code></p><ul aria-label=\"Source move pins\">",
                esc(&route_text(&b.root,split.proof_route)));
            for source in split.sources {
                let number = source.number;
                let _ = write!(html,"<li><a href=\"#move-{number}\">Move pin {number}: <code>{}</code></a>",esc(source.id));
                if let Some(movement) = source.checked_move() {
                    let _ = write!(html,"<br>Move at split: <code>{}</code>",esc(&movement));
                } else {
                    html.push_str("<br>Move at split: not available from a checked run.");
                }
                if let Some(rest) = source.return_to_held(prefix.as_ref().map_or(0,|(count,_)|*count)) {
                    let _ = write!(html,"<br>Return to B={}: <code>{}</code>",split.held,esc(&rest));
                } else {
                    html.push_str("<br>Return to B: not available from a complete checked run.");
                }
                html.push_str("</li>");
            }
            html.push_str("</ul></article>");
        }
    }
    if !b.steps.is_empty() {
        html.push_str("</section><section><h2>Attached eventuality moves</h2><p class=muted>These inputs and exact paths were attached from checked runs. Module replay below does not rerun the numeric moves or certify the input source.</p>");
        for (index,pin) in b.steps.iter().enumerate() {
            let number = index+1;
            let _ = write!(html,"<article class=card id=\"move-{number}\"><h3>{}</h3><p>Other retained witness A={}.</p><p>{}</p><p>Artifact SHA-256: <code>{}</code></p><p>Exact Lean path: <code>{}</code></p></article>",
                esc(&pin.label()),pin.other,esc(&pin.evidence),esc(&pin.sha),esc(&route_text(&b.root,&pin.route)));
        }
    }
    html.push_str("</section><section><h2>Exact module replay receipts</h2>");
    if b.modules.is_empty() { html.push_str("<p>No module replay receipt recorded.</p>"); }
    for (m,row) in &b.modules {
        let anchor = anchors[m.as_str()];
        let _ = write!(html,"<article class=card id=\"module-{anchor}\"><p><code>{}</code></p>",esc(m));
        match row {
            ResultRow::Replayed(r) => {
                let status = if r.passed { "PASS" } else { "FAIL" };
                let _ = write!(html,"<p><strong class={}>{}</strong> · {} ms · exit {}</p>\
                    <p class=muted>Check: <code>{}</code></p><details><summary>Lean diagnostics</summary><pre>{}</pre></details>",
                    status_class(status),status,r.elapsed.as_millis(),r.exit.map_or_else(|| "unavailable".into(),|n|n.to_string()),
                    esc(&r.command),
                    diagnostic(&r.output.iter().take(250).cloned().collect::<Vec<_>>().join("\n")));
                if r.output.len() > 250 { html.push_str("<p class=muted>Diagnostic display limited to 250 lines.</p>"); }
            }
            ResultRow::Gated(reason) => { let _ = write!(html,"<p class=gate>GATED</p><pre>{}</pre>",diagnostic(reason)); }
        }
        html.push_str("</article>");
    }
    html.push_str("</section></main></body></html>\n");
    html
}

pub(super) fn save(batch: &Batch, name: &str, root: &str, bundle: &Bundle) -> Result<String,String> {
    if !good_bundle_name(name) { return Err("Receipt name: 1-48 letters, digits, dashes or underscores.".into()); }
    if root != batch.root || bundle != &batch.recorded {
        return Err("This bundle changed after the check. Press g to check the current pins before exporting.".into());
    }
    let file = format!("signal-y-bundle-{name}-receipt.html");
    write_new(file,render(batch,name))
}

fn write_new(file: String, content: String) -> Result<String,String> {
    let mut handle = OpenOptions::new().write(true).create_new(true).open(&file)
        .map_err(|e| if e.kind() == io::ErrorKind::AlreadyExists {
            format!("Receipt already exists: {file}. Existing files are not overwritten.")
        } else { format!("Could not create {file}: {e}") })?;
    if let Err(e) = handle.write_all(content.as_bytes()).and_then(|_| handle.sync_all()) {
        drop(handle);
        return Err(format!("Could not finish {file}: {e}. The file may be incomplete."));
    }
    Ok(file)
}

const REVERSE_COMPARISON_LIMIT: u64 = 128 * 1024;
const REVERSE_INPUTS: &str = "\n[signal-y-reverse-comparison-inputs-v1]\n";

pub(super) struct SavedReverseComparison {
    pub(super) report: String,
    pub(super) inputs: Option<[String;2]>,
}

fn split_reverse_comparison(text: String) -> Result<SavedReverseComparison,String> {
    let Some((report,tail)) = text.split_once(REVERSE_INPUTS) else {
        return Ok(SavedReverseComparison {report:text,inputs:None});
    };
    let bad = || "Comparison receipt appendix is incomplete or altered.".to_owned();
    let (sizes,data) = tail.split_once('\n').ok_or_else(bad)?;
    let (a,b) = sizes.split_once(' ').ok_or_else(bad)?;
    let a = a.parse::<usize>().map_err(|_|bad())?;
    let b = b.parse::<usize>().map_err(|_|bad())?;
    if a == 0 || b == 0 || a.checked_add(b)!=Some(data.len()) { return Err(bad()); }
    let held = data.get(..a).ok_or_else(bad)?;
    let pasted = data.get(a..).ok_or_else(bad)?;
    Ok(SavedReverseComparison {report:report.to_owned(),inputs:Some([held.to_owned(),pasted.to_owned()])})
}

pub(super) fn save_reverse_comparison(value: &eventuality::ReversePathComparison) -> Result<String,String> {
    use std::time::{SystemTime, UNIX_EPOCH};
    let stamp = SystemTime::now().duration_since(UNIX_EPOCH).map_err(|err|err.to_string())?.as_nanos();
    let [held,pasted] = &value.inputs;
    let content = format!("{}{REVERSE_INPUTS}{} {}\n{held}{pasted}",value.report,held.len(),pasted.len());
    if content.len() as u64 > REVERSE_COMPARISON_LIMIT { return Err("Comparison report exceeds 128 KiB.".into()); }
    write_new(format!("signal-y-reverse-comparison-{}-{stamp}.txt",std::process::id()),content)
}

pub(super) fn open_reverse_comparison(path: &str) -> Result<SavedReverseComparison,String> {
    use std::io::Read;
    const LIMIT: u64 = REVERSE_COMPARISON_LIMIT;
    let path = Path::new(path.strip_prefix('"').and_then(|s|s.strip_suffix('"')).unwrap_or(path));
    if !path.extension().is_some_and(|ext| ext.eq_ignore_ascii_case("txt")) {
        return Err("Choose a saved comparison .txt file.".into());
    }
    let meta = std::fs::metadata(path).map_err(|e| format!("Cannot open comparison report: {e}"))?;
    if !meta.is_file() || meta.len() > LIMIT {
        return Err("Choose a regular comparison report no bigger than 128 KiB.".into());
    }
    let file = std::fs::File::open(path).map_err(|e| format!("Cannot open comparison report: {e}"))?;
    let mut text = String::new();
    file.take(LIMIT+1).read_to_string(&mut text).map_err(|e|format!("Cannot read comparison report: {e}"))?;
    if text.len() as u64 > LIMIT { return Err("Comparison report exceeds 128 KiB.".into()); }
    if text.lines().next() != Some("Signal Y | Reverse-path comparison") {
        return Err("This is not a saved reverse-path comparison report.".into());
    }
    split_reverse_comparison(text)
}

#[test]
fn historical_comparison_appends_exact_inputs_or_remains_legacy() {
    let a = "held\r\n";
    let b = "\u{feff}pasted\n";
    let text = |n,m| format!("Report{REVERSE_INPUTS}{n} {m}\n{a}{b}");
    let parsed = split_reverse_comparison(text(a.len(),b.len())).unwrap();
    assert_eq!(parsed.report,"Report");
    assert_eq!(parsed.inputs.unwrap(),[a,b]);
    assert!(split_reverse_comparison(text(a.len()+1,b.len()-1)).is_err());
    assert!(split_reverse_comparison(text(a.len(),b.len()+1)).is_err());
    assert!(split_reverse_comparison("Older report".into()).unwrap().inputs.is_none());
}

pub(super) struct GateReport {
    pub(super) source: String,
    pub(super) requested_copy: Option<String>,
    pub(super) reason: String,
    pub(super) progress: eventuality::RecheckProgress,
}

fn gate_checked_summary(progress: &eventuality::RecheckProgress) -> String {
    match progress.attachments {
        Some(total) => format!("Parsed {total} attachment records. Matched {}/{total} exact Lean paths and \
            {}/{total} saved moves. Lean returned {} distinct witness runs (a return is not necessarily a \
            reached endpoint). Proof-pin table: {}.",progress.paths,progress.moves,progress.witness_runs,
            if progress.pin_table {"matched"} else {"not cleared"}),
        None => "Bundle validation stopped before dependency or witness checks ran.".into(),
    }
}

fn render_gate_text(report: &GateReport) -> String {
    let transfer = match &report.requested_copy {
        Some(copy) => format!("Requested copy: signal-y-bundle-{copy}.sybundle (not written by this attempt)"),
        None => "Action: reopen against the same recorded Lean build.".into(),
    };
    format!("Signal Y | Bundle gate handoff\nGATED / No result admitted\n\n\
        Source bundle: signal-y-bundle-{}.sybundle\n{transfer}\n\n\
        Checked before the gate:\n{}\n\nNext evidence needed:\n{}\n\n\
        What stopped the transfer:\n{}\n\n\
        This report records the first blocking condition. It does not certify the bundle, rerun the check, or change the source or current pins.\n",
        report.source,gate_checked_summary(&report.progress),report.progress.stage.next_evidence(),scrub_diagnostic(&report.reason))
}

pub(super) fn save_gate_text(report: &GateReport, name: &str) -> Result<String,String> {
    if !good_bundle_name(name) { return Err("Report name: 1-48 letters, digits, dashes or underscores.".into()); }
    write_new(format!("signal-y-gate-{name}-report.txt"),render_gate_text(report))
}

fn render_gate_report(report: &GateReport) -> String {
    let mut html = html_start("Bundle gate report");
    let _ = write!(html,"<header><p class=eyebrow>SIGNAL Y / PROOF OBSERVATORY</p>\
        <h1>Bundle gate report</h1><p class=gate>GATED / No result admitted</p></header>\
        <main><section class=card><h2>Attempted transfer</h2>\
        <p>Source bundle: <code>signal-y-bundle-{}.sybundle</code></p>",esc(&report.source));
    if let Some(copy) = &report.requested_copy {
        let _ = write!(html,"<p>Requested copy: <code>signal-y-bundle-{}.sybundle</code> (not written by this attempt)</p>",esc(copy));
    } else {
        html.push_str("<p>Action: reopen against the same recorded Lean build.</p>");
    }
    let progress = &report.progress;
    let _ = write!(html,"</section><section class=card><h2>Handoff summary</h2><h3>Checked before the gate</h3><p>{}</p>",
        esc(&gate_checked_summary(progress)));
    let _ = write!(html,"<h3>Next evidence needed</h3><p>{}</p></section>\
        <section class=card><h2>What stopped the transfer</h2>\
        <pre>{}</pre></section><p class=muted>This report records the first blocking condition from that attempt. \
        It does not certify the bundle, rerun the check, or change the source or current pins.</p></main></body></html>\n",
        esc(progress.stage.next_evidence()),diagnostic(&report.reason));
    html
}

pub(super) fn save_gate_report(report: &GateReport, name: &str) -> Result<String,String> {
    if !good_bundle_name(name) { return Err("Report name: 1-48 letters, digits, dashes or underscores.".into()); }
    write_new(format!("signal-y-gate-{name}-report.html"),render_gate_report(report))
}


fn render_comparison(pair: &orbit::Comparison, name: &str) -> Result<String,String> {
    let receipt = pair.receipt.as_ref().ok_or("No checked Lean comparison receipt to export.")?;
    let [left,right] = &pair.runs;
    if left.0.pin != right.0.pin || left.0.candidates != right.0.candidates {
        return Err("Checked inputs do not agree on one held result and source list.".into());
    }
    let b = left.0.pin;
    let candidates = left.0.candidates.iter().map(u8::to_string).collect::<Vec<_>>().join(", ");
    let mut html = html_start("Orbit comparison receipt");
    let _ = write!(html, "<header><p class=eyebrow>SIGNAL Y / PROOF OBSERVATORY</p><h1>Orbit comparison receipt</h1>\
        <p>{}</p><div class=metrics><span>Held result B={b}</span><span>Compatible sources: {candidates}</span><span>\
        {}</span></div><p class=muted>Bounded model: two base-three digits to one. Compatibility does not establish witness identity.</p></header>",
        esc(name), if pair.same_witness() { "Same exact witness" } else { "Distinct exact witnesses" });
    html.push_str("<main><section><h2>Checked inputs and verdicts</h2>");
    for (i,(run,focus)) in pair.runs.iter().enumerate() {
        let side = if i==0 { "Left" } else { "Right" };
        let (class,status) = if run.admitted { ("pass","Three lattices meet") } else { ("gate","Source excluded by Lean") };
        let inspected = focus.map_or_else(|| "None recorded".into(), |n| format!("A={n} (not a replacement witness)"));
        let _ = write!(html,"<article class=card><h3>{side}: {}</h3><p>Retained witness: <code>A={}</code></p>\
            <p>Inspected reverse source: {}</p><p><strong class={}>{}</strong> \
            (<a href=\"#proof-{}\">Lean declaration</a>)</p></article>",
            esc(&pair.names[i]),run.source,esc(&inspected),class,status,i+1);
    }
    let _ = write!(html,"</section><section><h2>Four concrete Lean declarations</h2>\
        <p>Lean checked these declarations for A={left_a}, A={right_a} and B={b} in {ms} ms.</p>",
        left_a=left.0.source,right_a=right.0.source,ms=receipt.elapsed.as_millis());
    let labels = ["Left lattice verdict","Right lattice verdict","Exact witness identity","Shared compatible-source list"];
    let descriptions = [
        format!("Checks {} for the retained left witness A={} under B={b}.",
            if left.0.admitted { "membership in all three lattice accounts" } else { "nonmembership in all three lattice accounts" },left.0.source),
        format!("Checks {} for the retained right witness A={} under B={b}.",
            if right.0.admitted { "membership in all three lattice accounts" } else { "nonmembership in all three lattice accounts" },right.0.source),
        if pair.same_witness() { "Checks that the two retained witness words are identical.".into() }
            else { "Checks that neither retained witness word is the other's witness.".into() },
        format!("Checks that the compatible-source list for B={b} is exactly [{candidates}]."),
    ];
    for (i,(decl,(label,meaning))) in receipt.declarations.iter().zip(labels.iter().zip(descriptions.iter())).enumerate() {
        let _ = write!(html,"<article class=card id=\"proof-{}\"><h3>{label}</h3><p><code>{}</code></p><p>{}</p></article>",
            i+1,esc(decl),esc(meaning));
    }
    let _ = write!(html,"</section><section><h2>How to rerun the check</h2>\
        <p>From the corresponding Signal Y checkout, run <code>lake env lean --trust=0 tools/proof-view/orbit_run.lean</code>\
        with these environment values:</p><pre>SIGNAL_Y_ORBIT_SOURCE={}\nSIGNAL_Y_COMPARE_RIGHT={}\nSIGNAL_Y_ORBIT_RESULT={b}</pre>\
        <p class=muted>Pinned toolchain: <code>{}</code><br>Checkout HEAD at check time (not a compiled build identity): <code>{}</code></p>\
        <p class=muted>The declarations were instantiated for this run. This report records the check; it is not an exported proof module or a signed attestation.</p>\
        </section></main></body></html>\n",left.0.source,right.0.source,
        esc(receipt.toolchain.as_deref().unwrap_or("unavailable")),esc(receipt.checkout.as_deref().unwrap_or("unavailable")));
    Ok(html)
}

pub(super) fn save_comparison(pair: &orbit::Comparison, name: &str) -> Result<String,String> {
    if !good_bundle_name(name) { return Err("Receipt name: 1-48 letters, digits, dashes or underscores.".into()); }
    let body = render_comparison(pair,name)?;
    write_new(format!("signal-y-comparison-{name}-receipt.html"),body)
}

fn render_witness_intake(receipt: &witness_intake::Receipt, note: Option<&str>, name: &str) -> String {
    let input = receipt.input;
    let b = input.b;
    let w = input.w;
    let cap = input.cap;
    let mode = input.mode;
    let words = match note { Some(n) => format!("<pre>{}</pre>",esc(n)), None => "<p>No original words were recorded.</p>".into() };
    let evidence = match mode {
        "high" => format!("Exact high trit = {w}"),
        "parity" => format!("High-trit parity = {w} ({})",if w==0 {"even"} else {"odd"}),
        _ => "No retained witness".into(),
    };
    let candidates = receipt.matches.iter().map(u8::to_string).collect::<Vec<_>>().join(", ");
    let (class,decision) = match receipt.layer {
        Some(Some(a)) => ("pass",format!("PROVED: Finite flat formed for A={a}, B={b}.")),
        Some(None) => ("gate","GATED: No flat formed under the entered evidence.".into()),
        None => ("gate","Historical candidate verdict only; no flat result recorded.".into()),
    };
    let mut html = html_start("Finite witness intake receipt");
    let _ = write!(html,"<header><p class=eyebrow>SIGNAL Y / PROOF OBSERVATORY</p><h1>Finite witness intake receipt</h1>\
        <p>{}</p><div class=metrics><span>Held result B={b}</span><span>Admitted carrier A=0..{cap}</span></div></header>\
        <main><section><h2>Original words</h2>{words}<p class=muted>These words are preserved for context. Lean checked the\
        formal inputs below, not these words.</p></section>\
        <section><h2>Formal inputs</h2><p>Projection: <code>B = A mod 3</code>. The exact high trit is\
        <code>A / 3</code> (integer division).</p><p>Retained evidence: <strong>{}</strong>.</p></section>\
        <section><h2>Lean verdict</h2><article class=card><p><strong class={}>{}</strong></p><p>{}</p>\
        <p>Complete compatible-source list: <code>[{candidates}]</code>.</p></article></section>\
        <section><h2>Checked Lean declarations</h2><ul>\
        <li><code>{}</code>: the list contains exactly the sources admitted by these inputs.</li>\
        <li><code>{}</code>: no source is listed twice.</li>\
        <li><code>{}</code>: the list supports the recorded verdict.</li></ul>\
        <p>Lean check: {} ms.</p><details><summary>Raw Lean receipt</summary><pre>{}</pre></details></section>\
        <section><h2>Rerun this check</h2>\
        <p>From the Signal Y checkout, run <code>lake env lean --trust=0 tools/proof-view/witness_intake.lean</code>\
        with these environment values:</p><pre>SIGNAL_Y_INTAKE_B={b}\nSIGNAL_Y_INTAKE_MODE={mode}\nSIGNAL_Y_INTAKE_W={w}\nSIGNAL_Y_INTAKE_CAP={cap}</pre>\
        <p class=muted>Pinned toolchain: <code>{}</code><br>Checkout HEAD at check time, not a compiled build identity: <code>{}</code>.</p>\
        <p class=muted>This is a record of a bounded run, not a signature or proof that the supplied evidence is genuine.</p></section></main></body></html>",
        esc(name),esc(&evidence),class,receipt.label(),esc(&decision),
        witness_intake::MATCHES,witness_intake::DISTINCT,witness_intake::CLASSIFY,receipt.elapsed.as_millis(),
        esc(&receipt.lean_rows.join("\n")),esc(receipt.toolchain.as_deref().unwrap_or("unavailable")),
        esc(receipt.checkout.as_deref().unwrap_or("unavailable")));
    html
}

pub(super) fn save_witness_intake(receipt: &witness_intake::Receipt, note: Option<&str>, name: &str) -> Result<String,String> {
    if !good_bundle_name(name) { return Err("Receipt name: 1-48 letters, digits, dashes or underscores.".into()); }
    write_new(format!("signal-y-intake-{name}-receipt.html"),render_witness_intake(receipt,note,name))
}

fn render_step(pair: &eventuality::Comparison, side: usize, proof: &StepProof, name: &str) -> Result<String,String> {
    let [left,right] = &pair.runs;
    if left.input.pin != right.input.pin || left.sha != right.sha || left.companion_hashes() != right.companion_hashes() {
        return Err("The two routes must share one held result and compiled artifact.".into());
    }
    let (run,other,label) = match side {
        0 => (left,right,"Left"),
        1 => (right,left,"Right"),
        _ => return Err("No selected route.".into()),
    };
    let eventuality::Outcome::Reached(steps) = &run.outcome else { return Err("A gated route has no step receipt.".into()); };
    let step = steps.get(proof.step).ok_or("No selected move on this route.")?;
    if proof.view.root != eventuality::STEP || proof.path.first() != Some(&proof.view.root)
        || proof.path.iter().any(|decl|!proof.view.nodes.contains_key(decl)) {
        return Err("The proof path does not start at this move's checked declaration.".into());
    }
    let mut edges = Vec::new();
    for hop in proof.path.windows(2) {
        let (kind,to) = proof.view.nodes[&hop[0]].refs.iter().find(|(_,to)|to == &hop[1])
            .ok_or("The saved path contains a missing Lean reference.")?;
        edges.push((kind.as_str(),to.as_str()));
    }
    let input = run.input;
    let (server,private) = run.companion_hashes();
    let sequence = std::iter::once(input.source).chain(steps.iter().map(|s|s.to))
        .map(|v|v.to_string()).collect::<Vec<_>>().join(" -> ");
    let basename = |r: &eventuality::Run| r.receipt.file_name().map_or_else(||"unavailable".into(),|n|n.to_string_lossy().into_owned());
    let mut html = html_start("Pinned eventuality step receipt");
    let _ = write!(html,"<header><p class=eyebrow>SIGNAL Y / PROOF OBSERVATORY</p><h1>Pinned eventuality step receipt</h1>        <p>{}</p><div class=metrics><span>Held B={}</span><span>{label} route</span><span>Step {}</span></div></header>        <main><section><h2>Selected move</h2><p><strong>{} &rarr; {}</strong> ({} to {} trits)</p>        <p>Retained witness A={} ({} trits); step budget {}.</p>        <p>Other witness A={} ({} trits) stays in the comparison.</p>        <p>Full selected route: <code>{}</code>.</p><p>Selected input source: <code>{}</code><br>Other input source: <code>{}</code></p></section>        <section><h2>Compiled target</h2><p>Module: <code>SignalY.ProofViewEventuality</code><br>Artifact SHA-256: <code>{}</code>        <br>Server part: <code>{}</code><br>Private part: <code>{}</code></p></section>        <section><h2>Exact Lean reference path</h2><ol><li>Step declaration <code>{}</code></li>",
        esc(name),input.pin,proof.step+1,step.from,step.to,step.from_width,step.to_width,
        input.source,input.width,input.budget,other.input.source,other.input.width,esc(&sequence),
        esc(&basename(run)),esc(&basename(other)),esc(&run.sha),
        esc(server.unwrap_or("none")),esc(private.unwrap_or("none")),esc(&proof.view.root));
    for (kind,to) in &edges {
        let _ = write!(html,"<li>[{}] <code>{}</code></li>",esc(kind),esc(to));
    }
    let _ = write!(html,"</ol><p>Width route IDs: selected <code>{}</code>; other <code>{}</code>.</p>",
        esc(&run.route_id()),esc(&other.route_id()));
    let machine = eventuality::step_record(run,other,side,proof.step,step,edges.iter().copied());
    let _ = write!(html,"<details><summary>Machine-readable step pin</summary><pre id=step-pin-v1>{}</pre></details>",esc(&machine));
    html.push_str("<p class=muted>The numeric move came from the checked route. These are references between Lean declarations, not an independently checked numeric theorem or a replay of every import. This file is not a signed attestation.</p></section></main></body></html>\n");
    Ok(html)
}

pub(super) fn save_step(pair: &eventuality::Comparison, side: usize, proof: &StepProof, name: &str) -> Result<String,String> {
    if !good_bundle_name(name) { return Err("Receipt name: 1-48 letters, digits, dashes or underscores.".into()); }
    let html = render_step(pair,side,proof,name)?;
    pair.runs[side].require_current_artifact().map_err(|e|e.to_string())?;
    let file = repo_root().join(".lake/build/proof-view").join(format!("signal-y-step-{name}-receipt.html"));
    write_new(file.to_string_lossy().into_owned(),html)?;
    Ok(file.file_name().unwrap().to_string_lossy().into_owned())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn gate_report_is_inert_and_not_an_admission() {
        let checkout = repo_root().display();
        let report = GateReport {source:"old".into(),requested_copy:Some("new".into()),reason:format!(
            "At {checkout}: B=1 A=205, step 2; <script>alert(1)</script>"
        ),progress:eventuality::RecheckProgress {stage:eventuality::GateStage::Edge,attachments:Some(2),
            paths:1,pin_table:false,witness_runs:0,moves:0}};
        let html = render_gate_report(&report);
        assert!(html.contains("default-src 'none'") && html.contains("GATED / No result admitted"));
        assert!(html.contains("signal-y-bundle-old.sybundle") && html.contains("signal-y-bundle-new.sybundle"));
        assert!(html.contains("[checkout]") && !html.contains(&checkout.to_string()));
        assert!(html.contains("&lt;script&gt;alert(1)&lt;/script&gt;") && !html.contains("<script>"));
        for text in ["Checked before the gate","Matched 1/2 exact Lean paths","0/2 saved moves",
            "0 distinct witness runs","Next evidence needed","Find the named declaration edge"] {
            assert!(html.contains(text),"missing {text}: {html}");
            assert!(render_gate_text(&report).contains(text),"plain-text handoff lost {text}");
        }
        let plain = render_gate_text(&report);
        assert!(plain.starts_with("Signal Y | Bundle gate handoff\nGATED / No result admitted"));
        assert!(plain.contains("[checkout]") && !plain.contains(&checkout.to_string()));
        assert!(!plain.contains("<html") && !plain.contains("&lt;"));
        assert_eq!(scrub_diagnostic("A=205\u{1b}\u{0}\nB=1"),"A=205\nB=1");
    }

    #[test]
    fn intake_reports_escape_words_and_never_label_ambiguity_unique() {
        let input = witness_intake::inputs("1 parity 0").unwrap();
        let receipt = witness_intake::Receipt { input,matches:vec![1,7],layer:Some(None),elapsed:Duration::ZERO,
            lean_rows:vec!["SYINTAKE|MULTIPLE|1|7".into()],toolchain:None,checkout:None };
        let html = render_witness_intake(&receipt,Some("  <script>untested</script>  "),"demo");
        assert!(html.contains("<pre>  &lt;script&gt;untested&lt;/script&gt;  </pre>"));
        assert!(html.contains("MULTIPLE MATCHES") && html.contains("A=0..8"));
        assert!(html.contains("SYINTAKE|MULTIPLE|1|7"));
        assert!(!html.contains("Proved unique") && !html.contains("<script>"));
    }
    #[test]
    fn receipt_is_inert_html_and_cannot_export_for_another_bundle() {
        let b = Batch::plan(&View::default(), &Bundle::new());
        let html = render(&b,"<script>oops</script>");
        assert!(html.contains("&lt;script&gt;oops&lt;/script&gt;"));
        assert!(!html.contains("<script>"));
        assert!(save(&b, "test", "different", &Bundle::new()).unwrap_err().contains("changed"));
        assert!(save(&b, "../test", "", &Bundle::new()).is_err());
    }
}

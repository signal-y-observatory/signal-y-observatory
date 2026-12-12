
use super::*;

pub(super) const MATCHES: &str = "SignalY.ProofView.Intake.matches_exact";
pub(super) const DISTINCT: &str = "SignalY.ProofView.Intake.matches_distinct";
pub(super) const CLASSIFY: &str = "SignalY.ProofView.Intake.classify_receipt";

#[derive(Clone,Copy)]
pub(super) struct Inputs { pub(super) b: u8, pub(super) mode: &'static str, pub(super) w: u8, pub(super) cap: u8 }
pub(super) struct Receipt {
    pub(super) input: Inputs,
    pub(super) matches: Vec<u8>,
    pub(super) layer: Option<Option<u8>>,
    pub(super) elapsed: Duration,
    pub(super) lean_rows: Vec<String>,
    pub(super) toolchain: Option<String>,
    pub(super) checkout: Option<String>,
}
impl Receipt {
    pub(super) fn label(&self) -> &'static str {
        match self.matches.len() { 0 => "NO MATCH", 1 => "ONE MATCH", _ => "MULTIPLE MATCHES" }
    }
}

pub(super) fn inputs(s: &str) -> Result<Inputs,String> {
    let p: Vec<_> = s.split_whitespace().collect();
    let err = || "Enter B (0-2), then none, high 0-2, or parity 0-1. Optional last value: max A (0-8).".to_owned();
    let natural = |v: &str, upper:u8| v.parse::<u8>().ok().filter(|n|*n<=upper);
    let (b,mode,w,cap) = match p.as_slice() {
        [b,"none"] => (*b,"none","0","8"),
        [b,"none",cap] => (*b,"none","0",*cap),
        [b,"high"|"parity",w] => (*b,if p[1]=="high" {"high"} else {"parity"},*w,"8"),
        [b,"high"|"parity",w,cap] => (*b,if p[1]=="high" {"high"} else {"parity"},*w,*cap),
        _ => return Err(err()),
    };
    Ok(Inputs {
        b:natural(b,2).ok_or_else(err)?, mode,
        w:natural(w,if mode=="parity" {1} else {2}).ok_or_else(err)?,
        cap:natural(cap,8).ok_or_else(err)?,
    })
}
fn parse(s: &str, input: Inputs, elapsed: Duration) -> io::Result<Receipt> {
    let err = || io::Error::other("Lean did not return a complete receipt for this finite intake");
    let mut rows = s.lines().filter_map(|l|l.split_once("SYINTAKE|").map(|(_,r)|r.trim()));
    let id = format!("CASE|{}|{}|{}|{}",input.b,input.mode,input.w,input.cap);
    if rows.next()!=Some("ADMITTED") || rows.next()!=Some(id.as_str()) { return Err(err()); }
    let mut matches = Vec::new();
    let verdict = loop {
        let row = rows.next().ok_or_else(err)?;
        let Some(value) = row.strip_prefix("MATCH|") else { break row; };
        let a = value.parse::<u8>().ok().filter(|n|*n<=input.cap).ok_or_else(err)?;
        if matches.last().is_some_and(|n|*n>=a) { return Err(err()); }
        matches.push(a);
    };
    let expected = match matches.as_slice() {
        [] => "NONE".into(),
        [a] => format!("ONE|{a}"),
        [a,b,..] => format!("MULTIPLE|{a}|{b}"),
    };
    if verdict != expected { return Err(err()); }
    let layer = match rows.next() {
        Some("DONE") => None, // Historical candidate-only receipt.
        Some(row) => {
            let source = match (input.mode, matches.as_slice()) {
                ("none", _) => None,
                (_, [a]) => Some(*a),
                _ => None,
            };
            let expected = source.map_or("LAYER|GATED".into(), |a| format!("LAYER|FORMED|{a}"));
            if row != expected || rows.next() != Some("DONE") { return Err(err()); }
            Some(source)
        }
        None => return Err(err()),
    };
    if rows.next().is_some() { return Err(err()); }
    let lean_rows = s.lines().filter_map(|l| l.split_once("SYINTAKE|")
        .map(|(_,row)| format!("SYINTAKE|{}",row.trim()))).collect();
    Ok(Receipt {input,matches,layer,elapsed,lean_rows,toolchain:None,checkout:None})
}
pub(super) fn run(input: Inputs,cancel: &AtomicBool) -> io::Result<Receipt> {
    let b=input.b.to_string();
    let w=input.w.to_string();
    let cap=input.cap.to_string();
    let toolchain = std::fs::read_to_string(repo_root().join("lean-toolchain")).ok().map(|s|s.trim().to_owned());
    let checkout = Command::new("git").args(["rev-parse","HEAD"]).current_dir(repo_root())
        .output().ok().filter(|out|out.status.success()).and_then(|out|String::from_utf8(out.stdout).ok()).map(|s|s.trim().to_owned());
    let (out,elapsed) = run_checker(&["lean","--trust=0","tools/proof-view/witness_intake.lean"],
        &[("SIGNAL_Y_INTAKE_B",&b),("SIGNAL_Y_INTAKE_MODE", input.mode),("SIGNAL_Y_INTAKE_W",&w),("SIGNAL_Y_INTAKE_CAP",&cap)],cancel)?;
    let stdout=String::from_utf8_lossy(&out.stdout);
    if !out.status.success() {
        let detail=stdout.lines().find(|l|l.contains("error:")).unwrap_or("no Lean intake receipt");
        return Err(io::Error::other(format!("Witness intake check failed: {detail}")));
    }
    let mut receipt = parse(&stdout,input,elapsed)?;
    if receipt.layer.is_none() { return Err(io::Error::other("Lean did not report the layer verdict")); }
    receipt.toolchain = toolchain;
    receipt.checkout = checkout;
    Ok(receipt)
}
#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn distinguishes_all_three_results_and_rejects_mismatched_receipts() {
        let many=inputs("1 parity 0").unwrap();
        let one=inputs("1 high 1").unwrap();
        let empty=inputs("1 parity 1 3").unwrap();
        let a="SYINTAKE|ADMITTED\nSYINTAKE|CASE|1|parity|0|8\nSYINTAKE|MATCH|1\nSYINTAKE|MATCH|7\nSYINTAKE|MULTIPLE|1|7\nSYINTAKE|DONE";
        let b="SYINTAKE|ADMITTED\nSYINTAKE|CASE|1|high|1|8\nSYINTAKE|MATCH|4\nSYINTAKE|ONE|4\nSYINTAKE|DONE";
        let c="SYINTAKE|ADMITTED\nSYINTAKE|CASE|1|parity|1|3\nSYINTAKE|NONE\nSYINTAKE|DONE";
        assert_eq!(parse(a,many,Duration::ZERO).unwrap().matches,[1,7]);
        assert_eq!(parse(b,one,Duration::ZERO).unwrap().matches,[4]);
        assert!(parse(c,empty,Duration::ZERO).unwrap().matches.is_empty());
        assert!(parse(&a.replace("MATCH|7","MATCH|1"),many,Duration::ZERO).is_err());
        assert!(parse(&a.replace("MULTIPLE|1|7","ONE|1"),many,Duration::ZERO).is_err());
        assert!(parse(a,one,Duration::ZERO).is_err());
        assert!(inputs("1 parity 2").is_err());
        let formed = b.replace("SYINTAKE|DONE","SYINTAKE|LAYER|FORMED|4\nSYINTAKE|DONE");
        assert_eq!(parse(&formed,one,Duration::ZERO).unwrap().layer,Some(Some(4)));
        assert!(parse(&formed.replace("FORMED|4","FORMED|7"),one,Duration::ZERO).is_err());
        let lone="SYINTAKE|ADMITTED\nSYINTAKE|CASE|1|none|0|1\nSYINTAKE|MATCH|1\nSYINTAKE|ONE|1\nSYINTAKE|LAYER|GATED\nSYINTAKE|DONE";
        let absent=inputs("1 none 1").unwrap();
        assert_eq!(parse(lone,absent,Duration::ZERO).unwrap().layer,Some(None));
        assert!(parse(&lone.replace("GATED","FORMED|1"),absent,Duration::ZERO).is_err());
    }
}

const REPORT_TITLE: &str = "<title>Signal Y | Finite witness intake receipt</title>";
const REPORT_RAW: &str = "<details><summary>Raw Lean receipt</summary><pre>";
const REPORT_WORDS: &str = "<main><section><h2>Original words</h2>";
const MAX_REPORT: u64 = 64 * 1024;

fn after_once<'a>(s: &'a str, marker: &str) -> io::Result<&'a str> {
    let (_, after) = s.split_once(marker).ok_or_else(|| io::Error::other("missing intake report section"))?;
    if after.contains(marker) { return Err(io::Error::other("duplicate intake report section")); }
    Ok(after)
}

// Read our exported text fields only. Do not render HTML, load URLs, or run scripts.
pub(super) fn decode_pre(s: &str, limit: usize) -> io::Result<String> {
    let mut decoded = String::new();
    let mut rest = s.split_once("</pre>").map(|(body,_)|body)
        .ok_or_else(||io::Error::other("unclosed intake report text field"))?;
    while let Some((i,ch)) = rest.char_indices().find(|(_,ch)|matches!(ch,'&'|'<'|'>')) {
        decoded.push_str(&rest[..i]);
        if ch != '&' { return Err(io::Error::other("unexpected markup inside intake report text")); }
        let suffix = &rest[i..];
        let result = [("&amp;",'&'),("&lt;",'<'),("&gt;",'>'),("&quot;",'"'),("&#39;",'\'')]
            .into_iter().find_map(|(tag,value)|suffix.strip_prefix(tag).map(|left|(left,value)));
        let Some((left,value)) = result else { return Err(io::Error::other("unknown escaped intake report text")); };
        decoded.push(value);
        rest = left;
    }
    decoded.push_str(rest);
    let decoded = decoded.replace("\r\n","\n");
    if decoded.len() > limit || decoded.chars().any(|c|c.is_control() && c!='\n' && c!='\t') {
        return Err(io::Error::other("invalid or oversized intake report text"));
    }
    Ok(decoded)
}

fn saved_intake(html: &str) -> io::Result<(Receipt,Option<String>)> {
    after_once(html,REPORT_TITLE)?;
    let raw = decode_pre(after_once(html,REPORT_RAW)?,4096)?;
    if !raw.lines().all(|line|line.starts_with("SYINTAKE|")) {
        return Err(io::Error::other("unrecognized lines in stored Lean receipt"));
    }
    let case = raw.lines().nth(1).ok_or_else(||io::Error::other("missing saved model inputs"))?;
    let parts: Vec<_> = case.split('|').collect();
    let ["SYINTAKE","CASE",b,mode,w,cap] = parts.as_slice() else {
        return Err(io::Error::other("invalid saved model inputs"));
    };
    let query = match *mode {
        "none" if *w == "0" => format!("{b} none {cap}"),
        "high" | "parity" => format!("{b} {mode} {w} {cap}"),
        _ => return Err(io::Error::other("invalid saved witness mode")),
    };
    let input = inputs(&query).map_err(io::Error::other)?;
    let recorded = parse(&raw,input,Duration::ZERO)?;
    let words = after_once(html,REPORT_WORDS)?;
    let note = if let Some(pre) = words.strip_prefix("<pre>") { Some(decode_pre(pre,1024)?) }
        else if words.starts_with("<p>No original words were recorded.</p>") { None }
        else { return Err(io::Error::other("invalid original-words section")); };
    Ok((recorded,note))
}

fn recheck(html: &str, check: impl FnOnce(Inputs) -> io::Result<Receipt>) -> io::Result<(Receipt,Option<String>)> {
    let (recorded,note) = saved_intake(html)?;
    let fresh = check(recorded.input)?;
    let fresh_rows: Vec<_> = fresh.lean_rows.iter().filter(|row| {
        recorded.layer.is_some() || !row.starts_with("SYINTAKE|LAYER|")
    }).map(String::as_str).collect();
    if fresh_rows != recorded.lean_rows {
        return Err(io::Error::other("saved match list or verdict disagrees with fresh Lean check"));
    }
    Ok((fresh,note))
}

pub(super) fn reopen(path_or_name: &str, cancel: &AtomicBool) -> io::Result<(Receipt,Option<String>)> {
    let path_or_name = path_or_name.trim().trim_matches('"');
    let path = if good_bundle_name(path_or_name) {
        std::path::PathBuf::from(format!("signal-y-intake-{path_or_name}-receipt.html"))
    } else {
        if path_or_name.starts_with(r"\\") || path_or_name.starts_with("//")
            || path_or_name.matches(':').count() > 1 || (path_or_name.contains(':')
                && !path_or_name.as_bytes().get(1).is_some_and(|c|*c==b':')) {
            return Err(io::Error::other("enter a local HTML file path, not a URL or network path"));
        }
        let chosen = Path::new(path_or_name);
        if chosen.extension().and_then(|e|e.to_str()).is_none_or(|e|!e.eq_ignore_ascii_case("html")) {
            return Err(io::Error::other("enter a receipt name or a local .html file path"));
        }
        chosen.to_owned()
    };
    let meta = std::fs::metadata(&path)?;
    if !meta.is_file() || meta.len() > MAX_REPORT { return Err(io::Error::other("expected a regular HTML intake receipt under 64 KB")); }
    let mut html = String::new();
    std::fs::File::open(&path)?.take(MAX_REPORT+1).read_to_string(&mut html)?;
    if html.len() as u64 > MAX_REPORT { return Err(io::Error::other("intake receipt exceeds the size limit")); }
    recheck(&html,|input|run(input,cancel))
}

#[cfg(test)]
mod archive_tests {
    use super::*;
    const RAW: &str = "SYINTAKE|ADMITTED\nSYINTAKE|CASE|1|parity|0|8\nSYINTAKE|MATCH|1\nSYINTAKE|MATCH|7\nSYINTAKE|MULTIPLE|1|7\nSYINTAKE|DONE";
    fn fixture(raw: &str) -> String {
        format!("{REPORT_TITLE}{REPORT_WORDS}<pre>   a &amp; &lt; b </pre>{REPORT_RAW}{raw}</pre></details><p>Untrusted display text</p>")
    }
    #[test]
    fn read_inert_legacy_html_and_match_a_fresh_run() {
        let (r, words) = recheck(&fixture(RAW),|input|parse(RAW,input,Duration::ZERO)).unwrap();
        assert_eq!(r.matches,[1,7]);
        assert_eq!(words.as_deref(),Some("   a & < b "));
        assert!(saved_intake(&fixture(&RAW.replace("\n","\r\n"))).is_ok());
        let altered=RAW.replace("MATCH|7","MATCH|8").replace("MULTIPLE|1|7","MULTIPLE|1|8");
        assert!(recheck(&fixture(&altered),|input|parse(RAW,input,Duration::ZERO)).is_err());
        assert!(saved_intake(&fixture(&RAW.replace("DONE","<script>"))).is_err());
        assert!(saved_intake(&(fixture(RAW)+REPORT_RAW)).is_err());
    }
}

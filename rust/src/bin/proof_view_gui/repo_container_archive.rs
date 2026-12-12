//! A container snapshot retains pin evidence, but cannot carry a live Lean verdict.
use super::*;

pub(super) const SCHEMA: &str = "signal-y-saved-layers-v1";
pub(super) const FORMATION_SCHEMA: &str = "signal-y-formation-receipt-v1";
pub(super) const LIMIT: u64 = 65_536;
const DIR: &str = ".lake/build/proof-view/containers";

pub(super) fn saved_path(name: &str) -> Option<std::path::PathBuf> {
    let path = Path::new(name);
    (path.components().count()==1 && matches!(path.components().next(),Some(std::path::Component::Normal(_)))
        && name.starts_with("layers-") && name.ends_with(".tsv"))
        .then(||repo_root().join(DIR).join(path))
}

fn plain(text: &str, limit: usize) -> bool {
    !text.trim().is_empty() && text.len()<=limit && !text.chars().any(char::is_control)
}

fn local_absolute(path: &str) -> bool {
    if !plain(path,2048) || !Path::new(path).is_absolute() || path.starts_with("//") { return false; }
    #[cfg(windows)]
    {
        use std::path::{Component,Prefix};
        matches!(Path::new(path).components().next(),
            Some(Component::Prefix(prefix)) if matches!(prefix.kind(), Prefix::Disk(_) | Prefix::VerbatimDisk(_)))
    }
    #[cfg(not(windows))]
    { !path.starts_with(r"\\") }
}

fn relative(path: &str) -> bool {
    plain(path,240) && !path.contains([':', '\\'])
        && !path.split('/').any(|part|matches!(part,""|"."|".."))
}

fn encode(value: &str) -> String {
    use std::fmt::Write as _;
    let mut text = String::with_capacity(value.len()*2);
    for b in value.bytes() { let _ = write!(&mut text,"{b:02x}"); }
    text
}

fn decode(value: &str) -> Option<String> {
    if value.len()%2!=0 || value.len()>8192 || !value.bytes().all(|b|b.is_ascii_hexdigit()) { return None; }
    let bytes = (0..value.len()).step_by(2).map(|i|u8::from_str_radix(&value[i..i+2],16).ok()).collect::<Option<Vec<_>>>()?;
    String::from_utf8(bytes).ok().filter(|row|!row.chars().any(|c|c.is_control() && c!='\t'))
}

pub(super) fn save(repo: &RepoLayers) -> Result<std::path::PathBuf,String> {
    let linked=repo.registered_verdict.as_ref().filter(|v|v.handoff.archives_linked_evidence());
    if repo.registered.is_some_and(|h|h.backward_additive) && linked.is_none() {
        return Err("Recheck the backward recovery proof before saving another bundle.".into());
    }
    if let Some(verdict)=linked {
        if let Some(reason)=repo.gate() {return Err(reason);}
        verdict.check_archive_inputs(&repo.root)?;
    }
    if (!repo.generated && repo.formation.is_none() && linked.is_none()) || !plain(&repo.result,120) || repo.sources.len()>6 || repo.cursor>repo.sources.len() {
        return Err("Only a valid generated container can be saved here.".into());
    }
    let root = repo.root.to_str().filter(|p|local_absolute(p)).ok_or("Checkout path cannot be saved.")?;
    let math = repo.registered.map(|h|h.theorem).unwrap_or("gated");
    let historical = if repo.has_prior_check {math} else {"none"};
    let current = repo.formation.as_ref();
    let schema = if current.is_some() {FORMATION_SCHEMA} else {SCHEMA};
    let mut text = format!("{schema}\nroot={root}\nresult={}\nmath={math}\ncursor={}\nprior_check={historical}\n",repo.result,repo.cursor);
    if let Some(receipt) = current {
        if repo.cursor!=repo.sources.len() || receipt.theorem!=math || receipt.source_hashes.len()!=repo.sources.len() {
            return Err("Formation no longer belongs to this exact source snapshot.".into());
        }
        if let Some(reason) = repo.gate() { return Err(reason); }
        let v = &receipt.result;
        let lock = if receipt.reverse {"reverse"} else {"original"};
        text.push_str(&format!("formation={}\t{lock}\t{}\t{}\t{}\t{}\t{}\n",
            receipt.distinctness,v.source_width,v.parent_width,v.parent,v.retained,v.substitute));
        text.push_str(&format!("compiled={}\n",receipt.compiled.join("\t")));
        text.push_str(&format!("source_sha256={}\n",receipt.source_hashes.join("\t")));
    }
    for ((label,path,anchor),witness) in repo.sources.iter().zip(&repo.witness) {
        let (n,row) = witness.as_ref().map_err(|_|"A missing source observation cannot be saved as a pin.")?;
        if !plain(label,240) || !relative(path) || !plain(anchor,240) || row.len()>4096 {
            return Err("A source witness exceeds the saved container format.".into());
        }
        text.push_str(&format!("{label}\t{path}\t{anchor}\t{n}\t{}\n",encode(row)));
    }
    if text.len() as u64>LIMIT { return Err("Container exceeds 64 KiB.".into()); }
    let dir = repo_root().join(DIR);
    std::fs::create_dir_all(&dir).map_err(|e|e.to_string())?;
    let trusted = repo_root().canonicalize().map_err(|e|e.to_string())?;
    if !dir.canonicalize().is_ok_and(|d|d.starts_with(&trusted)) {
        return Err("Save folder leaves the viewer checkout.".into());
    }
    let stamp = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).map_err(|e|e.to_string())?.as_nanos();
    let kind = if current.is_some() {"formation-"} else {""};
    let file = dir.join(format!("layers-{kind}{}-{stamp}.tsv",std::process::id()));
    let mut handle = OpenOptions::new().create_new(true).write(true).open(&file).map_err(|e|e.to_string())?;
    let write = handle.write_all(text.as_bytes()).and_then(|_|handle.sync_all());
    drop(handle);
    if let Err(e) = write {
        let _ = std::fs::remove_file(&file);
        return Err(e.to_string());
    }
    Ok(file)
}

pub(super) fn open(text: &str) -> Result<RepoLayers,String> {
    let invalid = || "Invalid saved repository container.".to_owned();
    let mut lines = text.lines();
    if text.len() as u64>LIMIT { return Err(invalid()); }
    let formation_format = match lines.next() {
        Some(FORMATION_SCHEMA) => true,
        Some(SCHEMA) => false,
        _ => return Err(invalid()),
    };
    let root = lines.next().and_then(|l|l.strip_prefix("root=")).filter(|p|local_absolute(p)).ok_or_else(invalid)?;
    let result = lines.next().and_then(|l|l.strip_prefix("result=")).filter(|s|plain(s,120)).ok_or_else(invalid)?;
    let math = lines.next().and_then(|l|l.strip_prefix("math=")).ok_or_else(invalid)?;
    let cursor = lines.next().and_then(|l|l.strip_prefix("cursor=")).and_then(|s|s.parse::<usize>().ok()).ok_or_else(invalid)?;
    let prior = lines.next().and_then(|l|l.strip_prefix("prior_check=")).ok_or_else(invalid)?;
    let formation_history = if formation_format {
        let record = lines.next().and_then(|l|l.strip_prefix("formation=")).ok_or_else(invalid)?;
        let compiled = lines.next().and_then(|l|l.strip_prefix("compiled=")).and_then(digests).ok_or_else(invalid)?;
        let source_hashes = lines.next().and_then(|l|l.strip_prefix("source_sha256=")).and_then(digests).ok_or_else(invalid)?;
        if compiled.len()!=registered_handoff::FORMATION_INPUTS.len() { return Err(invalid()); }
        let mut fields = record.split('\t');
        let distinctness = fields.next().ok_or_else(invalid)?.to_owned();
        let reverse = match fields.next() { Some("original")=>false, Some("reverse")=>true, _=>return Err(invalid()) };
        let nums = fields.map(str::parse::<u32>).collect::<Result<Vec<_>,_>>().map_err(|_|invalid())?;
        let &[source_width,parent_width,parent,retained,substitute] = nums.as_slice() else {return Err(invalid());};
        let parent_bound = 3u32.checked_pow(parent_width).ok_or_else(invalid)?;
        let source_bound = 3u32.checked_pow(source_width).ok_or_else(invalid)?;
        if parent_width>=source_width || retained>=source_bound || substitute>=source_bound || retained==substitute ||
            retained%parent_bound!=parent || substitute%parent_bound!=parent {
            return Err(invalid());
        }
        Some(registered_handoff::FormationReceipt {
            theorem:math.to_owned(), distinctness, reverse, source_hashes, compiled,
            result:registered_handoff::Formation {source_width,parent_width,parent,retained,substitute}
        })
    } else {None};
    let mut sources = Vec::new();
    let mut witness = Vec::new();
    for row in lines {
        let columns: Vec<_> = row.split('\t').collect();
        let [label,path,anchor,n,encoded] = columns.as_slice() else { return Err(invalid()); };
        if sources.len()>=6 || !plain(label,240) || !relative(path) || !plain(anchor,240) { return Err(invalid()); }
        let n = n.parse::<usize>().ok().filter(|n|*n>0).ok_or_else(invalid)?;
        let line = decode(encoded).filter(|line|line.contains(anchor)).ok_or_else(invalid)?;
        sources.push((label.to_string(),path.to_string(),anchor.to_string()));
        witness.push(Ok((n,line)));
    }
    if cursor>sources.len() { return Err(invalid()); }
    let registered = if math=="gated" { None } else {
        let h = registered_handoff::find(math).filter(|h|h.result==result).ok_or_else(invalid)?;
        if sources.last().is_none_or(|(_,path,anchor)|*path!=h.source() || *anchor!=h.anchor()) {
            return Err(invalid());
        }
        if h.linked_evidence_paths().any(|required|!sources.iter().any(|(_,file,_)|file==required)) {
            return Err(invalid());
        }
        Some(h)
    };
    if prior!="none" && (registered.is_none() || prior!=math) { return Err(invalid()); }
    if let Some(history) = &formation_history {
        if prior!=math || cursor!=sources.len() || history.source_hashes.len()!=sources.len() ||
            registered.and_then(|h|h.formation_companion())!=Some(history.distinctness.as_str()) {
            return Err(invalid());
        }
    }
    let discovery_gate = registered.is_none().then_some(
        if registered_handoff::for_result(result).is_some() {"Registered declaration was not pinned in this saved container."}
        else {"No approved Lean handoff for the exact held wording."});
    // No source recapture, execution or verdict hydration on open.
    Ok(RepoLayers {
        root:Path::new(root).to_owned(), result:result.into(), sources,witness,cursor,
        generated:true, reopened:true, has_prior_check:prior!="none", discovery_gate,registered,
        pin:None,tracework_certificate:false,registered_verdict:None,formation:None,formation_history,formation_history_check:None,certificate_verdict:None,
        certificate_receipt_path:None,certificate_history:None,
    })
}


fn digests(line: &str) -> Option<Vec<String>> {
    line.split('\t').map(|value| {
        (value.len()==64 && value.bytes().all(|b|b.is_ascii_digit() || (b'a'..=b'f').contains(&b)))
            .then(||value.to_owned())
    }).collect()
}

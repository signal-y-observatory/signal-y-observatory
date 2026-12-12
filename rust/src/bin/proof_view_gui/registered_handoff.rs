//! Repository handoffs are selected from reviewed data compiled into the viewer.
use super::*;

const POSITIONAL_RUST_PATH: &str = "rust/src/positional_word.rs";
const POSITIONAL_PDF_PIN: &str = "tools/proof-view/r130-signed-pdf-pin.txt";
const POSITIONAL_PDF_RECORD: &str = r#"R130 proof-link edition: physical PDF page 511.
The new bridge checks that common integer translation commutes with positional movement at every retained width; it does not recover unrestricted integers from residues.
PDF object: 6e8a97c493778cee6757c35e710ab6726f62f858:publications/SignalY.pdf
PDF SHA-256: a7424b1875c9a87aa724efe4d491e8dd1a4f46712d6cc7a1a49326eab6140b6b
Embedded integer_translation_commutes:53; locked_common_translation:62.
This is a published claim pin, not a certificate for the local Rust source.
"#;
const POSITIONAL_RUST_OBJECT: &str = "dcaa706c627def78f12f9024104bbe3b641c6434:rust/src/positional_word.rs";
const BACKWARD_PDF_PIN: &str = "tools/proof-view/r130-backward-pdf-pin.txt";
const BACKWARD_RUST_RECEIPT: &str = "tools/proof-view/r130-backward-rust-replay.txt";
const BACKWARD_EMBED: &str = "publications/embedded/SignalYBackwardAdditiveRecovery.lean";
const BACKWARD_EMBED_OBJECT: &str =
    "ee59a1bb8a52c659d41618ee0a88eeaf88eaa5b9:publications/embedded/SignalYBackwardAdditiveRecovery.lean";
const BACKWARD_PDF_RECORD: &str = include_str!("../../../../tools/proof-view/r130-backward-pdf-pin.txt");
const BACKWARD_RUST_RECORD: &str = include_str!("../../../../tools/proof-view/r130-backward-rust-replay.txt");
const REGISTRY: &str = include_str!("../../../../tools/proof-view/approved-lean-handoffs.tsv");

#[derive(Clone,Copy)]
pub(super) struct Handoff {
    pub theorem: &'static str,
    pub module: &'static str,
    pub result: &'static str,
    pub axioms: &'static str,
    source_sha256: &'static str,
    source_anchor: &'static str,
    source_path: Option<&'static str>,
    positional_rust: bool,
    pub backward_additive: bool,
}
pub(super) struct Verdict {
    pub handoff: Handoff,
    pub elapsed: Duration,
    pub external_evidence: bool,
    reviewed_source: String,
}

impl Verdict {
    pub(super) fn check_archive_inputs(&self,root:&Path) -> Result<(),String> {
        let h=self.handoff;
        let rust=h.reviewed_rust()?;
        h.require_rust_witness(root,&rust)?;
        h.require_pdf_pin(root)?;
        let embed = h.backward_embed()?;
        h.require_backward_pins(root,&embed)?;
        if h.backward_additive {
            let trusted = repo_root().canonicalize().map_err(|err|err.to_string())?;
            if trusted!=root {
                h.require_backward_pins(&trusted,&embed)?;
                if repo_layer_text(&trusted,&h.source())?.replace("\r\n","\n")!=self.reviewed_source {
                    return Err("Local Lean bridge changed since the check; no record saved.".into());
                }
            }
        }
        if repo_layer_text(root,&h.source())?.replace("\r\n","\n")!=self.reviewed_source {
            return Err("Lean source changed since the check; no record saved.".into());
        }
        Ok(())
    }
}

fn entries() -> impl Iterator<Item=Handoff> {
    REGISTRY.lines().skip(1).filter_map(|row| {
        let mut parts = row.split('\t');
        let (name,module,result,axioms,source_sha256,source_anchor) = (parts.next()?,parts.next()?,parts.next()?,parts.next()?,parts.next()?,parts.next()?);
        let source_path=parts.next().filter(|s|!s.is_empty());
        let (positional_rust,backward_additive)=match parts.next() {
            None|Some("")=>(false,false),
            Some("positional-rust-v1")=>(true,false),
            Some("backward-additive-v1")=>(false,true),
            _=>return None,
        };
        if !lean_name(name) || !lean_name(module) || source_anchor.is_empty() || parts.next().is_some()
            || source_path.is_some_and(|p|!(p.ends_with(".lean") || (backward_additive && p.ends_with(".lean.inc"))) || p.split('/').any(|c|
                c.is_empty() || c=="." || c==".." || !c.bytes().all(|b|b.is_ascii_alphanumeric() || b"._-".contains(&b)))) {
            return None;
        }
        Some(Handoff {theorem:name,module,result,axioms,source_sha256,source_anchor,source_path,positional_rust,backward_additive})
    })
}

pub(super) fn find(theorem: &str) -> Option<Handoff> {
    entries().find(|h|h.theorem==theorem)
}

pub(super) fn for_result(result: &str) -> Option<Handoff> {
    let mut exact = entries().filter(|h|h.result==result);
    let first = exact.next()?;
    if exact.next().is_some() { None } else { Some(first) }
}

impl Handoff {
    pub(super) fn source(self) -> String { self.source_path.map(str::to_owned).unwrap_or_else(||format!("{}.lean",self.module.replace('.', "/"))) }

    pub(super) fn archives_linked_evidence(self) -> bool {
        self.positional_rust || self.backward_additive
    }

    pub(super) fn rust_witness_path(self) -> Option<&'static str> {
        self.positional_rust.then_some(POSITIONAL_RUST_PATH)
    }

    pub(super) fn linked_evidence_paths(self) -> impl Iterator<Item=&'static str> {
        [
            self.positional_rust.then_some(POSITIONAL_PDF_PIN),self.rust_witness_path(),
            self.backward_additive.then_some(BACKWARD_PDF_PIN),
            self.backward_additive.then_some(BACKWARD_EMBED),
            self.backward_additive.then_some(BACKWARD_RUST_RECEIPT),
        ].into_iter().flatten()
    }

    fn backward_embed(self) -> Result<Option<String>,String> {
        if !self.backward_additive { return Ok(None); }
        let output = Command::new("git").args(["--no-replace-objects","show",BACKWARD_EMBED_OBJECT])
            .current_dir(repo_root()).output().map_err(|err|err.to_string())?;
        if !output.status.success() { return Err("Reviewed embedded Lean Git object unavailable.".into()); }
        String::from_utf8(output.stdout).map(Some).map_err(|err|err.to_string())
    }

    fn require_backward_pins(self,root:&Path,embed:&Option<String>) -> Result<(),String> {
        if let Some(embed)=embed {
            for (path,expected) in [
                (BACKWARD_PDF_PIN,BACKWARD_PDF_RECORD),
                (BACKWARD_EMBED,embed.as_str()),
                (BACKWARD_RUST_RECEIPT,BACKWARD_RUST_RECORD),
            ] {
                if repo_layer_text(root,path)?.replace("\r\n","\n")!=expected.replace("\r\n","\n") {
                    return Err(format!("Backward evidence differs from the reviewed pin: {path}."));
                }
            }
        }
        Ok(())
    }

    fn require_pdf_pin(self,root:&Path) -> Result<(),String> {
        if self.positional_rust && repo_layer_text(root,POSITIONAL_PDF_PIN)?.replace("\r\n","\n")!=POSITIONAL_PDF_RECORD {
            return Err("Published PDF claim pin differs from the audited excerpt; no Lean check was run.".into());
        }
        Ok(())
    }

    fn reviewed_rust(self) -> Result<Option<String>,String> {
        if !self.positional_rust {return Ok(None);}
        let output=Command::new("git").args(["--no-replace-objects","show",POSITIONAL_RUST_OBJECT])
            .current_dir(repo_root()).output().map_err(|e|e.to_string())?;
        if !output.status.success() {return Err("Reviewed Rust Git object unavailable; Lean was not run.".into());}
        String::from_utf8(output.stdout).map(Some).map_err(|e|e.to_string())
    }

    fn require_rust_witness(self,root:&Path,reviewed:&Option<String>) -> Result<(),String> {
        if let Some(expected)=reviewed {
            let candidate=repo_layer_text(root,POSITIONAL_RUST_PATH)?;
            if &candidate.replace("\r\n","\n")!=expected {
                return Err("Rust source differs from the reviewed loop; no Lean check was run.".into());
            }
        }
        Ok(())
    }

    pub(super) fn anchor(self) -> String {
        self.source_anchor.to_owned()
    }

    pub(super) fn check(self,evidence_root: &Path,cancel: &AtomicBool) -> Result<Verdict,String> {
        // A donor checkout supplies bytes only. The toolchain, imports, probe and
        // working directory always belong to the checkout that built this viewer.
        let trusted = repo_root().canonicalize().map_err(|err|err.to_string())?;
        let root = trusted.as_path();
        let source = self.source();
        let read = |base: &Path| -> Result<String,String> {
            let path = base.join(&source);
            if !std::fs::symlink_metadata(&path).is_ok_and(|m|m.is_file() && m.len()<=2_000_000) {
                return Err("Registered Lean source is not a bounded local file.".into());
            }
            let path = path.canonicalize().map_err(|err|err.to_string())?;
            if !path.starts_with(base) {
                return Err("Registered Lean source leaves its checkout.".into());
            }
            let mut value = String::new();
            std::fs::File::open(path).map_err(|err|err.to_string())?.take(2_000_001)
                .read_to_string(&mut value).map_err(|err|err.to_string())?;
            if value.len()>2_000_000 { return Err("Registered Lean source exceeds its read bound.".into()); }
            Ok(value)
        };
        let reviewed_rust=self.reviewed_rust()?;
        self.require_rust_witness(root,&reviewed_rust)?;
        self.require_pdf_pin(root)?;
        if evidence_root!=root {
            self.require_rust_witness(evidence_root,&reviewed_rust)?;
            self.require_pdf_pin(evidence_root)?;
        }
        let backward_embed = self.backward_embed()?;
        self.require_backward_pins(root,&backward_embed)?;
        if evidence_root!=root { self.require_backward_pins(evidence_root,&backward_embed)?; }
        let original = read(root)?;
        let input = original.replace("\r\n","\n");
        let external_evidence = evidence_root!=root;
        let donor = if external_evidence {
            let donor = read(evidence_root)?;
            if donor.replace("\r\n","\n")!=input {
                return Err("External Lean source does not match the registered source; no Lean check was run.".into());
            }
            Some(donor)
        } else { None };
        if input.lines().filter(|line|line.contains(&self.anchor())).count()!=1 {
            return Err("Registered declaration is missing or ambiguous in the source.".into());
        }
        let dir = root.join(".lake/build/proof-view");
        std::fs::create_dir_all(&dir).map_err(|err|err.to_string())?;
        if !dir.canonicalize().is_ok_and(|p|p.starts_with(root)) {
            return Err("Lean work directory leaves the viewer checkout.".into());
        }
        let stamp = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH)
            .map_err(|err|err.to_string())?.as_nanos();
        let probe = dir.join(format!("registered-check-{}-{stamp}.lean",std::process::id()));
        let mut file = OpenOptions::new().write(true).create_new(true).open(&probe).map_err(|err|err.to_string())?;
        let checked = (|| -> Result<_,String> {
            file.write_all(input.as_bytes()).and_then(|_|file.flush()).map_err(|err|err.to_string())?;
            drop(file);
            let actual = eventuality::sha256(&repo_root().join(probe.strip_prefix(root).map_err(|err|err.to_string())?)).map_err(|err|err.to_string())?;
            if actual!=self.source_sha256 {
                return Err("Registered Lean source does not match the approved digest.".into());
            }
            let mut file = if let Some(embed)=&backward_embed {
                let mut file = OpenOptions::new().write(true).truncate(true).open(&probe)
                    .map_err(|err|err.to_string())?;
                write!(file,"import SignalY.BackwardPositionalContract\n{embed}\n{input}")
                    .map_err(|err|err.to_string())?;
                file
            } else {
                OpenOptions::new().append(true).open(&probe).map_err(|err|err.to_string())?
            };
            write!(file,"\n#print axioms {}\n",self.theorem).and_then(|_|file.flush()).map_err(|err|err.to_string())?;
            drop(file);
            let relative = probe.strip_prefix(root).map_err(|err|err.to_string())?;
            run_checker(&["lean","--trust=0",&relative.to_string_lossy()],&[],cancel).map_err(|err|err.to_string())
        })();
        let _ = std::fs::remove_file(&probe);
        let (output,elapsed) = checked?;
        let expected = if self.axioms=="none" {
            format!("'{}' does not depend on any axioms",self.theorem)
        } else { format!("'{}' depends on axioms: [{}]",self.theorem,self.axioms) };
        if !output.status.success() ||
            !matches_axiom_audit(&String::from_utf8_lossy(&output.stdout),&expected) {
            return Err("Lean did not accept the registered declaration and its exact axiom audit.".into());
        }
        if read(root)? != original ||
            donor.is_some_and(|before|read(evidence_root).ok().as_ref()!=Some(&before)) {
            return Err("Lean source changed during the check; no verdict.".into());
        }
        if self.require_backward_pins(root,&backward_embed).is_err()
            || (evidence_root!=root && self.require_backward_pins(evidence_root,&backward_embed).is_err())
            || self.require_rust_witness(root,&reviewed_rust).is_err() || self.require_pdf_pin(root).is_err()
            || (evidence_root!=root && (self.require_rust_witness(evidence_root,&reviewed_rust).is_err()
                || self.require_pdf_pin(evidence_root).is_err())) {
            return Err("Linked evidence changed during the check; no verdict.".into());
        }
        Ok(Verdict {handoff:self,elapsed,external_evidence,reviewed_source:input})
    }
}

// Lean wraps long axiom reports; normalize only the report for the exact declaration.
fn matches_axiom_audit(log: &str,expected: &str) -> bool {
    let Some((declaration,_))=expected.split_once(' ') else {return false;};
    let mut lines=log.lines();
    while let Some(line)=lines.next() {
        let line=line.trim();
        if line.split_once(' ').map(|(name,_)|name)!=Some(declaration) {continue;}
        let mut report=line.to_owned();
        if report.contains(" depends on axioms: [") {
            for _ in 0..8 {
                if report.ends_with(']') {break;}
                let Some(next)=lines.next().filter(|l|l.starts_with(' ')) else {return false;};
                report.push(' ');
                report.push_str(next.trim());
            }
        }
        if report==expected {return true;}
    }
    false
}

#[cfg(test)]
#[test]
fn wrapped_axiom_audit_keeps_the_exact_declaration_and_axiom_list() {
    let exact="'S.a' depends on axioms: [propext, Classical.choice, Quot.sound]";
    assert!(matches_axiom_audit("'S.a' depends on axioms: [propext,\n Classical.choice,\n Quot.sound]",exact));
    assert!(!matches_axiom_audit("'S.b' depends on axioms: [propext,\n Classical.choice,\n Quot.sound]",exact));
    assert!(!matches_axiom_audit("'S.a' depends on axioms: [propext,\n sorryAx,\n Quot.sound]",exact));
}

const FORMATION_BRIDGES: &str = include_str!("../../../../tools/proof-view/approved-formation-bridges.tsv");
const PROBE: &str = include_str!("../../../../tools/proof-view/repository-projection-probe.lean.in");

#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) struct Formation {
    pub source_width: u32,
    pub parent_width: u32,
    pub parent: u32,
    pub retained: u32,
    pub substitute: u32,
}

pub(super) const FORMATION_INPUTS: [&str; 4] = ["ProofViewRepositoryProjection","ProofViewEventuality","MovementComposition","Recovery"];

#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) struct FormationReceipt {
    pub result: Formation,
    pub theorem: String,
    pub distinctness: String,
    pub reverse: bool,
    pub source_hashes: Vec<String>,
    pub compiled: Vec<String>,
}

fn parse_formation(log: &str) -> Result<Formation,String> {
    let invalid = || "Lean did not return one consistent, scoped formation verdict.".to_owned();
    let mut lines = log.lines().filter(|line|line.starts_with("SYREPO|"));
    let nums = lines.next().and_then(|s|s.strip_prefix("SYREPO|CASE|")).ok_or_else(invalid)?
        .split('|').map(str::parse::<u32>).collect::<Result<Vec<_>,_>>().map_err(|_|invalid())?;
    let &[source_width,parent_width,retained,substitute,parent] = nums.as_slice() else {
        return Err(invalid());
    };
    if retained == substitute || lines.next() != Some(format!("SYREPO|VERDICT|{retained}|false").as_str())
        || lines.next().is_some() {
        return Err(invalid());
    }
    let audits: Vec<_> = log.lines().filter(|line|line.starts_with("'source_pinned_projection_gate' ")).collect();
    if audits != ["'source_pinned_projection_gate' depends on axioms: [propext, Classical.choice, Quot.sound]"] {
        return Err("Lean did not return the approved formation axiom audit.".into());
    }
    Ok(Formation {source_width,parent_width,parent,retained,substitute})
}

impl Handoff {
    pub(super) fn formation_companion(self) -> Option<&'static str> {
        let mut matching = FORMATION_BRIDGES.lines().skip(1).filter_map(|line| {
            let (projection, distinctness) = line.split_once('\t')?;
            let (namespace, _) = distinctness.rsplit_once('.')?;
            (projection == self.theorem && namespace == self.module && lean_name(distinctness))
                .then_some(distinctness)
        });
        let distinctness = matching.next()?;
        matching.next().is_none().then_some(distinctness)
    }

    pub(super) fn has_formation(self) -> bool { self.formation_companion().is_some() }

    pub(super) fn formation(self, evidence_root: &Path, pins: &[String], reverse: bool, archived: Option<&FormationReceipt>, cancel: &AtomicBool) -> Result<FormationReceipt,String> {
        let distinctness = self.formation_companion().ok_or("No unique reviewed formation bridge for this declaration.")?;
        let root = repo_root().canonicalize().map_err(|err|err.to_string())?;
        let bounded = |base: &Path, relative: &str| -> Result<std::path::PathBuf,String> {
            let path = base.join(relative);
            if !std::fs::symlink_metadata(&path).is_ok_and(|m|m.is_file() && m.len()<=4_000_000) {
                return Err("Formation source must be a bounded local file.".into());
            }
            let canonical = path.canonicalize().map_err(|err|err.to_string())?;
            if !canonical.starts_with(base) { return Err("Formation source leaves its checkout.".into()); }
            Ok(canonical)
        };
        let source = self.source();
        let sources = pins.iter().map(|path|bounded(evidence_root,path)).collect::<Result<Vec<_>,_>>()?;
        let mut paths = sources.clone();
        paths.push(bounded(&root,&source)?);
        if !pins.iter().any(|pin|pin==&source) {
            return Err("The approved source declaration must have a pin.".into());
        }
        let hashes = |paths: &[std::path::PathBuf]| paths.iter().map(eventuality_hash).collect::<Result<Vec<_>,_>>();
        let before = hashes(&paths)?;
        if let Some(saved) = archived {
            if saved.theorem!=self.theorem || saved.distinctness!=distinctness || saved.reverse!=reverse {
                return Err("Recorded declarations or lock do not match; Lean was not run.".into());
            }
            compare_recorded(&saved.source_hashes,&before[..pins.len()],pins)?;
        }
        let inputs = FORMATION_INPUTS
            .map(|name| root.join(format!(".lake/build/lib/lean/SignalY/{name}.olean")));
        let compiled = hashes(&inputs).map_err(|err|format!("Formation imports unavailable; Lean was not run. {err}"))?;
        if let Some(saved) = archived {
            let names = FORMATION_INPUTS.map(|name|format!("{name}.olean"));
            compare_recorded(&saved.compiled,&compiled,&names)?;
        }
        let checked_source = self.check(evidence_root,cancel)?.reviewed_source;
        let suffix = if reverse { ".symm" } else { "" };
        let namespace = "SignalY.RepositoryProjectionProbeSource";
        let mut lines: Vec<_> = checked_source.lines().map(str::to_owned).collect();
        // Change only the namespace delimiters: dependencies may already import
        // the original names. The bridge must use the replayed, not cached, terms.
        for keyword in ["namespace","end"] {
            let boundary = format!("{keyword} {}",self.module);
            let mut matches = lines.iter_mut().filter(|line| line.trim()==boundary);
            let line = matches.next().ok_or("Approved formation source lacks its namespace boundary.")?;
            if matches.next().is_some() { return Err("Ambiguous formation source namespace.".into()); }
            *line = format!("{keyword} {namespace}");
        }
        let source = lines.join("\n");
        let qualify = |name: &str| format!("{namespace}.{}{suffix}",name.rsplit('.').next().unwrap());
        let body = PROBE.replace("@REVIEWED_SOURCE@", &source)
            .replace("@CHECKED@", &qualify(self.theorem))
            .replace("@DISTINCT@", &qualify(distinctness));
        let dir = root.join(".lake/build/proof-view").canonicalize().map_err(|err|err.to_string())?;
        if !dir.starts_with(&root) { return Err("Lean work directory leaves the viewer checkout.".into()); }
        let stamp = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH)
            .map_err(|err|err.to_string())?.as_nanos();
        let probe = dir.join(format!("formation-{}-{stamp}.lean",std::process::id()));
        let mut file = OpenOptions::new().write(true).create_new(true).open(&probe).map_err(|err|err.to_string())?;
        let checked = (|| {
            file.write_all(body.as_bytes()).and_then(|_|file.flush()).map_err(|err|err.to_string())?;
            drop(file);
            let relative = probe.strip_prefix(&root).map_err(|err|err.to_string())?;
            run_checker(&["lean","--trust=0",&relative.to_string_lossy()], &[],cancel).map_err(|err|err.to_string())
        })();
        let _ = std::fs::remove_file(probe);
        let (output,_) = checked?;
        if !output.status.success() { return Err("Lean did not accept the composed formation proof.".into()); }
        if hashes(&paths)? != before || hashes(&inputs)? != compiled {
            return Err("Source or compiled inputs changed during the formation check.".into());
        }
        let result = parse_formation(&String::from_utf8_lossy(&output.stdout))?;
        let fresh = FormationReceipt {
            result, theorem:self.theorem.into(), distinctness:distinctness.into(), reverse,
            source_hashes:before[..pins.len()].to_vec(), compiled,
        };
        if archived.is_some_and(|saved|saved!=&fresh) {
            return Err("Fresh Lean verdict differs from the saved verdict.".into());
        }
        Ok(fresh)
    }
}

fn compare_recorded(expected: &[String], actual: &[String], names: &[String]) -> Result<(),String> {
    if expected.len()!=actual.len() || actual.len()!=names.len() {
        return Err("Recorded input count changed; Lean was not run.".into());
    }
    if let Some((index,_)) = expected.iter().zip(actual).enumerate().find(|(_, (left,right))|left!=right) {
        return Err(format!("Changed input: {}; Lean was not run.",names[index]));
    }
    Ok(())
}

fn eventuality_hash(path: &std::path::PathBuf) -> Result<String,String> {
    eventuality::sha256(path).map_err(|err|err.to_string())
}

#[cfg(test)]
mod tests {
    use super::*;
    const GOOD: &str = "SYREPO|CASE|2|1|0|3|0\nSYREPO|VERDICT|0|false\n'source_pinned_projection_gate' depends on axioms: [propext, Classical.choice, Quot.sound]\n";
    #[test]
    fn formation_verdict_requires_exact_scope_and_axioms() {
        assert!(parse_formation(GOOD).is_ok());
        for bad in [GOOD.replace("0|false","0|true"), GOOD.replace("0|false","3|false"),
                    GOOD.replace("propext","sorryAx"), format!("{GOOD}SYREPO|VERDICT|0|false\n")] {
            assert!(parse_formation(&bad).is_err(), "{bad}");
        }
    }
}

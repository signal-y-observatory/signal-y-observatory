#[path = "proof_view_gui/screen.rs"]
mod gui;

use std::{
    collections::{BTreeMap, BTreeSet, VecDeque},
    fs::OpenOptions,
    env,
    io::{self, BufRead, IsTerminal, Read, Write},
    path::Path,
    process::{Command, ExitCode, Stdio},
};

const DEFAULT: &str = "SignalY.ThreeLatticeSequence.affine_locked_advance";
struct ProofChoice {
    group: &'static str,
    key: &'static str,
    label: &'static str,
    theorem: &'static str,
}

const CATALOG: &[ProofChoice] = &[
    ProofChoice { group: "Locked movement", key: "advance", label: "Advance and keep the original relation fixed",
        theorem: DEFAULT },
    ProofChoice { group: "Locked movement", key: "repeat", label: "Take two shorter-carrier steps under the same lock",
        theorem: "SignalY.ThreeLatticeSequence.affine_locked_repeat" },
    ProofChoice { group: "Three lattices", key: "cycle", label: "Connect exact membership, residue and affine hull",
        theorem: "SignalY.ThreeLatticeSequence.cycle" },
    ProofChoice { group: "Three lattices", key: "anchor", label: "Connect projected conditions back to the source words",
        theorem: "SignalY.ThreeLatticeSequence.anchored_projection" },
    ProofChoice { group: "Recovery limits", key: "collision", label: "See two different children share one projected parent",
        theorem: "SignalY.ProjectionBoundary.shared_parent" },
    ProofChoice { group: "Recovery limits", key: "meet", label: "See why a shared projection need not mean shared membership",
        theorem: "SignalY.ProjectionBoundary.projection_not_meet" },
    ProofChoice { group: "Recovering the source", key: "relation", label: "Recover a relation when both encodings distinguish their inputs",
        theorem: "SignalY.RelationRecovery.recover_relation" },
    ProofChoice { group: "Recovering the source", key: "tetracode", label: "Recover a tetracode input from any two distinct positions",
        theorem: "SignalY.Recovery.tetra_two_positions" },
];

fn catalog(w: &mut impl Write) -> io::Result<()> {
    writeln!(w, "SIGNAL Y / PROOF CATALOG")?;
    let mut group = "";
    for (i, entry) in CATALOG.iter().enumerate() {
        if group != entry.group {
            group = entry.group;
            writeln!(w, "\n{group}")?;
        }
        writeln!(w, "  {:>2}  {:<10} {}", i+1, entry.key, entry.label)?;
    }
    Ok(())
}

fn pick(s: &str) -> Option<&'static str> {
    s.parse::<usize>().ok().and_then(|n| n.checked_sub(1))
        .and_then(|n| CATALOG.get(n)).or_else(|| CATALOG.iter().find(|p| p.key == s))
        .map(|p| p.theorem)
}

fn repo_root() -> &'static Path {
    Path::new(env!("CARGO_MANIFEST_DIR")).parent().expect("repo root")
}

fn lean_name(s: &str) -> bool {
    s.len() <= 300 && s.split('.').all(|p| !p.is_empty()
        && p.chars().all(|c| c.is_alphanumeric() || c == '_' || c == '\''))
}

fn module_matches(needle: &str) -> io::Result<Vec<String>> {
    let listed = Command::new("git").args(["ls-files", "--", "*.lean"])
        .current_dir(repo_root()).output()?;
    if !listed.status.success() { return Err(io::Error::other("could not read the tracked Lean files")); }
    let needle = needle.to_lowercase();
    Ok(String::from_utf8_lossy(&listed.stdout).lines()
        .filter_map(|p| p.strip_suffix(".lean"))
        .map(|p| p.replace('/', "."))
        .filter(|p| lean_name(p) && p.to_lowercase().contains(&needle))
        .collect::<BTreeSet<_>>().into_iter().collect())
}

fn lean_query(target: Option<&str>, module: &str) -> io::Result<std::process::Output> {
    let script = include_str!("../../../tools/proof-view/query.lean");
    let script = script.replacen("import Lean", &format!("import Lean\nimport {module}"), 1);
    let mut cmd = Command::new("lake");
    cmd.args(["env", "lean", "--trust=0", "--stdin"]).current_dir(repo_root())
        .stdin(Stdio::piped()).stdout(Stdio::piped()).stderr(Stdio::piped())
        .env_remove("SIGNAL_Y_PROOF_INDEX");
    if let Some(t) = target { cmd.env("SIGNAL_Y_PROOF_TARGET", t); }
    else { cmd.env("SIGNAL_Y_PROOF_INDEX", module); }
    let mut proc = cmd.spawn()?;
    let written = proc.stdin.take().unwrap().write_all(script.as_bytes());
    let output = proc.wait_with_output()?;
    if output.status.success() { written?; }
    Ok(output)
}

fn module_theorems(module: &str) -> io::Result<Vec<String>> {
    let output = lean_query(None, module)?;
    let text = String::from_utf8_lossy(&output.stdout);
    let done = format!("SYV|INDEXDONE|{module}");
    if !output.status.success() || !text.lines().any(|line| line.ends_with(&done)) {
        return Err(io::Error::other(format!("Cannot import {module}. Build its target with lake build +{module} if available.\n{}{}", text.trim(), String::from_utf8_lossy(&output.stderr).trim())));
    }
    let names: BTreeSet<_> = text.lines().filter_map(|l| l.split_once("SYV|THEOREM|").map(|(_, n)| n))
        .filter(|n| lean_name(n)).collect();
    Ok(names.into_iter().map(str::to_owned).collect())
}

fn choose_module(module: &str, input: &mut impl BufRead, out: &mut impl Write) -> io::Result<Option<String>> {
    let names = match module_theorems(module) {
        Ok(names) => names,
        Err(e) => { writeln!(out, "GATED: {e}")?; return Ok(None); }
    };
    let mut filter = String::new();
    let mut page = 0;
    loop {
        let rows: Vec<_> = names.iter().filter(|n| n.to_lowercase().contains(&filter)).collect();
        writeln!(out, "\n{module} / {} theorem(s){}", rows.len(), if filter.is_empty() { "" } else { " match" })?;
        for (i, n) in rows.iter().enumerate().skip(page*PAGE).take(PAGE) {
            writeln!(out, "  {:>3}  {n}", i+1)?;
        }
        write!(out, "Choose # | find TEXT | n/p page | b catalog > ")?;
        out.flush()?;
        let mut line = String::new();
        if input.read_line(&mut line)? == 0 { return Ok(None); }
        match line.trim() {
            "b" => return Ok(None),
            "n" if (page+1)*PAGE < rows.len() => page += 1,
            "p" if page > 0 => page -= 1,
            "find" => { filter.clear(); page = 0; }
            s if s.starts_with("find ") => { filter = s[5..].trim().to_lowercase(); page = 0; }
            s => if let Some(n) = s.parse::<usize>().ok().and_then(|i| i.checked_sub(1)).and_then(|i| rows.get(i)) {
                return Ok(Some(format!("{module}:{n}")));
            }
        }
    }
}

fn choose(input: &mut impl BufRead, out: &mut impl Write, clear: bool) -> io::Result<Option<String>> {
    if clear { write!(out, "\x1b[2J\x1b[H")?; }
    catalog(out)?;
    let mut modules: Vec<String> = Vec::new();
    loop {
        write!(out, "\nChoose a proof | modules TEXT | module NAME or # | q > ")?;
        out.flush()?;
        let mut line = String::new();
        if input.read_line(&mut line)? == 0 || line.trim() == "q" { return Ok(None); }
        if line.trim().is_empty() { return Ok(Some(DEFAULT.into())); }
        if let Some(theorem) = pick(line.trim()) { return Ok(Some(theorem.into())); }
        let entered = line.trim();
        if entered == "modules" || entered.starts_with("modules ") {
            modules = module_matches(entered.strip_prefix("modules").unwrap().trim())?;
            writeln!(out, "{} tracked module name(s); showing up to {FIND_LIMIT}. A source file is not an admitted theorem.", modules.len())?;
            modules.truncate(FIND_LIMIT);
            for (i, m) in modules.iter().enumerate() { writeln!(out, "  {:>2}  {m}", i+1)?; }
        } else if let Some(arg) = entered.strip_prefix("module ") {
            let m = if let Ok(i) = arg.parse::<usize>() {
                i.checked_sub(1).and_then(|i| modules.get(i)).cloned()
            } else {
                module_matches(arg)?.into_iter().find(|m| m == arg)
            };
            if let Some(m) = m {
                if let Some(target) = choose_module(&m, input, out)? { return Ok(Some(target)); }
            } else { writeln!(out, "No tracked module matches. Try modules TEXT.")?; }
        } else { writeln!(out, "Choose a number or short name from the catalog.")?; }

    }
}

const PAGE: usize = 12;
const FIND_LIMIT: usize = 20;
const MAX_BUNDLE_BYTES: u64 = 2 * 1024 * 1024;

type Edge = (String, String); // kind of reference, destination
type Route = Vec<Edge>;
type Bundle = BTreeMap<String, BTreeSet<Route>>;

fn good_bundle_name(name: &str) -> bool {
    !name.is_empty() && name.len() <= 48
        && name.bytes().all(|c| c.is_ascii_alphanumeric() || matches!(c, b'-' | b'_'))
}

fn route_text(pin: &str, route: &Route) -> String {
    let mut text = pin.to_owned();
    for (kind, name) in route {
        text.push_str(&format!(" <-[{kind}]- {name}"));
    }
    text
}

fn bundle_tsv(name: &str, pin: &str, bundle: &Bundle) -> String {
    let mut out = String::from("bundle	pinned_result	referent	route
");
    for (referent, routes) in bundle {
        for route in routes {
            out.push_str(&format!("{name}	{pin}	{referent}	{}
", route_text(pin, route)));
        }
    }
    out
}


#[derive(Clone, Default)]
struct Node {
    kind: String,
    body: String,
    outside: usize,
    statement: String,
    refs: Vec<(String, String)>,
    module: String,
}

#[derive(Clone, Default)]
struct View {
    root: String,
    axioms: BTreeSet<String>,
    nodes: BTreeMap<String, Node>,
    done: bool,
}

impl View {
    fn parse(stdout: &str, requested: &str) -> Result<Self, String> {
        let mut v = Self::default();
        for line in stdout.lines() {
            let Some((_, row)) = line.split_once("SYV|") else {
                continue;
            };
            let parts: Vec<_> = row.split('|').collect();
            match parts.as_slice() {
                ["ROOT", root] if v.root.is_empty() => v.root = (*root).into(),
                ["AXIOM", axiom] => { v.axioms.insert((*axiom).into()); }
                ["NODE", name, kind, body, outside, statement] => {
                    let node = v.nodes.entry((*name).into()).or_default();
                    node.kind = (*kind).into();
                    node.body = (*body).into();
                    node.outside = outside.parse().map_err(|_| "invalid omitted-reference count")?;
                    node.statement = (*statement).into();
                }
                ["MODULE", name, module] => { v.nodes.entry((*name).into()).or_default().module = (*module).into(); }
                ["EDGE", from, via @ ("body" | "type only" | "body + type"), to] =>
                    v.nodes.entry((*from).into()).or_default().refs.push(((*via).into(), (*to).into())),
                ["DONE", n] if n.parse::<usize>() == Ok(v.nodes.len()) => v.done = true,
                _ => return Err("incomplete or malformed Lean query output".into()),
            }
        }
        if !v.done || v.root != requested || v.nodes.get(requested).is_none_or(|n| n.kind != "theorem") {
            return Err("Lean did not return the requested checked declaration".into());
        }
        let theorems: BTreeSet<_> = v.nodes.iter()
            .filter(|(_, node)| node.kind == "theorem")
            .map(|(name, _)| name.clone())
            .collect();
        for n in v.nodes.values_mut() {
            n.refs.sort_by(|a, b| {
                let rank = |edge: &(String, String)| {
                    (edge.0 == "type only", !theorems.contains(&edge.1), edge.0 != "body")
                };
                rank(a).cmp(&rank(b)).then_with(|| a.1.cmp(&b.1))
            });
            n.refs.dedup();
        }
        Ok(v)
    }

    fn index(&self) -> BTreeMap<String, Vec<String>> {
        let mut paths = BTreeMap::from([(self.root.clone(), vec![self.root.clone()])]);
        let mut queue = VecDeque::from([self.root.clone()]);
        while let Some(name) = queue.pop_front() {
            let path = paths[&name].clone();
            for (_, next) in &self.nodes[&name].refs {
                if self.nodes.contains_key(next) && !paths.contains_key(next) {
                    let mut next_path = path.clone();
                    next_path.push(next.clone());
                    paths.insert(next.clone(), next_path);
                    queue.push_back(next.clone());
                }
            }
        }
        paths
    }

    fn route(&self, path: &[String]) -> Route {
        path.windows(2).map(|ends| {
            self.nodes[&ends[0]].refs.iter().find(|(_, n)| n == &ends[1])
                .expect("only recorded routes may be bundled").clone()
        }).collect()
    }

    fn check_saved_route(&self, referent: &str, saved: &str) -> Result<Route, String> {
        let mut parts = saved.split(" <-[");
        if parts.next() != Some(&self.root) {
            return Err("route does not start at the pinned result".into());
        }
        let mut here = self.root.as_str();
        let mut seen = BTreeSet::from([here]);
        let mut route = Vec::new();
        for step in parts {
            let (kind, next) = step.split_once("]- ").ok_or("malformed route step")?;
            let current = self.nodes.get(here).ok_or("predecessor not expanded in current trace")?;
            let edge = current.refs.iter().find(|(k, n)| k == kind && n == next)
                .ok_or_else(|| {
                    if current.refs.iter().any(|(_, n)| n == next) {
                        format!("reference kind changed after {here}")
                    } else { format!("saved next reference is absent after {here}") }
                })?;
            if !self.nodes.contains_key(next) { return Err(format!("next reference after {here} is outside the expanded trace")); }
            if !seen.insert(next) { return Err("saved route repeats a declaration".into()); }
            route.push(edge.clone());
            here = next;
        }
        if here != referent { return Err("route does not end at the named referent".into()); }
        Ok(route)
    }

    fn reopen(&self, name: &str, data: &str) -> Result<Bundle, Vec<String>> {
        let bad_file = |msg: &str| vec![msg.to_owned()];
        let mut lines = data.lines();
        if lines.next() != Some("bundle\tpinned_result\treferent\troute") {
            return Err(bad_file("unrecognized export header"));
        }
        let mut bundle = Bundle::new();
        let mut gated = Vec::new();
        let mut count = 0;
        for (i, line) in lines.enumerate() {
            count += 1;
            if count > 4096 { return Err(bad_file("too many saved routes to inspect")); }
            let cols: Vec<_> = line.split('\t').collect();
            let result = match cols.as_slice() {
                [stored, pin, referent, route] if *stored == name && *pin == self.root.as_str() =>
                    self.check_saved_route(referent, route).and_then(|parsed| {
                        if bundle.entry((*referent).into()).or_default().insert(parsed) {
                            Ok(())
                        } else { Err("duplicate referent and route".into()) }
                    }),
                [_, pin, _, _] if *pin != self.root.as_str() =>
                    Err("pinned result differs from this session".into()),
                [_, _, _, _] => Err("bundle name differs from the requested file".into()),
                _ => Err("expected four TSV columns".into()),
            };
            if let Err(reason) = result {
                if gated.len() < 8 { gated.push(format!("row {}: {reason}", i + 2)); }
            }
        }
        if count == 0 { gated.push("no saved routes".into()); }
        if gated.is_empty() { Ok(bundle) } else { Err(gated) }
    }

    fn draw(&self, path: &[String], page: usize, w: &mut impl Write, clear: bool) -> io::Result<()> {
        if clear { write!(w, "\x1b[2J\x1b[H")?; }
        let at = path.last().expect("one pinned node");
        let n = &self.nodes[at];
        writeln!(w, "SIGNAL Y / LEAN PROOF TRACE\n")?;
        writeln!(w, "PINNED  {}", self.root)?;
        writeln!(w, "AT      {at}  [{}; {}]", n.kind, n.body)?;
        if path.len() > 1 {
            writeln!(w, "ROUTE   {}", path.iter().map(|s| s.rsplit('.').next().unwrap_or(s)).collect::<Vec<_>>().join(" <- "))?;
        }
        writeln!(w, "\n{}\n", n.statement)?;
        if let Some(note) = plain_note(at) { writeln!(w, "{note}\n")?; }
        let axioms = self.axioms.iter().cloned().collect::<Vec<_>>().join(", ");
        writeln!(w, "Pinned declaration's transitive axioms: {}", if axioms.is_empty() { "none" } else { &axioms })?;
        writeln!(w, "\nBACKWARD REFERENCES (Lean expressions, not a tactic log)")?;
        if n.refs.is_empty() { writeln!(w, "  No references in the displayed namespaces.")?; }
        for (i, (via, to)) in n.refs.iter().enumerate().skip(page * PAGE).take(PAGE) {
            let suffix = if self.nodes.contains_key(to) { "" } else { "  [not expanded in this query]" };
            writeln!(w, "  {:>3}  < [{}] {}{}", i+1, via, to, suffix)?;
        }
        writeln!(w, "\n{} direct reference(s) outside this view. Window: {}/{}.", n.outside, page+1, n.refs.len().div_ceil(PAGE).max(1))?;
        writeln!(w, "GATED: this trace does not identify which source was actually observed.")?;
        Ok(())
    }
}

fn plain_note(name: &str) -> Option<&'static str> {
    match name {
        DEFAULT => Some("Keep the original relation fixed while advancing to a shorter carrier. The claim about the new carrier requires the stated witness condition."),
        "SignalY.ThreeLatticeSequence.advance_locked" => Some("This branch establishes that the advance retains the original relation."),
        "SignalY.ThreeLatticeSequence.anchored_projection" => Some("This branch connects the shorter-carrier condition to a condition checked against the source words."),
        "SignalY.ThreeLatticeSequence.cycle" => Some("For this model, exact-stage membership, encoded residue, and affine-hull membership agree."),
        _ => None,
    }
}

fn run() -> Result<(), Box<dyn std::error::Error>> {
    let mut target = None;
    let mut once = false;
    let mut list_only = false;
    let mut forced_menu = false;
    let mut gui_mode = false;
    let mut preview = false;
    let mut smoke = false;
    let mut args = env::args().skip(1).peekable();
    if args.peek().is_some_and(|arg|arg=="--referent-balls") {
        args.next();
        if args.next().is_some() { return Err("Usage: proof_view --referent-balls".into()); }
        return gui::run_referent_balls();
    }
    if args.peek().is_some_and(|arg|arg=="--chapter8") {
        return gui::run_chapter8();
    }
    if args.peek().is_some_and(|arg|arg=="--chapter8-catalog-smoke") {
        return gui::catalog_smoke();
    }
    if args.peek().is_some_and(|arg|arg=="--chapter8-main-runs-smoke") {
        return gui::main_runs_smoke();
    }
    if args.peek().is_some_and(|arg|arg=="--walkthrough") {
        return Err("GATED: The full walkthrough is outside this finite replay release.".into());
    }
    if args.peek().is_some_and(|arg|arg=="--repo-container") {
        args.next();
        let manifest = args.next().filter(|p|!p.is_empty()).ok_or("Usage: proof_view --repo-container <absolute-manifest.tsv>")?;
        if args.next().is_some() { return Err("Expected one repository manifest".into()); }
        return gui::run_repo_container(&manifest);
    }
    if args.peek().is_some_and(|arg|arg=="--recheck-reverse-path") {
        args.next();
        let path = args.next().filter(|p|!p.is_empty()).ok_or("Usage: proof_view --recheck-reverse-path <receipt.txt|->")?;
        if args.next().is_some() {return Err("Expected one reverse path receipt".into());}
        println!("{}",gui::recheck_copied_path(&path).map_err(|err|format!("GATED: {err}"))?);
        return Ok(());
    }
    for arg in args {
        match arg.as_str() {
            "--once" => once = true,
            "--list" => list_only = true,
            "--gui" => gui_mode = true,
            "--gui-preview" => preview = true,
            "--gui-smoke" => smoke = true,
            "--catalog" => forced_menu = true,
            "--help" | "-h" => {
                println!("proof_view [--gui|--list|--catalog|--once] [short name or qualified Lean theorem]\nproof_view --referent-balls\nproof_view --repo-container <absolute-manifest.tsv>\nproof_view --recheck-reverse-path <receipt.txt|->\nBuild the theorem module with Lake first.");
                return Ok(());
            }
            _ if !arg.starts_with('-') && target.is_none() => target = Some(arg),
            _ => return Err(format!("unexpected argument: {arg}").into()),
        }
    }
    let stdin = io::stdin();
    let stdout = io::stdout();
    let initial = target.map(|t| pick(&t).unwrap_or(&t).to_owned());
    if preview || smoke || gui_mode || (!once && !list_only && !forced_menu && stdin.is_terminal() && stdout.is_terminal()) {
        let target = initial.as_deref().unwrap_or(DEFAULT);
        if smoke { return gui::smoke(target); }
        if preview { return gui::preview(target); }
        return gui::run(target);
    }
    let clear = stdout.is_terminal() && !once && !forced_menu;
    let mut input = stdin.lock();
    let mut out = stdout.lock();
    if list_only { catalog(&mut out)?; return Ok(()); }
    let mut pinned = if let Some(t) = initial { t }
        else if !once && (forced_menu || stdin.is_terminal()) {
            let Some(t) = choose(&mut input, &mut out, clear)? else { return Ok(()); };
            t
        } else { DEFAULT.into() };
    let mut traces = BTreeMap::new();
    let mut all_bundles = BTreeMap::new();
    'session: loop {
        if !traces.contains_key(&pinned) {
            match load_view(&pinned) {
                Ok(view) => { traces.insert(pinned.clone(), view); }
                Err(err) if !once && (clear || forced_menu) => {
                    writeln!(out, "GATED: {err}")?;
                    let Some(next) = choose(&mut input, &mut out, false)? else { return Ok(()); };
                    pinned = next;
                    continue 'session;
                }
                Err(err) => return Err(err),
            }
        }
        let v = &traces[&pinned];
        let mut path = vec![v.root.clone()];
        let index = if once { BTreeMap::new() } else { v.index() };
        let mut matches = vec![];
        let mut pin_routes: Vec<Vec<String>> = Vec::new();
        let bundles: &mut BTreeMap<String, Bundle> = all_bundles.entry(v.root.clone()).or_default();
        let mut page = 0;
        v.draw(&path, page, &mut out, clear)?;
        if once { return Ok(()); }
        loop {
            writeln!(out, "\n[1..] follow  [b] back  [r] pinned  [n/p] page  [menu] catalog  [q] quit")?;
            write!(out, "find TEXT | open # | pins | pin NAME | bundle NAME | go # | save NAME | load NAME > ")?;
            out.flush()?;
            let mut line = String::new();
            if input.read_line(&mut line)? == 0 { return Ok(()); }
            let entered = line.trim();
            let at = path.last().unwrap();
            if let Some((verb, raw_arg)) = entered.split_once(' ') {
                let arg = raw_arg.trim();
                match verb {
                    "find" => {
                        let needle = arg.to_lowercase();
                        matches.clear();
                        for kind in ["theorem", "definition / other", "axiom"] {
                            for name in index.keys() {
                                if v.nodes[name].kind == kind && (name.to_lowercase().contains(&needle)
                                    || plain_note(name).is_some_and(|n| n.to_lowercase().contains(&needle))) {
                                    matches.push(name.clone());
                                }
                            }
                        }
                        writeln!(out, "REFERENT INDEX: {} match(es) in this trace; showing up to {FIND_LIMIT}.", matches.len())?;
                        matches.truncate(FIND_LIMIT);
                        for (i, name) in matches.iter().enumerate() {
                            writeln!(out, "  {:>2}  [{}] {name}", i + 1, v.nodes[name].kind)?;
                        }
                        continue;
                    }
                    "open" => {
                        let found = arg.parse::<usize>().ok().and_then(|i| i.checked_sub(1)).and_then(|i| matches.get(i));
                        if let Some(name) = found {
                            path = index[name].clone();
                            page = 0;
                            v.draw(&path, page, &mut out, clear)?;
                        } else { writeln!(out, "No matching index row. Run find TEXT first.")?; }
                        continue;
                    }
                    "pin" | "add" | "bundle" | "save" | "load" if !good_bundle_name(arg) => {
                        writeln!(out, "Bundle name: 1-48 letters, digits, dashes or underscores.")?;
                        continue;
                    }
                    "pin" | "add" => {
                        let routes = bundles.entry(arg.into()).or_default().entry(at.clone()).or_default();
                        if routes.insert(v.route(&path)) {
                            writeln!(out, "PINNED IN {arg}: {at} ({} distinct route(s))", routes.len())?;
                        } else {
                            writeln!(out, "ALREADY PINNED: this exact referent and route are in {arg}.")?;
                        }
                        continue;
                    }
                    "go" => {
                        if let Some(route) = arg.parse::<usize>().ok().and_then(|n| n.checked_sub(1)).and_then(|i| pin_routes.get(i)) {
                            path = route.clone();
                            page = 0;
                            v.draw(&path, page, &mut out, clear)?;
                        } else { writeln!(out, "Choose a route number after bundle NAME.")?; }
                        continue;
                    }
                    "bundle" => {
                        pin_routes.clear();
                        if let Some(bundle) = bundles.get(arg) {
                            writeln!(out, "BUNDLE {arg}: {} exact referent(s)\nPINNED {}", bundle.len(), v.root)?;
                            for (name, routes) in bundle {
                                writeln!(out, "  PIN [{}, {} route(s)] {name}", v.nodes[name].kind, routes.len())?;
                                for route in routes {
                                    let mut addressed = vec![v.root.clone()];
                                    addressed.extend(route.iter().map(|edge| edge.1.clone()));
                                    pin_routes.push(addressed);
                                    writeln!(out, "    {:>3}  {}", pin_routes.len(), route_text(&v.root, route))?;
                                }
                            }
                        } else { writeln!(out, "No bundle named {arg}. Use pin {arg} at a referent.")?; }
                        continue;
                    }
                    "load" => {
                        let filename = format!("signal-y-bundle-{arg}.tsv");
                        let mut data = String::new();
                        let read = std::fs::File::open(&filename).and_then(|f| {
                            f.take(MAX_BUNDLE_BYTES + 1).read_to_string(&mut data)
                        });
                        if let Err(err) = read {
                            writeln!(out, "GATED: could not read {filename}: {err}")?;
                            continue;
                        }
                        if data.len() as u64 > MAX_BUNDLE_BYTES {
                            writeln!(out, "GATED: {filename} exceeds the size limit.")?;
                            continue;
                        }
                        match v.reopen(arg, &data) {
                            Ok(saved) => {
                                let routes: usize = saved.values().map(BTreeSet::len).sum();
                                if bundles.get(arg).is_some_and(|existing| existing != &saved) {
                                    writeln!(out, "GATED: {arg} already has different unsaved contents in this session. Nothing replaced.")?;
                                    continue;
                                }
                                writeln!(out, "REOPENED {arg}: {} exact referent(s), {routes} route(s) match the current Lean trace.", saved.len())?;
                                bundles.insert(arg.into(), saved);
                            }
                            Err(gates) => {
                                for gate in gates { writeln!(out, "GATED: {gate}")?; }
                                writeln!(out, "Bundle not loaded. Existing session bundles and the saved file are unchanged.")?;
                            }
                        }
                        continue;
                    }
                    "save" => {
                        let Some(bundle) = bundles.get(arg) else {
                            writeln!(out, "No bundle named {arg}. Nothing saved.")?;
                            continue;
                        };
                        let filename = format!("signal-y-bundle-{arg}.tsv");
                        let result = OpenOptions::new().write(true).create_new(true).open(&filename)
                            .and_then(|mut file| file.write_all(bundle_tsv(arg, &v.root, bundle).as_bytes()));
                        match result {
                            Ok(()) => writeln!(out, "SAVED {filename}")?,
                            Err(err) => writeln!(out, "Could not save {filename}: {err}. Existing files are not overwritten.")?,
                        }
                        continue;
                    }
                    _ => {}
                }
            } else if entered == "pins" {
                pin_routes.clear();
                writeln!(out, "RESULT PIN: {}\nDIRECT REFERENT PINS", v.root)?;
                for (kind, name) in &v.nodes[&v.root].refs {
                    if v.nodes.contains_key(name) {
                        pin_routes.push(vec![v.root.clone(), name.clone()]);
                        writeln!(out, "  {:>3}  [{kind}] {name}", pin_routes.len())?;
                    } else {
                        writeln!(out, "    -  [{kind}; gated in this view] {name}")?;
                    }
                }
                writeln!(out, "Use go # to follow a pin, then pin NAME to keep that exact route in a bundle.")?;
                continue;
            } else if entered == "bundle" {
                writeln!(out, "BUNDLES: {}", if bundles.is_empty() { "(none)".into() }
                    else { bundles.keys().cloned().collect::<Vec<_>>().join(", ") })?;
                continue;
            }
            let refs = &v.nodes[at].refs;
            match line.trim() {
                "q" => return Ok(()),
                "menu" => {
                    let Some(next) = choose(&mut input, &mut out, clear)? else { return Ok(()); };
                    pinned = next;
                    continue 'session;
                }
                "b" if path.len() > 1 => { path.pop(); page = 0; }
                "r" => { path.truncate(1); page = 0; }
                "n" if (page+1)*PAGE < refs.len() => page += 1,
                "p" if page > 0 => page -= 1,
                s => {
                    let edge = s.parse::<usize>().ok().and_then(|i| i.checked_sub(1)).and_then(|i| refs.get(i));
                    let Some((_, to)) = edge else {
                        writeln!(out, "No move. Use the navigation or bundling commands in the prompt.")?;
                        continue;
                    };
                    if !v.nodes.contains_key(to) {
                        writeln!(out, "GATED IN VIEW: the reference was seen by Lean but not expanded in this bounded query.")?;
                        continue;
                    }
                    if path.contains(to) {
                        writeln!(out, "Already on this route; no move.")?;
                        continue;
                    }
                    path.push(to.clone());
                    page = 0;
                }
            }
            v.draw(&path, page, &mut out, clear)?;
        }
    }
}

fn load_view(target: &str) -> Result<View, Box<dyn std::error::Error>> {
    let (module, target) = target.split_once(':').map_or((None, target), |(m,t)| (Some(m), t));
    if !lean_name(target) || module.is_some_and(|m| !lean_name(m)) {
        return Err("expected a qualified Lean name".into());
    }
    let output = match module {
        Some(m) if module_matches(m)?.iter().any(|name| name == m) => lean_query(Some(target), m)?,
        Some(_) => return Err("expected a tracked Lean module".into()),
        None if target.starts_with("SignalY.ProofView.Eventuality.") => {
            lean_query(Some(target), "SignalY.ProofViewEventuality")?
        }
        None => Command::new("lake")
            .args(["env", "lean", "--trust=0", "tools/proof-view/query.lean"])
            .env_remove("SIGNAL_Y_PROOF_INDEX").env("SIGNAL_Y_PROOF_TARGET", target)
            .current_dir(repo_root()).output()?,
    };
    let stdout = String::from_utf8(output.stdout)?;
    if !output.status.success() {
        return Err(format!("Lean query failed for {target}:\n{stdout}\n{}", String::from_utf8_lossy(&output.stderr)).into());
    }
    Ok(View::parse(&stdout, target)?)
}

fn main() -> ExitCode {
    match run() {
        Ok(()) => ExitCode::SUCCESS,
        Err(error) => { eprintln!("{error}"); ExitCode::FAILURE }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn catalog_aliases_and_numbers_are_stable_and_unique() {
        let mut keys = BTreeSet::new();
        for (index, entry) in CATALOG.iter().enumerate() {
            assert!(keys.insert(entry.key));
            assert_eq!(pick(entry.key), Some(entry.theorem));
            assert_eq!(pick(&(index + 1).to_string()), Some(entry.theorem));
        }
        assert!(pick("0").is_none() && pick("no-proof").is_none());
    }

    #[test]
    fn receipt_keeps_body_and_type_separate() {
        let v = View::parse("SYV|ROOT|T\nSYV|AXIOM|propext\nSYV|NODE|T|theorem|body available|3|True\nSYV|EDGE|T|type only|A\nSYV|EDGE|T|body|B\nSYV|DONE|1", "T").unwrap();
        assert_eq!(v.nodes["T"].refs, [("body".into(), "B".into()), ("type only".into(), "A".into())]);
        let mut out = Vec::new();
        v.draw(&["T".into()], 0, &mut out, false).unwrap();
        let out = String::from_utf8(out).unwrap();
        assert!(out.contains("not expanded in this query") && out.contains("GATED") && out.contains("propext"));
    }

    #[test]
    fn exact_referent_can_hold_multiple_routes_without_duplicate_rows() {
        let mut bundle = Bundle::new();
        let routes = bundle.entry("M.proof".into()).or_default();
        let direct = vec![("body".into(), "M.proof".into())];
        assert!(routes.insert(direct.clone()));
        assert!(!routes.insert(direct));
        assert!(routes.insert(vec![("body".into(), "N.bridge".into()), ("type only".into(), "M.proof".into())]));
        assert_eq!(bundle.len(), 1);
        let tsv = bundle_tsv("locks", "M.root", &bundle);
        assert_eq!(tsv.lines().count(), 3);
        assert!(tsv.contains("M.root <-[body]- N.bridge <-[type only]- M.proof"));
        assert!(good_bundle_name("readme-01"));
        assert!(!good_bundle_name("../outside"));
    }

    #[test]
    fn reopen_checks_each_edge_kind_and_endpoint() {
        let v = View::parse(concat!(
            "SYV|ROOT|T\n",
            "SYV|NODE|T|theorem|body available|0|True\n",
            "SYV|NODE|A|theorem|body available|0|True\n",
            "SYV|EDGE|T|body|A\nSYV|DONE|2"
        ), "T").unwrap();
        let tsv = "bundle\tpinned_result\treferent\troute\nx\tT\tA\tT <-[body]- A\n";
        assert_eq!(v.reopen("x", tsv).unwrap().len(), 1);
        assert!(v.reopen("x", &tsv.replace("[body]", "[type only]")).unwrap_err()[0].contains("kind changed"));
        assert!(v.reopen("x", &tsv.replace("- A", "- B")).unwrap_err()[0].contains("absent"));
        assert!(v.reopen("x", &tsv.replace("\tA\t", "\tB\t")).unwrap_err()[0].contains("does not end"));
        assert!(v.reopen("x", &tsv.replace("\tT\t", "\tU\t")).unwrap_err()[0].contains("pinned result"));
    }

    #[test]
    fn incomplete_or_wrong_result_is_rejected() {
        let receipt = "SYV|ROOT|T\nSYV|NODE|T|theorem|body available|0|True";
        assert!(View::parse(receipt, "T").is_err());
        assert!(View::parse(&format!("{receipt}\nSYV|DONE|1"), "U").is_err());
    }
}

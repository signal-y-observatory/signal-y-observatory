
use super::*;

#[derive(Debug)]
pub(super) struct Pin {
    pub(super) name: String,
    pub(super) module: String,
    pub(super) routes: usize,
    pub(super) gate: Option<String>,
}
pub(super) enum ResultRow { Replayed(Receipt), Gated(String) }
pub(super) struct Batch {
    pub(super) root: String,
    pub(super) pins: Vec<Pin>,
    pub(super) modules: BTreeMap<String, ResultRow>,
    pub(super) cancelled: bool,
    pub(super) recorded: Bundle,
    pub(super) steps: BTreeSet<eventuality::StepAttachment>,
    pub(super) started: Option<u64>,
    pub(super) revision: Option<String>,
    pub(super) toolchain: Option<String>,
}
impl Batch {
    pub(super) fn plan(view: &View, bundle: &Bundle) -> Self {
        let pins = bundle.iter().map(|(name, routes)| {
            let module = view.nodes.get(name).map(|n| n.module.clone()).unwrap_or_default();
            let gate = if routes.is_empty() {
                Some("no exact route".into())
            } else {
                routes.iter().find_map(|r| view.check_saved_route(name, &route_text(&view.root, r)).err())
            }.or_else(|| module.is_empty().then(|| "Lean did not report this referent's module".into()));
            Pin { name: name.clone(), module, routes: routes.len(), gate }
        }).collect();
        Self { root: view.root.clone(), pins, modules: BTreeMap::new(), cancelled: false,
            recorded: bundle.clone(), steps: BTreeSet::new(), started: None, revision: None, toolchain: None }
    }
    pub(super) fn stamp(mut self) -> Self {
        use std::time::{SystemTime, UNIX_EPOCH};
        self.started = SystemTime::now().duration_since(UNIX_EPOCH).ok().map(|d| d.as_secs());
        self.revision = Command::new("git").args(["rev-parse", "HEAD"])
            .current_dir(repo_root()).output().ok().filter(|r| r.status.success())
            .and_then(|r| String::from_utf8(r.stdout).ok()).map(|s| s.trim().to_owned());
        self.toolchain = std::fs::read_to_string(repo_root().join("lean-toolchain")).ok().map(|s| s.trim().to_owned());
        self
    }
    pub(super) fn run(mut self, cancel: &AtomicBool,
                  mut progress: impl FnMut(String),
                  mut checker: impl FnMut(&str) -> io::Result<Receipt>) -> Self {
        let modules: BTreeSet<_> = self.pins.iter().filter(|p| p.gate.is_none()).map(|p| p.module.clone()).collect();
        let total = modules.len();
        for (i,module) in modules.into_iter().enumerate() {
            if cancel.load(Ordering::Relaxed) { self.cancelled = true; break; }
            progress(format!("Bundle check {}/{total}: {module} | Esc cancels", i+1));
            let result = match checker(&module) {
                Ok(receipt) => ResultRow::Replayed(receipt),
                Err(e) if e.kind() == io::ErrorKind::Interrupted => { self.cancelled = true; break; }
                Err(e) => ResultRow::Gated(e.to_string()),
            };
            self.modules.insert(module, result);
        }
        self
    }
    pub(super) fn label<'a>(&'a self, pin: &'a Pin) -> (&'static str, Color, Option<&'a str>) {
        if let Some(gate) = &pin.gate { return ("GATED", GOLD, Some(gate)); }
        match self.modules.get(&pin.module) {
            Some(ResultRow::Replayed(r)) if r.passed => ("MODULE PASS", GREEN, None),
            Some(ResultRow::Replayed(_)) => ("MODULE FAIL", RED, None),
            Some(ResultRow::Gated(why)) => ("GATED", GOLD, Some(why)),
            None => ("NOT RUN", GOLD, None),
        }
    }
    pub(super) fn passed(&self) -> usize {
        self.pins.iter().filter(|p| self.label(p).0 == "MODULE PASS").count()
    }
    pub(super) fn report(&self) -> Vec<(String, Color)> {
        let mut out = vec![
            ("BUNDLE CHECK".into(), CYAN),
            (self.root.clone(), DIM),
            (format!("{}/{} pins: module passed", self.passed(), self.pins.len()), INK),
            (format!("{} module result(s){}", self.modules.len(), if self.cancelled { " / cancelled" } else { "" }), if self.cancelled { GOLD } else { DIM }),
            (String::new(), DIM),
        ];
        for p in &self.pins {
            let (label,c,detail) = self.label(p);
            out.push((format!("{label}  {}", p.name), c));
            out.push((format!("{} | {} route(s)", if p.module.is_empty() { "(module unavailable)" } else { &p.module }, p.routes), DIM));
            if let Some(d) = detail {
                for l in d.lines().take(4) { out.push((l.into(), GOLD)); }
            }
        }
        out.push((String::new(), DIM));
        out.push(("MODULE RECEIPTS / COMPILED".into(), CYAN));
        for (name,row) in &self.modules {
            if let ResultRow::Replayed(r) = row {
                out.push((format!("{} {name} [{:.2}s; exit {}]", if r.passed { "PASS" } else { "FAIL" },
                    r.elapsed.as_secs_f32(), r.exit.map_or_else(|| "?".into(), |n| n.to_string())), if r.passed { GREEN } else { RED }));
                if !r.passed {
                    for l in r.output.iter().take(12) { out.push((l.clone(), DIM)); }
                }
            }
        }
        out
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn groups_exact_modules_and_keeps_each_referent_and_gate() {
        let root = "Root";
        let v = View::parse(
            "SYV|ROOT|Root\n\
             SYV|NODE|Root|theorem|body available|0|True\n\
             SYV|NODE|One|theorem|body available|0|True\n\
             SYV|MODULE|One|Shared\n\
             SYV|NODE|Two|theorem|body available|0|True\n\
             SYV|MODULE|Two|Shared\n\
             SYV|NODE|Gate|theorem|body available|0|True\n\
             SYV|NODE|Later|theorem|body available|0|True\n\
             SYV|MODULE|Later|Zed\n\
             SYV|EDGE|Root|body|One\n\
             SYV|EDGE|Root|body|Two\n\
             SYV|EDGE|Root|body|Gate\n\
             SYV|EDGE|Root|body|Later\n\
             SYV|DONE|5", root).unwrap();
        let bundle: Bundle = ["One", "Two", "Gate", "Later"].into_iter()
            .map(|n| (n.to_owned(), BTreeSet::from([vec![("body".into(), n.into())]]))).collect();
        let cancel = AtomicBool::new(false);
        let mut calls = vec![];
        let batch = Batch::plan(&v, &bundle).run(&cancel, |_| {}, |m| {
            calls.push(m.to_owned());
            cancel.store(true, Ordering::Relaxed);
            Ok(Receipt { module: m.into(), referent: String::new(), mode: Mode::ExactReplay, exit: Some(0),
                         passed: true, elapsed: Duration::ZERO, command: String::new(), output: vec![] })
        });
        assert_eq!(calls, ["Shared"]);
        assert_eq!(batch.passed(), 2);
        assert!(batch.cancelled);
        assert_eq!(batch.label(&batch.pins.iter().find(|p| p.name == "Gate").unwrap()).0, "GATED");
        assert_eq!(batch.label(&batch.pins.iter().find(|p| p.name == "Later").unwrap()).0, "NOT RUN");

        let mut stale = bundle;
        stale.get_mut("One").unwrap().insert(vec![("type only".into(), "One".into())]);
        let plan = Batch::plan(&v, &stale);
        assert!(plan.pins.iter().find(|p| p.name == "One").unwrap().gate.is_some());
    }
}

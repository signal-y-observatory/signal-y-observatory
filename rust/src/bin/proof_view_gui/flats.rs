#[derive(Default)]
struct Flats {
    hidden: bool,
    panes: [Vec<FlatPin>; 3],
    active: Option<usize>,
}
struct FlatPin {
    key: String,
    run: bool,
    scroll: usize,
}
impl App {
    fn flat_key(&mut self, code: K, modifiers: KeyModifiers) -> bool {
        if code == K::F(12) { self.flats.hidden = !self.flats.hidden; return true; }
        if let K::F(n @ 9..=11) = code {
            self.flats.hidden = false;
            let p = (n-9) as usize;
            if modifiers.contains(KeyModifiers::SHIFT) {
                self.flats.panes[p].pop();
            } else {
                let key = if self.catalog_open && self.focus==2 {
                    self.catalog_selected.clone()
                } else if self.focus == 0 && matches!(self.shelf,Shelf::Start) {
                    self.rows().get(self.cursor[0]).and_then(|(i,_)| CATALOG.get(*i)).map(|c| c.theorem.to_owned())
                } else if self.focus == 1 {
                    self.route.last().and_then(|name| self.view.as_ref()?.nodes.get(name))
                        .and_then(|node| node.refs.get(self.cursor[1])).map(|(_,name)| name.clone())
                } else { self.route.last().cloned() };
                let Some(key) = key else {
                    self.status = "Select a run, starter or loaded proof first".into();
                    return true;
                };
                if key=="current-eventuality" {self.status="Wait for a saved run ID".into();return true;}
                self.flats.panes[p].push(FlatPin { key, run:self.catalog_open && self.focus==2, scroll:0 });
            }
            self.flats.active = (!self.flats.panes[p].is_empty()).then_some(p);
            return true;
        }
        if self.flats.hidden { return false; }
        if let Some(p) = self.flats.active {
            if let Some(pin) = self.flats.panes[p].last_mut() {
                match code {
                    K::PageDown => pin.scroll = pin.scroll.saturating_add(5),
                    K::PageUp => pin.scroll = pin.scroll.saturating_sub(5),
                    _ => return false,
                }
                return true;
            }
        }
        false
    }
    fn paint_flats(&self,out:&mut impl Write,areas:[(u16,u16);3],end:u16)->io::Result<()> {
        if self.flats.hidden { return Ok(()); }
        let records = self.flats.panes.iter().any(|s|s.last().is_some_and(|p|p.run)).then(||self.catalog_rows());
        for (i,(x,w)) in areas.into_iter().enumerate() {
            let stack = &self.flats.panes[i];
            let Some(pin) = stack.last() else { continue };
            let mut body = vec![pin.key.clone()];
            if pin.run {
                if let Some(row) = records.as_ref().and_then(|rs|rs.iter().find(|r|r.key==pin.key)) {
                    body.push(format!("{}  {}",row.state,row.title));
                    body.extend(row.progress.iter().cloned());
                    body.extend(row.detail.iter().cloned());
                    for claim in &row.claims {
                        body.push(claim.name.clone());
                        body.extend(claim.statement.iter().cloned());
                    }
                } else {body.push("Run unavailable in current catalog".into());}
            } else if let Some(node) = self.view.as_ref().and_then(|v|v.nodes.get(&pin.key)) {
                body.push(node.statement.clone());
                body.extend(node.refs.iter().map(|(k,n)|format!("{k}: {n}")));
            } else {body.push("Outside loaded proof view".into());}
            body.push("Parent pins".into());
            body.extend(stack.iter().rev().skip(1).map(|p|p.key.clone()));
            let lines:Vec<_> = body.iter().flat_map(|s|wrap(s,w as usize)).collect();
            let height=end.saturating_sub(6) as usize;
            let start=pin.scroll.min(lines.len().saturating_sub(height));
            line(out,x,4,w,&format!("F{}  Flat {}  Shift+F{} back",9+i,stack.len(),9+i),CYAN,PANEL)?;
            line(out,x,5,w,&format!("{} / {}   PgUp PgDn",start+1,lines.len()),GOLD,BASE)?;
            for j in 0..height {
                line(out,x,6+j as u16,w,lines.get(start+j).map(String::as_str).unwrap_or(""),INK,BASE)?;
            }
        }
        Ok(())
    }
}
#[test]
fn independent_flat_parents() {
    let mut a=App::new();
    a.catalog_open=true; a.focus=2;
    for (n,key) in [(9,"a"),(10,"b"),(11,"c"),(9,"d")] {
        a.catalog_selected=Some(key.into());
        assert!(a.flat_key(K::F(n),KeyModifiers::NONE));
    }
    assert_eq!(a.flats.panes[0][1].key,"d");
    a.flat_key(K::F(9),KeyModifiers::SHIFT);
    assert_eq!(a.flats.panes.each_ref().map(|s|s.last().unwrap().key.as_str()),["a","b","c"]);
}
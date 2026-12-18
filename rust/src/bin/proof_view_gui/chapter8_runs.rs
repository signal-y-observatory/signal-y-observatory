// Shared Chapter 8 run/archive interaction inside the original proof viewer.
// Archived frames are only historical display data, never live proof authority.
use super::*;
use super::chapter8::{Check,Route,Stage};
use std::{fs::{self,OpenOptions},path::PathBuf,time::{SystemTime,UNIX_EPOCH}};

const WATCH_ORDER: [Stage;19] = [
    Stage::Relative, Stage::Rotating, Stage::Minkowski, Stage::Causal, Stage::Clock,
    Stage::Momentum, Stage::Energy, Stage::Equilibrium, Stage::Torque, Stage::Area,
    Stage::Radial, Stage::Gravity, Stage::Orbit, Stage::Sphere, Stage::Curvature,
    Stage::Geodesics, Stage::Deviation, Stage::Conservation, Stage::Expansion,
];
pub(super) const DWELL: Duration = Duration::from_millis(1450);

fn frame_count(stage: Stage) -> usize {
    match stage { Stage::Sphere => 4, Stage::Causal => 3, _ => 2 }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Frame { stage: Stage, index: usize }

struct Watch {
    route: Route,
    stage: usize,
    frame: usize,
    due: Option<Instant>,
    history: Vec<Frame>,
    review: Option<usize>,
    finished: bool,
}
impl Watch {
    fn queued() -> Self {
        Self { route: Route::new(), stage:0, frame:0, due:None,
            history:Vec::new(), review:None, finished:false }
    }
    fn live(&self) -> Frame { Frame {stage:WATCH_ORDER[self.stage],index:self.frame} }
    fn tick(&mut self, now:Instant, dwell:Duration) -> bool {
        let changed = self.route.poll();
        changed | self.advance(now,dwell)
    }
    fn advance(&mut self, now:Instant, dwell:Duration) -> bool {
        if self.finished { return false; }
        match self.route.check() {
            Check::Stopped(_) => { self.finished=true; return true; }
            Check::Proved => {}
            _ => return false,
        }
        if let Some(due)=self.due {
            if now < due { return false; }
            if self.frame+1 < frame_count(self.live().stage) {
                self.frame+=1;
            } else if self.stage+1 < WATCH_ORDER.len() {
                self.stage+=1;
                self.frame=0;
                self.due=None;
                self.route.watch_frame(self.live().stage,0);
                self.route.ensure_started();
                return true;
            } else {
                self.finished=true;
                return true;
            }
        }
        let frame=self.live();
        self.route.watch_frame(frame.stage,frame.index);
        self.history.push(frame);
        self.due=Some(now+dwell);
        true
    }
    fn browse(&mut self, forward:bool) {
        if self.history.is_empty() { return; }
        self.review=Some(match self.review {
            Some(i) if forward => (i+1).min(self.history.len()-1),
            Some(i) => i.saturating_sub(1),
            None if forward => 0,
            None => self.history.len()-1,
        });
    }
    fn toggle_view(&mut self) {
        if self.review.is_some() { self.review=None; }
        else if !self.history.is_empty() { self.review=Some(self.history.len()-1); }
    }
    fn input(&mut self, code:K, modifiers:KeyModifiers) -> bool {
        if matches!(code,K::Char('c'|'C')) && modifiers.contains(KeyModifiers::CONTROL) { return false; }
        if self.route.editing() {
            self.route.field_key(code);
            if !self.route.editing() { let f=self.live(); self.route.watch_frame(f.stage,f.index); }
            return true;
        }
        match code {
            K::Esc | K::Char('q') => return false,
            K::Left => self.browse(false),
            K::Right => self.browse(true),
            K::Tab => self.toggle_view(),
            K::Char('i'|'I') if self.finished && self.review.map(|i|self.history[i].stage)==Some(Stage::Conservation) => {
                self.route.watch_frame(Stage::Conservation,0);
                if !self.route.field_key(code) || !self.route.editing() {
                    let f=self.live(); self.route.watch_frame(f.stage,f.index);
                }
            }
            _ => {}
        }
        if !self.route.editing() {
            let f=self.live(); self.route.watch_frame(f.stage,f.index);
        }
        true
    }
    fn paint(&mut self,out:&mut impl Write,w:u16,h:u16) -> io::Result<()> {
        if self.route.editing() { return chapter8::paint(&self.route,out,w,h); }
        let live=self.live();
        let frame=self.review.map_or(live,|i|self.history[i]);
        self.route.watch_frame(frame.stage,frame.index);
        let result=chapter8::paint(&self.route,out,w,h)
            .and_then(|()| {
                if matches!(self.route.check(),Check::Proved) {
                    if let Some(strip)=motion_strip(frame) { line(out,0,11,w,strip,CYAN,BASE)?; }
                }
                Ok(())
            });
        self.route.watch_frame(live.stage,live.index);
        result?;
        let state=if self.finished {
            if matches!(self.route.check(),Check::Proved) {"COMPLETE"} else {"STOPPED"}
        } else {"RUNNING"};
        line(out,w-17,0,17,if self.review.is_some() {"[ HISTORY ]"} else {"[ LIVE ]"},CYAN,ACTIVE)?;
        line(out,0,1,w,&format!("LIVE {state}  |  stage {}/{}  |  {} recorded views",self.stage+1,WATCH_ORDER.len(),self.history.len()),DIM,BASE)?;
        let label=match self.review {
            Some(i)=>format!("Recorded view {}/{}  |  frame {}/{}",i+1,self.history.len(),frame.index+1,frame_count(frame.stage)),
            None if self.finished=>format!("Live run {state}  |  recorded frames are available in History"),
            None if self.due.is_some()=>format!("Live frame {}/{}  |  advances automatically",frame.index+1,frame_count(frame.stage)),
            None=>String::from("Live check  |  waits for the Lean result"),
        };
        line(out,0,3,w,&label,CYAN,BASE)?;
        let controls=if self.finished && self.review.map(|i|self.history[i].stage)==Some(Stage::Conservation) {
            "F2: runs | Left/Right: history | 1-3: set | Tab: cycle | I: pair"
        } else {
            "F2: runs | N: new | Left/Right: history | 1-3: set bookmark | Tab: cycle"
        };
        line(out,0,h-2,w,controls,CYAN,BASE)
    }
}

fn motion_strip(frame:Frame)->Option<&'static str> {
    let i=frame.index;
    Some(match frame.stage {
        Stage::Relative=>["t=0    A o--------o B       gap +2","t=1          A o--------o B gap +2"][i],
        Stage::Rotating=>["angle 0      o--------> +x        r=(2,0)","angle pi/2   o  ^ +y              r=(0,2)"][i],
        Stage::Minkowski=>["original   (ct,x) (0,2)   --->        interval -4","boosted    (ct,x) (-3/2,5/2)   ↘     interval -4"][i],
        Stage::Causal=>["ct=0  A o                 both routes start here","ct=1  A | B ↗             x=0 vs x=1/2","ct=2  B o                 both routes arrive here"][i],
        Stage::Clock=>["WAIT       o | o | o        proper time 2","OUT/BACK   o > o < o        proper time sqrt(3)"][i],
        _=>return None,
    })
}

// ASCII only, and only for exact frames with a corresponding saved Lean result.
fn checked_ascii(f:Frame)->Option<&'static str> {
    Some(match (f.stage,f.index) {
        (Stage::Relative,0)=>"t0: A----B      r=+2",
        (Stage::Relative,1)=>"t1:    A----B   r=+2",
        (Stage::Rotating,0)=>"r=(2,0)  --->  |r|^2=4",
        (Stage::Rotating,1)=>"r=(0,2)    ^   |r|^2=4",
        (Stage::Minkowski,0)=>"(ct,x)=(0,2)  I=-4",
        (Stage::Minkowski,1)=>"(ct,x)=(-3/2,5/2)  I=-4",
        (Stage::Causal,0)=>"t=0    A=B (same start)",
        (Stage::Causal,1)=>"t=1    xA=0  xB=1/2",
        (Stage::Causal,2)=>"t=2    A=B (same end)",
        (Stage::Clock,0)=>"WAIT       o---o---o  2",
        (Stage::Clock,1)=>"OUT/BACK   o->o<-o  sqrt3",
        _=>return None,
    })
}

fn proof_rail(frames:&[Frame],active:Option<usize>)->String {
    let mut frontier=0;
    for frame in frames {
        if let Some(index)=WATCH_ORDER.iter().position(|stage|*stage==frame.stage) {
            frontier=frontier.max(index+1);
        }
    }
    let symbols:String=(0..WATCH_ORDER.len()).map(|i|
        if i<frontier {'='} else if active==Some(i) {'>'} else {'.'}
    ).collect();
    format!("[{symbols}]")
}

#[cfg(test)]
#[test]
fn ascii_only_moves_with_proof_records() {
    let waiting=proof_rail(&[],Some(0));
    assert_eq!(waiting,"[>..................]");
    assert_eq!(waiting,proof_rail(&[],Some(0)));
    let a=Frame{stage:Stage::Relative,index:0};
    let b=Frame{stage:Stage::Relative,index:1};
    assert_eq!(proof_rail(&[a],None),"[=..................]");
    assert_ne!(checked_ascii(a),checked_ascii(b));
    assert!(checked_ascii(Frame{stage:Stage::Energy,index:0}).is_none());
}

const ACTIVE_RUNS: usize = 2;

const ARCHIVE_HEADER:&str="SIGNAL_Y_CHAPTER8_RUN_V1";

#[derive(Default)]
struct Archive {
    frames: Vec<Frame>,
    ending: Option<&'static str>,
    started: bool,
    damaged: bool,
}

fn checked_order()->impl Iterator<Item=Frame> {
    WATCH_ORDER.into_iter().flat_map(|stage|
        (0..frame_count(stage)).map(move |index|Frame {stage,index}))
}

impl Archive {
    fn read(path:&Path)->io::Result<Self> {
        let text=fs::read_to_string(path)?;
        let mut lines=text.split_inclusive('\n');
        let mut a=Self::default();
        let mut order=checked_order().peekable();
        if lines.next()!=Some("SIGNAL_Y_CHAPTER8_RUN_V1\n") {
            return Err(io::Error::other("Unrecognized run record format"));
        }
        for line in lines {
            let Some(line)=line.strip_suffix('\n') else { a.damaged=true; break };
            match line {
                "started" if !a.started && a.ending.is_none()=>a.started=true,
                "complete" if a.started && a.ending.is_none() && order.peek().is_none()=>a.ending=Some("COMPLETE"),
                "stopped" if a.started && a.ending.is_none()=>a.ending=Some("STOPPED"),
                _ if a.started && a.ending.is_none() && line.starts_with("frame ")=>{
                    let Some(f)=order.next() else {a.damaged=true; break};
                    if line!=frame_record(f) {a.damaged=true; break;}
                    a.frames.push(f);
                }
                _=>{a.damaged=true;break;}
            }
        }
        Ok(a)
    }
    fn state(&self)->&'static str {
        if self.damaged {"PARTIAL"}
        else if let Some(end)=self.ending {end}
        else if self.started {"UNFINISHED"}
        else {"QUEUED BEFORE CLOSE"}
    }
}
fn frame_record(f:Frame)->String {
    format!("frame {} {}",WATCH_ORDER.iter().position(|s|*s==f.stage).unwrap(),f.index)
}

struct Run {
    watch: Watch,
    started: bool,
    archive: Option<Archive>,
    retry_parent: Option<String>,
    path: Option<PathBuf>,
    written: usize,
    started_written: bool,
    end_written: bool,
    write_failed: bool,
    history_cursor: usize,
    bookmarks: [Option<usize>;3],
    tab_slot: Option<usize>,
    last_review: Option<usize>,
}
impl Run {
    fn new(path:Option<PathBuf>)->Self {
        Self {watch:Watch::queued(),started:false,archive:None,retry_parent:None,path,written:0,
            started_written:false,end_written:false,write_failed:false,history_cursor:0,
            bookmarks:[None;3],tab_slot:None,last_review:None}
    }
    fn frames(&self)->&[Frame] {
        self.archive.as_ref().map_or(&self.watch.history,|a|&a.frames)
    }
    fn state(&self) -> &'static str {
        if let Some(a)=&self.archive {a.state()}
        else if self.write_failed { "ARCHIVE ERROR" }
        else if !self.started { "QUEUED" }
        else if !self.watch.finished { "RUNNING" }
        else if matches!(self.watch.route.check(),Check::Proved) { "COMPLETE" }
        else { "STOPPED" }
    }
    fn group(&self)->u8 {
        match self.state() { "RUNNING"=>0, "QUEUED"=>1, _=>2 }
    }
    fn selected_history(&self)->Option<usize> {
        if self.archive.is_some() {
            (self.history_cursor<self.frames().len()).then_some(self.history_cursor)
        } else { self.watch.review }
    }
    fn mark(&mut self,slot:usize)->io::Result<()> {
        let Some(index)=self.selected_history() else {return Ok(())};
        if let Some(p)=&self.path {
            if self.archive.is_none() && index>=self.written {
                return Err(io::Error::other("Frame has not been saved yet"));
            }
            let mut out=OpenOptions::new().create(true).append(true).open(p.with_extension("bookmarks"))?;
            write!(out,"\n{slot} {index}\n")?;
            out.sync_data()?;
        }
        self.bookmarks[slot]=Some(index);
        self.tab_slot=Some(slot);
        Ok(())
    }
    fn restore_marks(&mut self) {
        let Some(p)=&self.path else {return};
        let Ok(source)=fs::read_to_string(p.with_extension("bookmarks")) else {return};
        let count=self.frames().len();
        for record in source.split_terminator('\n').take(source.bytes().filter(|b|*b==b'\n').count()) {
            let Some((slot,index))=record.split_once(' ') else {continue};
            let (Ok(slot),Ok(index))=(slot.parse::<usize>(),index.parse::<usize>()) else {continue};
            if slot<3 && index<count {self.bookmarks[slot]=Some(index);}
        }
    }
    fn tab(&mut self) {
        let historical=self.archive.is_some();
        let next=self.tab_slot.map_or(0,|i|i+1);
        let saved=self.bookmarks.iter().enumerate().skip(next)
            .find_map(|(i,b)|b.map(|position|(i,position)));
        let target=if historical {saved.or_else(||self.bookmarks.iter().enumerate()
            .find_map(|(i,b)|b.map(|position|(i,position))))} else {saved};
        if let Some((slot,index))=target {
            self.tab_slot=Some(slot);
            if historical {self.history_cursor=index;} else {self.watch.review=Some(index);}
        } else {
            self.tab_slot=None;
            if historical {return;}
            if let Some(index)=self.watch.review.take() { self.last_review=Some(index); }
            else if !self.watch.history.is_empty() {
                self.watch.review=Some(self.last_review.unwrap_or(self.watch.history.len()-1));
            }
        }
    }
    fn persist(&mut self)->io::Result<()> {
        let Some(path)=&self.path else {return Ok(())};
        if self.archive.is_some() || (self.started_written==self.started &&
            self.written==self.watch.history.len() && self.end_written==self.watch.finished) {return Ok(())}
        let mut f=OpenOptions::new().append(true).open(path)?;
        let mut data=String::new();
        if self.started && !self.started_written {data.push_str("started\n");}
        for &frame in &self.watch.history[self.written..] {
            data.push_str(&frame_record(frame)); data.push('\n');
        }
        if self.watch.finished && !self.end_written {
            data.push_str(if self.state()=="COMPLETE" {"complete\n"} else {"stopped\n"});
        }
        f.write_all(data.as_bytes())?;
        f.sync_data()?;
        self.started_written=self.started;
        self.written=self.watch.history.len();
        self.end_written=self.watch.finished;
        Ok(())
    }
}

pub(super) struct Runs {
    entries: Vec<Run>,
    visible: usize,
    cursor: Option<usize>,
    compare_first: Option<usize>,
    comparison: Option<(usize,usize,usize)>,
    directory: Option<PathBuf>,
    issue: Option<String>,
}
impl Runs {
    fn empty(directory:Option<PathBuf>)->Self {
        Self {entries:vec![],visible:0,cursor:None,compare_first:None,comparison:None,directory,issue:None}
    }
    pub(super) fn load(directory:PathBuf)->io::Result<Self> {
        fs::create_dir_all(&directory)?;
        let mut paths=fs::read_dir(&directory)?.collect::<Result<Vec<_>,_>>()?;
        paths.sort_by_key(|e|e.file_name());
        let mut runs=Self::empty(Some(directory));
        for e in paths {
            if !e.file_type()?.is_file() || e.path().extension().and_then(|s|s.to_str())!=Some("sy-run") {continue;}
            let mut run=Run::new(Some(e.path()));
            match Archive::read(&e.path()) {
                Ok(a)=>run.archive=Some(a),
                Err(_)=>run.archive=Some(Archive{damaged:true,..Archive::default()}),
            }
            run.retry_parent=fs::read_to_string(e.path().with_extension("retry-of")).ok()
                .filter(|s|s.len()<90 && s.ends_with(".sy-run") && s.bytes().all(|b|b.is_ascii_digit() || b".-syrun".contains(&b)));
            run.restore_marks();
            runs.entries.push(run);
        }
        Ok(runs)
    }
    pub(super) fn open(directory:PathBuf)->io::Result<Self> {
        let mut runs=Self::load(directory)?;
        runs.enqueue();
        if runs.entries.is_empty() {return Err(io::Error::other(runs.issue.unwrap_or_else(||"Could not start a recorded run".into())))}
        // Start on the list without changing the background traversal.
        runs.cursor=runs.order().first().copied();
        Ok(runs)
    }
    fn new_path(&self)->io::Result<Option<PathBuf>> {
        let Some(dir)=&self.directory else {return Ok(None)};
        let now=SystemTime::now().duration_since(UNIX_EPOCH).map_err(io::Error::other)?.as_millis();
        for n in 0..100 {
            let path=dir.join(format!("{now:016}-{}-{n:03}.sy-run",std::process::id()));
            match OpenOptions::new().write(true).create_new(true).open(&path) {
                Ok(mut f)=>{writeln!(f,"{ARCHIVE_HEADER}")?; f.sync_all()?; return Ok(Some(path));}
                Err(e) if e.kind()==io::ErrorKind::AlreadyExists=>{},
                Err(e)=>return Err(e),
            }
        }
        Err(io::Error::other("Could not allocate a distinct run record"))
    }
    pub(super) fn retry_unfinished(&mut self, key:&str)->Option<String> {
        let source=self.entries.iter().find(|run|run.path.as_ref().and_then(|p|p.file_name())
            .is_some_and(|name|name==key))?;
        if source.archive.is_none() && matches!(source.state(),"RUNNING"|"QUEUED") {
            return Some(key.to_owned());
        }
        if source.state()!="UNFINISHED" {return None;}
        if let Some(existing)=self.entries.iter().find(|run|run.archive.is_none()
            && matches!(run.state(),"RUNNING"|"QUEUED") && run.retry_parent.as_deref()==Some(key)) {
            return existing.path.as_ref()?.file_name().map(|n|n.to_string_lossy().into_owned());
        }
        let p=source.path.as_ref()?;
        // Do not trust a stale row, and never append checked frames to the old recording.
        if Archive::read(p).ok()?.state()!="UNFINISHED" {return None;}
        let before=self.entries.len();
        self.enqueue();
        let run=self.entries.get_mut(before)?;
        let new=run.path.as_ref()?;
        let result=new.file_name()?.to_string_lossy().into_owned();
        run.retry_parent=Some(key.to_owned());
        if let Err(e)=fs::write(new.with_extension("retry-of"),key) {
            self.issue=Some(format!("Retry started, but could not save its link to the earlier run: {e}"));
        }
        Some(result)
    }
    pub(super) fn enqueue(&mut self) {
        let path=match self.new_path() {
            Ok(p)=>p,
            Err(e)=>{self.issue=Some(format!("New run not started: {e}"));return;}
        };
        let next=self.entries.len();
        self.entries.push(Run::new(path));
        if self.cursor.is_some() { self.cursor=Some(next); }
        else { self.visible=next; }
        self.start_waiting();
    }
    fn start_waiting(&mut self) -> bool {
        let active=self.entries.iter().filter(|r|r.archive.is_none() && r.started &&
            ((!r.watch.finished && !r.write_failed) || !r.watch.route.worker_idle())).count();
        let mut changed=false;
        for r in self.entries.iter_mut().filter(|r|r.archive.is_none() && !r.started && !r.write_failed).take(ACTIVE_RUNS.saturating_sub(active)) {
            r.started=true;
            if let Err(e)=r.persist() {
                r.started=false;
                r.write_failed=true;
                changed=true;
                self.issue=Some(format!("Archive write failed; queued run not started: {e}"));
                break;
            }
            r.watch.route.ensure_started();
            changed=true;
        }
        changed
    }
    pub(super) fn tick(&mut self,now:Instant,dwell:Duration)->bool {
        let mut changed=false;
        for r in self.entries.iter_mut().filter(|r|r.archive.is_none() && r.started) {
            // Never retry a potentially partial append or schedule another gate.
            if r.write_failed { changed |= r.watch.route.poll(); continue; }
            let step=r.watch.tick(now,dwell);
            changed |= step;
            if step {
                if let Err(e)=r.persist() {
                    r.write_failed=true;
                    self.issue=Some(format!("Run stopped because its archive could not be written: {e}"));
                }
            }
        }
        changed | self.start_waiting()
    }
    fn order(&self)->Vec<usize> {
        let mut order:Vec<_>=(0..self.entries.len()).collect();
        order.sort_by_key(|&i|(self.entries[i].group(),i));
        order
    }
    fn list_move(&self,i:usize,forward:bool)->usize {
        let order=self.order();
        let pos=order.iter().position(|&x|x==i).unwrap_or(0);
        order[if forward {(pos+1).min(order.len()-1)} else {pos.saturating_sub(1)}]
    }
    pub(super) fn input(&mut self,code:K,modifiers:KeyModifiers)->bool {
        if matches!(code,K::Char('c'|'C')) && modifiers.contains(KeyModifiers::CONTROL) { return false; }
        if let Some((a,b,i))=self.comparison {
            let end=self.entries[a].frames().len().max(self.entries[b].frames().len()).saturating_sub(1);
            match code {
                K::Left=>self.comparison=Some((a,b,i.saturating_sub(1))),
                K::Right=>self.comparison=Some((a,b,(i+1).min(end))),
                K::Esc|K::F(2)=>self.comparison=None,
                _=>{},
            }
            return true;
        }
        if self.cursor.is_none() && self.entries[self.visible].watch.route.editing() {
            return self.entries[self.visible].watch.input(code,modifiers);
        }
        match (self.cursor,code) {
            (Some(i),K::Up) => self.cursor=Some(self.list_move(i,false)),
            (Some(i),K::Down) => self.cursor=Some(self.list_move(i,true)),
            (Some(i),K::Enter) => { self.visible=i; self.cursor=None; }
            (Some(i),K::Char('c'|'C')) => match self.compare_first {
                Some(a) if a!=i=>{self.comparison=Some((a,i,0));self.compare_first=None;}
                Some(_)=>self.compare_first=None,
                None=>self.compare_first=Some(i),
            },
            (_,K::F(2)) => self.cursor=if self.cursor.is_some() {None} else {Some(self.visible)},
            (Some(_),K::Esc)=>self.cursor=None,
            (_,K::Char('n'|'N'|'r'|'R'))=>self.enqueue(),
            (Some(_),_)=>{},
            (None,_)=>{
                let r=&mut self.entries[self.visible];
                match code {
                    K::Tab => {r.tab();return true;}
                    K::Char(c @ '1'..='3') => {
                        if let Err(e)=r.mark((c as u8-b'1') as usize) {self.issue=Some(format!("Bookmark not saved: {e}"));}
                        return true;
                    }
                    K::Left|K::Right=>r.tab_slot=None,
                    _=>{}
                }
                if let Some(a)=&r.archive {
                    match code {
                        K::Left=>r.history_cursor=r.history_cursor.saturating_sub(1),
                        K::Right=>r.history_cursor=(r.history_cursor+1).min(a.frames.len().saturating_sub(1)),
                        K::Esc|K::Char('q')=>return false,
                        _=>{},
                    }
                } else {return r.watch.input(code,modifiers);}
            }
        }
        true
    }
    fn checking(r:&Run)->bool {
        r.started && r.archive.is_none() && !r.write_failed && r.watch.route.currently_checking()
    }
    pub(super) fn at_list(&self)->bool { self.cursor.is_some() && self.comparison.is_none() }
    pub(super) fn show_list(&mut self) { self.comparison=None; self.cursor=Some(self.visible); }
    pub(super) fn click_row(&mut self,y:u16,rows:u16)->bool {
        let Some(cursor)=self.cursor else {return false;};
        if self.comparison.is_some() || y<3 || y>=rows-2 {return false;}
        let order=self.order();
        let selected=order.iter().position(|&i|i==cursor).unwrap_or(0);
        let base=(selected+1).saturating_sub((rows-5) as usize);
        let Some(&entry)=order.get(base+(y-3) as usize) else {return false;};
        self.visible=entry;
        self.cursor=None;
        true
    }
    fn orbit_visible(&self)->bool {
        if self.comparison.is_some(){return false;}
        if self.cursor.is_some() { self.entries.iter().any(Self::checking) }
        else { self.entries.get(self.visible).is_some_and(Self::checking) }
    }
    pub(super) fn catalog_review(&mut self,key:&str,code:K)->bool {
        let Some(r)=self.entries.iter_mut().find(|r|r.path.as_ref().and_then(|p|p.file_name()).is_some_and(|n|n==key)) else{return false;};
        match code {
            K::Tab=>r.tab(),
            K::Left|K::Right=>{
                let forward=code==K::Right;
                r.tab_slot=None;
                if let Some(a)=&r.archive {
                    r.history_cursor=if forward {(r.history_cursor+1).min(a.frames.len().saturating_sub(1))} else {r.history_cursor.saturating_sub(1)};
                } else {r.watch.browse(forward);}
            }
            K::Char(c @ '1'..='3')=>{
                if let Err(e)=r.mark((c as u8-b'1') as usize) {self.issue=Some(format!("Bookmark not saved: {e}"));}
            }
            _=>return false,
        }
        true
    }
    pub(super) fn catalog_rows(&self)->Vec<super::run_catalog::Row> {
        self.order().into_iter().map(|i|{
            let run=&self.entries[i];
            let stage=if run.archive.is_some() {run.frames().last().map(|f|f.stage)}
                else if run.started {Some(run.watch.live().stage)} else {None};
            let title=stage.map_or("Chapter 8 sequence",|s|s.title().trim_start_matches("SIGNAL Y / CHAPTER "));
            let mut detail=vec![format!("{} recorded frames",run.frames().len())];
            if let Some(id)=&run.retry_parent {
                detail.push(format!("Fresh retry of {id}. Previous recording kept."));
            }
            if Self::checking(run) {
                detail.push(format!("Lean checking stage {}/{}: {}",run.watch.stage+1,WATCH_ORDER.len(),title));
            }
            if let Some(frame)=run.selected_history().and_then(|index|run.frames().get(index).copied())
                .or_else(||run.frames().last().copied()) {
                detail.push(format!("Recorded frame: {} / step {}",frame.stage.title(),frame.index+1));
                if let Some(scene)=motion_strip(frame){detail.push(scene.into());}
            }
            let marks=run.bookmarks.iter().enumerate().filter_map(|(slot,f)|f.map(|i|format!("{}:{}",slot+1,i+1))).collect::<Vec<_>>();
            if !marks.is_empty() {detail.push(format!("Bookmarks (slot:frame): {}",marks.join("  ")));}

            if run.archive.is_none() {
                if let Check::Stopped(error)=run.watch.route.check() {detail.push(error.clone());}
            }
            if run.archive.is_some(){detail.push("Historical readback. No fresh Lean check.".into());}
            let inspected_stage=run.selected_history().and_then(|i|run.frames().get(i)).map(|f|f.stage).or(stage);
            let claims=if let Some(s)=inspected_stage {
                let (namespace,claims,source)=s.primary_claims();
                detail.push(if run.archive.is_some() {"Current source for the recorded panel:"} else {"Primary Lean checker:"}.into());
                super::run_catalog::claims(namespace,claims,source)
            } else {Vec::new()};
            super::run_catalog::Row {
                key:run.path.as_ref().and_then(|p|p.file_name()).map_or_else(||format!("Chapter8-{i}"),|q|q.to_string_lossy().into_owned()),
                title:format!("Ch8 #{:03} {title}",i+1), state:run.state().into(),
                progress:(run.archive.is_none() && run.started && !run.watch.finished)
                    .then(||format!("{:02}/{} {}f",run.watch.stage+1,WATCH_ORDER.len(),run.frames().len())),
                rail:Some(proof_rail(run.frames(),Self::checking(run).then_some(run.watch.stage))),
                checked_ascii:run.selected_history().and_then(|i|run.frames().get(i))
                    .or_else(||run.frames().last()).and_then(|f|checked_ascii(*f)),
                group:run.group(), orbit:Self::checking(run), claims, detail,
            }
        }).collect()
    }
    fn orbit_badge(&self,out:&mut impl Write,w:u16,row:u16,background:Color)->io::Result<()> {
        line(out,w-24,row,24,"\u{25cb} Orbiting now",CYAN,background)
    }
    fn paint_orbit(&self,out:&mut impl Write,w:u16)->io::Result<()> {
        if self.cursor.is_some() || !self.orbit_visible(){return Ok(());}
        self.orbit_badge(out,w,1,ACTIVE)
    }
    fn draw_pair(&self,out:&mut impl Write,w:u16,h:u16,a:usize,b:usize,i:usize)->io::Result<()> {
        line(out,0,0,w,"SIGNAL Y / CHAPTER 8 / COMPARE TWO RUNS",VIOLET,TOP)?;
        let half=w/2;
        for (x,j) in [(0,a),(half,b)] {
            let r=&self.entries[j];
            line(out,x,2,half,&format!("RUN {:03}  {}  {}",j+1,r.state(),if r.archive.is_some() {"ARCHIVED"} else {"SESSION"}),CYAN,BASE)?;
            line(out,x,3,half,&format!("{} frames recorded",r.frames().len()),INK,BASE)?;
            if let Some(f)=r.frames().get(i) {
                line(out,x,5,half,f.stage.title().trim_start_matches("SIGNAL Y / CHAPTER "),INK,BASE)?;
                line(out,x,6,half,&format!("Stage frame {}/{}",f.index+1,frame_count(f.stage)),INK,BASE)?;
            } else {
                line(out,x,5,half,"No recorded frame at this position",GOLD,BASE)?;
            }
        }
        line(out,0,8,w,&format!("Aligned position {} | archived frames are not freshly checked",i+1),DIM,BASE)?;
        line(out,0,h-2,w,"Left/Right: align recorded frames | Esc/F2: runs",CYAN,BASE)
    }
    pub(super) fn paint(&mut self,out:&mut impl Write,w:u16,h:u16)->io::Result<()> {
        if let Some((a,b,i))=self.comparison {return self.draw_pair(out,w,h,a,b,i);}
        if let Some(cursor)=self.cursor {
            line(out,0,0,w,"SIGNAL Y / CHAPTER 8 / RUNS",VIOLET,TOP)?;
            let label=if let Some(a)=self.compare_first {format!("Run {:03} selected. Choose another run and press C.",a+1)}
                else {"Running first, then Queued, then History. Archived frames are read-only.".into()};
            line(out,0,1,w,&label,DIM,BASE)?;
            let counts=self.entries.iter().fold([0;3],|mut a,r|{a[r.group() as usize]+=1;a});
            line(out,0,2,w,&format!("Running {}  |  Queued {}  |  History {}",counts[0],counts[1],counts[2]),CYAN,BASE)?;
            let slots=(h-5) as usize;
            let order=self.order();
            let selected=order.iter().position(|&i|i==cursor).unwrap_or(0);
            let base=(selected+1).saturating_sub(slots);
            for (position,&j) in order.iter().enumerate().skip(base).take(slots) {
                let r=&self.entries[j];
                let focus=if j==cursor {">"} else {" "};
                let label=format!("{focus} Run {:03}  {:19}   {:>2} frames   {}", j+1,r.state(),r.frames().len(),if r.archive.is_some() {"ARCHIVED"} else {"SESSION"});
                let row=(position-base+3) as u16;
                let background=if j==cursor {ACTIVE} else {BASE};
                line(out,0,row,w,&label,INK,background)?;
                if Self::checking(r) { self.orbit_badge(out,w,row,background)?; }
            }
            line(out,0,h-2,w,"Up/Down: select | Enter: open | C: mark/compare two | N: new | Esc: main",CYAN,BASE)?;
        } else {
            let run=&mut self.entries[self.visible];
            if let Some(a)=&run.archive {
                if let Some(&f)=a.frames.get(run.history_cursor) {
                    let mut preview=Route::new();
                    preview.display_recorded_prefix(a.frames.iter().map(|f|f.stage));
                    preview.watch_frame(f.stage,f.index);
                    chapter8::paint(&preview,out,w,h)?;
                    if let Some(strip)=motion_strip(f) {line(out,0,11,w,strip,CYAN,BASE)?;}
                }
                line(out,w-17,0,17,"[ ARCHIVE ]",GOLD,ACTIVE)?;
                line(out,0,1,w,"Historical display only. Lean has not rechecked this archive.",GOLD,BASE)?;
                line(out,0,2,w,&format!("{} / {} recorded frames",a.state(),a.frames.len()),DIM,BASE)?;
                line(out,0,3,w,&format!("Recorded position {}/{}",if a.frames.is_empty(){0}else{run.history_cursor+1},a.frames.len()),CYAN,BASE)?;
                line(out,0,h-2,w,"F2: runs | Left/Right: history | 1-3: set bookmark | Tab: cycle | Esc: close",CYAN,BASE)?;
            } else {
                run.watch.paint(out,w,h)?;
                if run.watch.route.editing() { return self.paint_orbit(out,w); }
                if !run.started {
                    line(out,0,2,w,"QUEUED / waiting for an independent run slot",GOLD,BASE)?;
                    line(out,0,3,w,"No checks have started for this run.",DIM,BASE)?;
                }
            }
            let marks=run.bookmarks.iter().enumerate().map(|(i,p)|match p {
                Some(n)=>format!("{}:{}",i+1,n+1),None=>format!("{}:empty",i+1),
            }).collect::<Vec<_>>().join("  ");
            let slot=run.tab_slot.map_or(String::new(),|i|format!("  |  Viewing bookmark {}",i+1));
            line(out,0,h-1,w,&format!("[ RUN {:03} / {:03} ]  Bookmarks {marks}{slot}",self.visible+1,self.entries.len()),VIOLET,BASE)?;
        }
        if let Some(issue)=&self.issue {line(out,0,h-1,w,issue,GOLD,BASE)?;}
        self.paint_orbit(out,w)
    }
}

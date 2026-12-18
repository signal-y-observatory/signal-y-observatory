use crossterm::{
    cursor::{Hide, MoveTo, Show},
    event::{self, Event, KeyCode as K, KeyEventKind, KeyModifiers},
    execute, queue,
    style::{Color, Print, ResetColor, SetBackgroundColor, SetForegroundColor},
    terminal::{self, Clear, ClearType, EnterAlternateScreen, LeaveAlternateScreen},
};
use std::{
    io::{self, Write}, path::Path, process::{Command, Stdio},
    sync::mpsc::{self, Receiver}, thread, time::{Duration, Instant},
};
use unicode_width::UnicodeWidthChar;

#[path = "proof_view_gui/chapter8.rs"]
mod chapter8;
use chapter8::{Check, Route, Stage};

fn repo_root() -> &'static Path {
    Path::new(env!("CARGO_MANIFEST_DIR")).parent().expect("repository root")
}

fn key(route: &mut Route, code: K, modifiers: KeyModifiers) -> bool {
    if matches!(code, K::Char('c' | 'C')) && modifiers.contains(KeyModifiers::CONTROL) {
        return false;
    }
    if route.field_key(code) { return true; }
    match code {
        K::Esc | K::Char('q') => { route.leave(); return false; }
        K::Char('r' | 'R') => route.run_all(),
        K::Char('b' | 'B') => route.toggle_momentum(),
        K::Char('e' | 'E') => route.toggle_energy(),
        K::Char('u' | 'U') => route.toggle_equilibrium(),
        K::Char('t' | 'T') => route.toggle_torque(),
        K::Char('a' | 'A') => route.toggle_area(),
        K::Char('d' | 'D') => route.toggle_radial(),
        K::Char('g' | 'G') => route.toggle_gravity(),
        K::Char('o' | 'O') => route.toggle_orbit(),
        K::Char('l' | 'L') => route.toggle_sphere(),
        K::Char('c' | 'C') => route.toggle_curvature(),
        K::Char('n' | 'N') => route.toggle_geodesics(),
        K::Char('v' | 'V') => route.toggle_deviation(),
        K::Char('j' | 'J') => route.toggle_conservation(),
        K::Char('x' | 'X') => route.toggle_expansion(),
        K::Enter => route.recheck(),
        K::Right | K::Tab => route.navigate(true),
        K::Left | K::BackTab => route.navigate(false),
        _ => {}
    }
    true
}

fn body(route: &Route) -> io::Result<String> {
    let mut frame = Vec::new();
    chapter8::paint(route, &mut frame, 105, 25)?;
    String::from_utf8(frame).map_err(io::Error::other)
}

fn wait_stage(route: &mut Route, stage: Stage) -> Result<(), Box<dyn std::error::Error>> {
    if route.stage != stage {
        return Err(format!("Expected {stage:?}, found {:?}", route.stage).into());
    }
    let deadline = Instant::now() + Duration::from_secs(240);
    loop {
        route.poll();
        match route.check() {
            Check::Proved => { println!("PASS {:?}", route.stage); return Ok(()); }
            Check::Stopped(reason) => return Err(reason.clone().into()),
            _ if Instant::now() >= deadline => return Err(format!("{stage:?} timed out").into()),
            _ => thread::sleep(Duration::from_millis(40)),
        }
    }
}

fn verify() -> Result<(), Box<dyn std::error::Error>> {
    let mut r = Route::new();
    key(&mut r, K::Char('r'), KeyModifiers::NONE);
    let deadline=Instant::now()+Duration::from_secs(900);
    while !r.reached_all() {
        r.poll();
        if let Check::Stopped(reason)=r.check() { return Err(reason.clone().into()); }
        if Instant::now() >= deadline { return Err("Five-panel replay timed out".into()); }
        if !r.reached_all() { thread::sleep(Duration::from_millis(40)); }
    }
    if r.stage != Stage::Clock || !matches!(r.check(),Check::Proved) {
        return Err("Five-panel replay did not finish at a proved clock".into());
    }
    println!("PASS Relative, Rotating, Minkowski, Causal, and Clock (ordered live replay)");
    for (ch,stage) in [
        ('b',Stage::Momentum),('e',Stage::Energy),('u',Stage::Equilibrium),
        ('t',Stage::Torque),('a',Stage::Area),('d',Stage::Radial),('g',Stage::Gravity),
        ('o',Stage::Orbit),('l',Stage::Sphere),('c',Stage::Curvature),
        ('n',Stage::Geodesics),('v',Stage::Deviation),('j',Stage::Conservation),
    ] {
        key(&mut r,K::Char(ch),KeyModifiers::NONE);
        wait_stage(&mut r,stage)?;
    }
    key(&mut r,K::Char('i'),KeyModifiers::NONE);
    for ch in "0 1 2 0 0".chars() { key(&mut r,K::Char(ch),KeyModifiers::NONE); }
    key(&mut r,K::Tab,KeyModifiers::NONE);
    for ch in "7 1 -1/2 3 0".chars() { key(&mut r,K::Char(ch),KeyModifiers::NONE); }
    key(&mut r,K::Enter,KeyModifiers::NONE);
    let deadline = Instant::now() + Duration::from_secs(240);
    loop {
        r.poll();
        let frame = body(&r)?;
        if frame.contains("PROVED / EXACT CUSTOM PAIR") {
            if !frame.contains("(0,-5/2,3,0)") { return Err("Wrong custom pair result".into()); }
            break;
        }
        if frame.contains("Lean stopped") || Instant::now() >= deadline {
            return Err("Custom pair did not return a proof receipt".into());
        }
        thread::sleep(Duration::from_millis(40));
    }
    key(&mut r,K::Backspace,KeyModifiers::NONE);
    if !body(&r)?.contains("NO RECEIPT") { return Err("Edit did not invalidate receipt".into()); }
    println!("PASS custom field pair and invalidation");
    if !key(&mut r,K::Esc,KeyModifiers::NONE) { return Err("Esc closed the preview instead of leaving the editor".into()); }
    key(&mut r,K::Char('x'),KeyModifiers::NONE);
    wait_stage(&mut r,Stage::Expansion)?;
    key(&mut r,K::Right,KeyModifiers::NONE);
    if !body(&r)?.contains("Signed displacement / scale = +2/2 = +1") {
        return Err("Expansion recovery was not displayed".into());
    }
    println!("CHAPTER8_PREVIEW_VERIFIED: 19 live stages, custom pair and exact expansion readback.");
    Ok(())
}

fn interactive() -> io::Result<()> {
    let mut out=io::stdout();
    terminal::enable_raw_mode()?;
    struct Restore;
    impl Drop for Restore {
        fn drop(&mut self) {
            let _=terminal::disable_raw_mode();
            let _=execute!(io::stdout(),ResetColor,Show,LeaveAlternateScreen);
        }
    }
    let _restore=Restore;
    execute!(out,EnterAlternateScreen,Hide)?;
    let mut route=Route::new();
    route.ensure_started();
    let mut dirty=true;
    loop {
        dirty |= route.poll();
        if dirty {
            let (w,h)=terminal::size()?;
            queue!(out,SetBackgroundColor(BASE),Clear(ClearType::All))?;
            if w>=85 && h>=21 { chapter8::paint(&route,&mut out,w,h)?; }
            else { line(&mut out,0,0,w,"Resize the terminal to at least 85 x 21.",INK,BASE)?; }
            out.flush()?;
            dirty=false;
        }
        if event::poll(Duration::from_millis(50))? {
            match event::read()? {
                Event::Key(e) if e.kind != KeyEventKind::Release => {
                    if !key(&mut route,e.code,e.modifiers) { break; }
                    dirty=true;
                }
                Event::Resize(_,_) => dirty=true,
                _ => {}
            }
        }
    }
    Ok(())
}

fn main() -> Result<(),Box<dyn std::error::Error>> {
    match std::env::args().nth(1).as_deref() {
        None => interactive()?,
        Some("--verify") => verify()?,
        Some("--help" | "-h") => println!("proof_view_chapter8 [--verify]\nWindows terminal preview. R runs the five main checks; B enters the side branch."),
        Some(_) => return Err("unknown option (use --help)".into()),
    }
    Ok(())
}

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

const INK: Color = Color::Rgb { r: 234, g: 235, b: 250 };

const DIM: Color = Color::Rgb { r: 154, g: 158, b: 187 };

const CYAN: Color = Color::Rgb { r: 100, g: 245, b: 226 };

const VIOLET: Color = Color::Rgb { r: 192, g: 156, b: 255 };

const GOLD: Color = Color::Rgb { r: 255, g: 199, b: 114 };

const GREEN: Color = Color::Rgb { r: 140, g: 245, b: 168 };

const BASE: Color = Color::Rgb { r: 14, g: 14, b: 26 };

const ACTIVE: Color = Color::Rgb { r: 48, g: 58, b: 93 };

const TOP: Color = Color::Rgb { r: 39, g: 30, b: 69 };

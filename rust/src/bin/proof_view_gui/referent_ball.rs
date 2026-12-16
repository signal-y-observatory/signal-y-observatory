//! Empty referent balls are drafts, not Lean verdicts.
use std::{fs, io, path::{Path, PathBuf}, time::{SystemTime, UNIX_EPOCH}};

#[derive(Default)]
pub(super) struct Ball {
    pub(super) visible: bool,
    pub(super) input: String,
    pub(super) stated: Option<Stated>,
    pub(super) status: String,
    pub(super) move_input: String,
    pub(super) submitted: Option<[i32;4]>,
    pub(super) pending: Option<std::sync::mpsc::Receiver<io::Result<bool>>>,
}

pub(super) struct Stated {
    pub(super) referent: String,
    pub(super) id: String,
    folder: PathBuf,
}

impl Ball {
    pub(super) fn start(&mut self) {
        *self = Self { visible: true, ..Self::default() };
    }

    pub(super) fn state_in(&mut self, root: &Path) -> io::Result<()> {
        if self.stated.is_some() {
            return Err(io::Error::other("This referent is pinned; start a new ball to change it."));
        }
        let referent = self.input.trim();
        if referent.is_empty() || referent.len() > 480 || referent.chars().any(char::is_control) {
            return Err(io::Error::other("State a referent first (one line, up to 480 bytes)."));
        }
        let id = format!("ball-{}-{}", SystemTime::now().duration_since(UNIX_EPOCH)
            .map_err(io::Error::other)?.as_nanos(), std::process::id());
        fs::create_dir_all(root)?;
        let folder = root.join(&id);
        fs::create_dir(&folder)?;
        // The user's words are a text record, not interpolated into executable Lean.
        fs::write(folder.join("referent.txt"), format!("{referent}\n"))?;
        fs::write(folder.join("proof.lean"), "-- Add the statement and proof here. This file has not been checked.\n")?;
        self.stated = Some(Stated {referent:referent.to_owned(), id, folder});
        self.status = "Stated locally. No Lean verdict; nothing admitted.".into();
        Ok(())
    }

    pub(super) fn folders() -> io::Result<PathBuf> {
        std::env::var_os("LOCALAPPDATA").map(PathBuf::from)
            .map(|p| p.join("Signal Y").join("Discrete Referent Balls"))
            .ok_or_else(|| io::Error::other("Windows local data folder unavailable"))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn empty_ball_has_no_referent_or_receipt() {
        let base = std::env::temp_dir().join(format!("signal-y-empty-test-{}",
            SystemTime::now().duration_since(UNIX_EPOCH).unwrap().as_nanos()));
        let mut b = Ball::default();
        b.start();
        assert!(b.visible);
        assert!(b.stated.is_none());
        assert!(b.state_in(&base).is_err());
        assert!(!base.exists());
        b.input = "two ternary addresses with the same reading".to_owned();
        b.state_in(&base).unwrap();
        let s = b.stated.as_ref().unwrap();
        let folder = base.join(&s.id);
        assert_eq!(fs::read_to_string(folder.join("referent.txt")).unwrap(), format!("{}\n", s.referent));
        assert!(fs::read_to_string(folder.join("proof.lean")).unwrap().contains("has not been checked"));
        assert!(!folder.join("verdict.tsv").exists());
        assert!(b.state_in(&base).is_err());
        b.start();
        assert!(b.stated.is_none());
        assert!(folder.join("referent.txt").is_file());
        fs::remove_dir_all(base).unwrap();
    }
}

impl Ball {
    pub(super) fn mark_move_edited(&mut self) {
        self.submitted = None;
        self.status = "Edited input. Not checked.\nEnter runs a new Lean check.".into();
    }

    pub(super) fn check(&mut self) -> io::Result<()> {
        if self.pending.is_some() {
            return Err(io::Error::other("This Lean check is already running."));
        }
        let stated = self.stated.as_ref().ok_or_else(|| io::Error::other("State the referent first."))?;
        self.submitted = None;
        let [a,b,r,s] = parse_move(&self.move_input)?;
        let folder = &stated.folder;
        let stamp = SystemTime::now().duration_since(UNIX_EPOCH).map_err(io::Error::other)?.as_nanos();
        let run = folder.join(format!("check-{stamp}"));
        fs::create_dir(&run)?;
        fs::write(run.join("referent.txt"),format!("{}\n",stated.referent))?;
        let lean = installed_lean()?;
        let (send, receive) = std::sync::mpsc::channel();
        std::thread::Builder::new().name("discrete-ball-lean".into()).spawn(move || {
            let result = check_move(&lean,&run,[a,b,r,s]);
            let _ = send.send(result);
        })?;
        self.submitted = Some([a,b,r,s]);
        self.pending = Some(receive);
        self.status = format!("Orbiting now: A={a}, B={b}, r={r}, shift={s}");
        Ok(())
    }
    pub(super) fn poll(&mut self) {
        use std::sync::mpsc::TryRecvError;
        let Some(rx) = self.pending.as_ref() else {return};
        self.status = match rx.try_recv() {
            Ok(Ok(true)) => "Lean checked this move.\nBoth equations hold.\nMembership: not checked.\nResidue: not checked.".into(),
            Ok(Ok(false)) => "Lean rejected this claim.\nB - A does not equal claimed r.\nNo gate closed.".into(),
            Ok(Err(e)) => format!("Check unavailable: {e}"),
            Err(TryRecvError::Disconnected) => "Lean check ended without a result.".into(),
            Err(TryRecvError::Empty) => return,
        };
        self.pending = None;
    }
}

fn parse_move(input: &str) -> io::Result<[i32; 4]> {
    let error = || io::Error::other("Enter four whole numbers: A B r shift (32-bit signed integers).");
    let mut words = input.split_ascii_whitespace();
    let mut values = [0; 4];
    for v in &mut values {
        *v = words.next().ok_or_else(error)?.parse().map_err(|_|error())?;
    }
    if words.next().is_some() {return Err(error());}
    Ok(values)
}

fn installed_lean() -> io::Result<PathBuf> {
    let home = std::env::var_os("ELAN_HOME").map(PathBuf::from)
        .or_else(||std::env::var_os("USERPROFILE").map(|p|PathBuf::from(p).join(".elan")))
        .ok_or_else(||io::Error::other("Cannot find the installed Lean toolchain."))?;
    let lean = home.join("toolchains").join("leanprover--lean4---v4.36.0").join("bin").join("lean.exe");
    if !lean.is_file() {return Err(io::Error::other("Install the project's Lean 4.36.0 toolchain."));}
    Ok(lean)
}

fn check_move(lean: &Path, run: &Path, [a,b,r,s]: [i32;4]) -> io::Result<bool> {
    let name = "DiscreteBallMove.lean";
    fs::write(run.join(name), format!(
        "set_option maxHeartbeats 100000\ntheorem discreteBallMove : (({b} : Int) - ({a} : Int) = ({r} : Int)) ∧ ((({b} : Int) + ({s} : Int)) - (({a} : Int) + ({s} : Int)) = ({r} : Int)) := by decide\n"
    ))?;
    let out = std::process::Command::new(lean)
        .current_dir(run).env_remove("LEAN_PATH").args(["--trust=0", name]).output()?;
    fs::write(run.join("stdout.txt"),&out.stdout)?;
    fs::write(run.join("stderr.txt"),&out.stderr)?;
    let passed = out.status.success();
    let reported = String::from_utf8_lossy(&out.stdout).contains("decide") && i64::from(b)-i64::from(a)!=i64::from(r);
    if !passed && !reported {return Err(io::Error::other("Lean did not finish the expected check; see the local log."));}
    fs::write(run.join("result.txt"),if passed {"checked-affine-only\n"} else {"rejected\n"})?;
    Ok(passed)
}

#[cfg(test)]
#[test]
#[ignore = "requires the pinned local Windows Lean toolchain"]
fn referent_ball_live_lean_distinguishes_good_bad_and_missing() {
    assert!(installed_lean().is_ok());
    let root = std::env::temp_dir().join(format!("signal-y-move-test-{}",SystemTime::now().duration_since(UNIX_EPOCH).unwrap().as_nanos()));
    fs::create_dir(&root).unwrap();
    let mut ball = Ball::default();
    assert!(ball.check().is_err());
    ball.input = "Move a pinned integer pair".into();
    ball.state_in(&root).unwrap();
    assert!(ball.check().is_err());
    assert!(parse_move("0 2 2 3 import Lean").is_err());
    for (input, expected) in [("-1 1 2 -4","Lean checked"),("-1 1 3 -4","Lean rejected")] {
        ball.move_input=input.into();
        ball.check().unwrap();
        assert!(ball.check().is_err());
        let deadline = std::time::Instant::now()+std::time::Duration::from_secs(90);
        while ball.pending.is_some() && std::time::Instant::now()<deadline {
            ball.poll();
            std::thread::sleep(std::time::Duration::from_millis(20));
        }
        assert!(ball.status.starts_with(expected),"{}",ball.status);
    }
    fs::remove_dir_all(root).unwrap();
}

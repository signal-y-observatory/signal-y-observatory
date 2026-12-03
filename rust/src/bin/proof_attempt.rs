use signal_y_rust::{Carrier,Relation,CompressedLockedState,AffineFrame};
use std::{collections::BTreeSet,fs,path::PathBuf,process::Command};
fn main()->Result<(),Box<dyn std::error::Error>>{
 let base=PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("proof-container");
 let source=Carrier::new(3,BTreeSet::from([vec![0,0,1],vec![1,0,2]])).unwrap();
 let target=AffineFrame::from_carrier(&Carrier::new(1,BTreeSet::from([vec![0],vec![1]])).unwrap());
 let r=Relation::from([(1,2)]);
 let s=CompressedLockedState::new(r.clone(),r.clone(),source).unwrap();
 if !s.backward_aligned(&target).unwrap(){return Err("backward gate rejected".into())}
 let t=s.advance(2).unwrap().advance(1).unwrap();
 if !t.anchored(&target)||t.relation()!=&r{return Err("movement gate rejected".into())}
 let dir=base.join("generated");fs::create_dir_all(&dir)?;
 fs::write(dir.join("locked-repeat.checkpoint"),t.checkpoint())?;
 let lean=r#"import SignalY.ThreeLatticeSequence
open SignalY.Recovery SignalY.RecursiveAffine SignalY.ThreeLatticeSequence
theorem generated_locked_repeat {A B : Type} {root : Tracework.Rel A B}
 (s : LockedState A B root (1+(1+1))) (q : Word 1 -> Prop)
 (hq : Closed q)
 (h : forall w, s.carrier w -> q (truncate 1 1 (truncate 2 1 w))) :
 (advance (n:=1) (k:=1) (advance (n:=2) (k:=1) s)).relation = root /\
 (forall p, (advance (n:=1) (k:=1) (advance (n:=2) (k:=1) s)).carrier p -> q p) := by
 exact affine_locked_repeat s q hq h
#print axioms generated_locked_repeat
"#;
 let f=dir.join("locked-repeat.lean");fs::write(&f,lean)?;
 let exe=std::env::current_exe()?.with_file_name("proof_container.exe");
 let out=Command::new(&exe).arg("intake").arg(f).arg("native-kernel-generated").output()?;
 if !out.status.success(){return Err("intake failed".into())}
 let line=String::from_utf8(out.stdout)?;let id=line.split_whitespace().next().ok_or("missing id")?;
 println!("generated intake={id}");
 let status=Command::new(exe).args(["check",id,"--trusted-local"]).status()?;
 if !status.success(){return Err("Lean rejected generated attempt".into())}Ok(())
}

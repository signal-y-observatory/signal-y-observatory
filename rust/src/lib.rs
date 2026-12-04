use std::{collections::BTreeSet, sync::Arc};
pub type Word = Vec<u8>;
pub type Relation = BTreeSet<(u64,u64)>;
#[derive(Debug, PartialEq, Eq)]
pub enum Error { InvalidWord, InvalidWidth, InvalidRelation, Budget }
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Carrier { width: usize, words: BTreeSet<Word> }
impl Carrier {
 pub fn new(width:usize, words: BTreeSet<Word>) -> Result<Self,Error> {
  if words.iter().any(|w| w.len()!=width || w.iter().any(|d| *d>2)) { return Err(Error::InvalidWord); }
  Ok(Self{width,words})
 }
 pub fn words(&self)->&BTreeSet<Word>{&self.words}
 pub fn hull(&self, budget:usize)->Result<Self,Error>{
  let mut words=self.words.clone();
  if words.len()>budget{return Err(Error::Budget)}
  loop {
   let old:Vec<_>=words.iter().cloned().collect();
   for a in &old { for b in &old {
    words.insert(a.iter().zip(b).map(|(x,y)|(2*x+3-y)%3).collect());
    if words.len()>budget{return Err(Error::Budget)}
   }}
   if old.len()==words.len(){return Self::new(self.width,words)}
  }
 }
 pub fn hull_basis(&self,budget:usize)->Result<Self,Error>{
  let Some(origin)=self.words.first() else{return Self::new(self.width,BTreeSet::new())};
  let mut basis:Vec<(usize,Word)>=Vec::new();
  for w in &self.words {
   let mut v:Word=w.iter().zip(origin).map(|(x,y)|(x+3-y)%3).collect();
   for (p,b) in &basis {let c=v[*p]; for (x,y) in v.iter_mut().zip(b){*x=(*x+6-c*y)%3;}}
   if let Some(p)=v.iter().position(|x|*x!=0){
    let c=v[p]; for x in &mut v{*x=(*x*c)%3;}
    basis.push((p,v));
   }
  }
  let mut words=BTreeSet::from([origin.clone()]);
  if budget==0{return Err(Error::Budget)}
  for (_,b) in basis{
   if words.len()>budget/3{return Err(Error::Budget)}
   let old:Vec<_>=words.iter().cloned().collect();
   for w in old {for c in 1..=2{words.insert(w.iter().zip(&b).map(|(x,y)|(x+c*y)%3).collect());}}
  }
  Self::new(self.width,words)
 }
 pub fn project(&self,n:usize)->Result<Self,Error>{
  if n>self.width{return Err(Error::InvalidWidth)}
  Self::new(n,self.words.iter().map(|w|w[..n].to_vec()).collect())
 }
}
#[derive(Clone,Debug)]
pub struct LockedState { root:Arc<Relation>, carrier:Carrier }
impl LockedState {
 pub fn new(root:Relation, relation:Relation, carrier:Carrier)->Result<Self,Error>{
  if root!=relation{return Err(Error::InvalidRelation)}
  Ok(Self{root:Arc::new(root),carrier})
 }
 pub fn relation(&self)->&Relation{&self.root}
 pub fn carrier(&self)->&Carrier{&self.carrier}
 pub fn advance(&self,n:usize,budget:usize)->Result<Self,Error>{
  if n>self.carrier.width{return Err(Error::InvalidWidth)}
  let affine=self.carrier.hull_basis(budget)?;
  let exact=affine.project(n)?;
  // Little-endian ternary digits represent residues without integer overflow.
  let residue=Carrier::new(n,affine.words.iter().map(|w|w.iter().take(n).copied().collect()).collect())?;
  debug_assert_eq!(exact,residue);
  Ok(Self{root:Arc::clone(&self.root),carrier:residue})
 }
}
#[cfg(test)]
mod tests {
 use super::*;
 #[test] fn exhaustive_width_two(){
  let universe:Vec<Word>=(0..9).map(|i|vec![i%3,i/3]).collect();
  for mask in 0..512 {
   let c=Carrier::new(2,universe.iter().enumerate().filter(|(i,_)|mask&(1<<i)!=0).map(|(_,w)|w.clone()).collect()).unwrap();
   assert_eq!(c.hull(9),c.hull_basis(9)); let r=Relation::from([(1,2)]);
   let s=LockedState::new(r.clone(),r.clone(),c.clone()).unwrap();
   for n in 0..=2 {
    let t=s.advance(n,9).unwrap();
    assert_eq!(t.relation(),&r);
    assert_eq!(t.carrier(),&c.project(n).unwrap().hull(9).unwrap());
    assert_eq!(t.advance(0,9).unwrap().carrier(),s.advance(0,9).unwrap().carrier());
   }
  }
 }
 #[test] fn invalid(){
  assert_eq!(Carrier::new(1,BTreeSet::from([vec![3]])),Err(Error::InvalidWord));
  let c=Carrier::new(0,BTreeSet::new()).unwrap();
  assert!(matches!(LockedState::new(Relation::new(),Relation::from([(1,2)]),c),Err(Error::InvalidRelation)));
 }
}

/// Lossless affine-hull representation. Original generators remain separate.
#[derive(Clone,Debug,PartialEq,Eq)]
pub struct AffineFrame { width:usize, origin:Option<Word>, basis:Vec<(usize,Word)> }
impl AffineFrame {
 pub fn from_carrier(c:&Carrier)->Self{
  let origin=c.words.first().cloned();
  let mut basis:Vec<(usize,Word)>=Vec::new();
  if let Some(o)=&origin {for w in &c.words {
   let mut v:Word=w.iter().zip(o).map(|(x,y)|(x+3-y)%3).collect();
   for (p,b) in &basis {let a=v[*p];for(x,y)in v.iter_mut().zip(b){*x=(*x+6-a*y)%3;}}
   if let Some(p)=v.iter().position(|x|*x!=0){let a=v[p];for x in &mut v{*x=(*x*a)%3;}basis.push((p,v));}
  }}
  Self{width:c.width,origin,basis}
 }
 pub fn rank(&self)->usize{self.basis.len()}
 pub fn project(&self,n:usize)->Result<Self,Error>{
  if n>self.width{return Err(Error::InvalidWidth)}
  let mut generators=BTreeSet::new();
  if let Some(o)=&self.origin{
   generators.insert(o[..n].to_vec());
   for (_,b) in &self.basis{generators.insert(o.iter().zip(b).take(n).map(|(x,y)|(x+y)%3).collect());}
  }
  Ok(Self::from_carrier(&Carrier::new(n,generators)?))
 }
 pub fn contains(&self,w:&Word)->bool{
  if w.len()!=self.width||w.iter().any(|x|*x>2){return false}
  let Some(o)=&self.origin else{return false};
  let mut v:Word=w.iter().zip(o).map(|(x,y)|(x+3-y)%3).collect();
  for(p,b)in &self.basis{let a=v[*p];for(x,y)in v.iter_mut().zip(b){*x=(*x+6-a*y)%3;}}
  v.iter().all(|x|*x==0)
 }
}
/// Fixed-width base-three packing, five trits per byte.
pub fn pack_word(w:&Word)->Result<Vec<u8>,Error>{
 if w.iter().any(|x|*x>2){return Err(Error::InvalidWord)}
 Ok(w.chunks(5).map(|c|c.iter().rev().fold(0u8,|a,d|3*a+d)).collect())
}
pub fn unpack_word(n:usize,p:&[u8])->Result<Word,Error>{
 if p.len()!=n.div_ceil(5){return Err(Error::InvalidWidth)}
 let mut w=Vec::with_capacity(n);
 for &b in p {let mut r=b;for _ in 0..5.min(n-w.len()){w.push(r%3);r/=3;}if r!=0{return Err(Error::InvalidWord)}}
 Ok(w)
}
#[cfg(test)]
mod compression_tests{
 use super::*;
 #[test]fn frame_and_recovery(){
 let u:Vec<Word>=(0..9).map(|i|vec![i%3,i/3]).collect();
 for mask in 0..512{
 let c=Carrier::new(2,u.iter().enumerate().filter(|(i,_)|mask&(1<<i)!=0).map(|(_,w)|w.clone()).collect()).unwrap();
 let f=AffineFrame::from_carrier(&c);
 let h=c.hull(9).unwrap();
 for w in &u{assert_eq!(f.contains(w),h.words.contains(w));}
 for n in 0..=2{let p=f.project(n).unwrap();let q=h.project(n).unwrap();for w in &u{let x=w[..n].to_vec();assert_eq!(p.contains(&x),q.words.contains(&x));}}
 }
 for n in 0..100{let w:Word=(0..n).map(|i|(i%3)as u8).collect();assert_eq!(unpack_word(n,&pack_word(&w).unwrap()).unwrap(),w);}
 assert!(unpack_word(1,&[3]).is_err());
 }
 #[test]fn large_frame(){
 let n=64;let mut s=BTreeSet::from([vec![0;n]]);
 for i in 0..n{let mut w=vec![0;n];w[i]=1;s.insert(w);}
 let f=AffineFrame::from_carrier(&Carrier::new(n,s).unwrap());
 assert_eq!(f.rank(),64);assert!(f.contains(&vec![2;n]));assert_eq!(f.project(32).unwrap().rank(),32);
 }
}
/// Persistent in-memory ancestry; original generators are retained at the root.
#[derive(Clone,Debug)]
pub struct CompressedLockedState {
 root:Arc<Relation>, generators:Arc<Carrier>, frame:AffineFrame,
 parent:Option<Arc<CompressedLockedState>>,
}
impl CompressedLockedState {
 pub fn new(root:Relation,relation:Relation,carrier:Carrier)->Result<Self,Error>{
  if root!=relation{return Err(Error::InvalidRelation)}
  let frame=AffineFrame::from_carrier(&carrier);
  Ok(Self{root:Arc::new(root),generators:Arc::new(carrier),frame,parent:None})
 }
 pub fn relation(&self)->&Relation{&self.root}
 pub fn frame(&self)->&AffineFrame{&self.frame}
 pub fn original(&self)->&Carrier{&self.generators}
 pub fn parent(&self)->Option<&Self>{self.parent.as_deref()}
 pub fn advance(&self,n:usize)->Result<Self,Error>{
  let exact=self.frame.project(n)?; let frame=self.frame.residue_project(n)?; if !exact.equivalent(&frame){return Err(Error::InvalidWord)}
  Ok(Self{root:Arc::clone(&self.root),generators:Arc::clone(&self.generators),frame,parent:Some(Arc::new(self.clone()))})
 }
 pub fn anchored(&self,target:&AffineFrame)->bool{
  if target.width!=self.frame.width{return false}
  let Some(o)=&self.frame.origin else{return true};
  target.contains(o)&&self.frame.basis.iter().all(|(_,b)|target.contains(&o.iter().zip(b).map(|(x,y)|(x+y)%3).collect()))
 }
}
#[cfg(test)]
mod locked_compressed_tests{
 use super::*;
 #[test]fn repeat_and_ancestry(){
 let n=64;let mut words=BTreeSet::from([vec![0;n]]);
 for i in 0..n{let mut w=vec![0;n];w[i]=1;words.insert(w);}
 let c=Carrier::new(n,words).unwrap();let r=Relation::from([(1,2)]);
 let s=CompressedLockedState::new(r.clone(),r.clone(),c.clone()).unwrap();
 let t=s.advance(48).unwrap().advance(32).unwrap();
 assert_eq!(t.relation(),&r);assert_eq!(t.original(),&c);
 assert_eq!(t.parent().unwrap().parent().unwrap().frame().rank(),64);
 assert_eq!(t.frame().rank(),32);
 assert!(t.anchored(s.advance(32).unwrap().frame()));
 assert!(s.advance(65).is_err());
 let q=AffineFrame::from_carrier(&Carrier::new(32,BTreeSet::from([vec![0;32]])).unwrap());
 assert!(!t.anchored(&q));
 }
}
/// Replayable checkpoint format; bounded parsing, no external dependencies.
impl CompressedLockedState {
 pub fn checkpoint(&self)->String{
  use std::fmt::Write;
  let mut out=String::from("SY1\n");
  writeln!(out,"{} {} {}",self.generators.width,self.root.len(),self.generators.words.len()).unwrap();
  for (a,b) in self.root.iter(){writeln!(out,"{a} {b}").unwrap();}
  for w in &self.generators.words{writeln!(out,"{}",w.iter().map(|d|char::from(b'0'+d)).collect::<String>()).unwrap();}
  let mut steps=Vec::new();let mut cur=self;
  while let Some(p)=cur.parent(){steps.push(cur.frame.width);cur=p;}
  writeln!(out,"{}",steps.len()).unwrap();
  for n in steps.iter().rev(){writeln!(out,"{n}").unwrap();}
  out
 }
 pub fn replay_checkpoint(input:&str)->Result<Self,Error>{
  if input.len()>16_000_000{return Err(Error::Budget)}
  let mut l=input.lines();
  if l.next()!=Some("SY1"){return Err(Error::InvalidWord)}
  let header:Vec<usize>=l.next().ok_or(Error::InvalidWord)?.split_whitespace().map(|x|x.parse().map_err(|_|Error::InvalidWord)).collect::<Result<_,_>>()?;
  if header.len()!=3{return Err(Error::InvalidWord)}
  let(n,r,g)=(header[0],header[1],header[2]);
  if n>4096||r>100000||g>100000||n.saturating_mul(g)>8_000_000{return Err(Error::Budget)}
  let mut root=Relation::new();
  for _ in 0..r{
   let pair:Vec<u64>=l.next().ok_or(Error::InvalidWord)?.split_whitespace().map(|x|x.parse().map_err(|_|Error::InvalidWord)).collect::<Result<_,_>>()?;
   if pair.len()!=2||!root.insert((pair[0],pair[1])){return Err(Error::InvalidRelation)}
  }
  let mut words=BTreeSet::new();
  for _ in 0..g{
   let w=l.next().ok_or(Error::InvalidWord)?.bytes().map(|d|if (b'0'..=b'2').contains(&d){Ok(d-b'0')}else{Err(Error::InvalidWord)}).collect::<Result<Word,_>>()?;
   if !words.insert(w){return Err(Error::InvalidWord)}
  }
  let mut s=Self::new(root.clone(),root,Carrier::new(n,words)?)?;
  let steps:usize=l.next().ok_or(Error::InvalidWord)?.parse().map_err(|_|Error::InvalidWord)?;
  if steps>256{return Err(Error::Budget)}
  for _ in 0..steps{let n=l.next().ok_or(Error::InvalidWord)?.parse().map_err(|_|Error::InvalidWord)?;s=s.advance(n)?;}
  if l.next().is_some(){return Err(Error::InvalidWord)}
  Ok(s)
 }
}
#[cfg(test)]
mod ledger_tests{
 use super::*;
 #[test]fn disk_replay(){
 let c=Carrier::new(3,BTreeSet::from([vec![0,1,2],vec![2,0,1]])).unwrap();
 let r=Relation::from([(1,2),(3,4)]);
 let s=CompressedLockedState::new(r.clone(),r,c).unwrap().advance(2).unwrap().advance(1).unwrap();
 let path=std::env::temp_dir().join(format!("signal-y-{}.checkpoint",std::process::id()));
 std::fs::write(&path,s.checkpoint()).unwrap();
 let t=CompressedLockedState::replay_checkpoint(&std::fs::read_to_string(&path).unwrap()).unwrap();
 std::fs::remove_file(path).unwrap();
 assert_eq!(s.checkpoint(),t.checkpoint());assert_eq!(s.frame(),t.frame());assert_eq!(s.original(),t.original());assert_eq!(s.relation(),t.relation());
 assert!(CompressedLockedState::replay_checkpoint(&s.checkpoint().replace("SY1","BAD")).is_err());
 assert!(CompressedLockedState::replay_checkpoint(&(s.checkpoint()+"extra\n")).is_err());
 }
}
impl AffineFrame {
 pub fn residue_project(&self,n:usize)->Result<Self,Error>{
  if n>self.width{return Err(Error::InvalidWidth)}
  let mut words=BTreeSet::new();
  let residue=|w:&Word|->Result<Word,Error>{
   let mut p=pack_word(w)?;
   p.truncate(n.div_ceil(5));
   if n%5!=0{if let Some(b)=p.last_mut(){*b%=3u8.pow((n%5)as u32);}}
   unpack_word(n,&p)
  };
  if let Some(o)=&self.origin{
   words.insert(residue(o)?);
   for (_,b) in &self.basis{
    let w=o.iter().zip(b).map(|(x,y)|(x+y)%3).collect();
    words.insert(residue(&w)?);
   }
  }
  Ok(Self::from_carrier(&Carrier::new(n,words)?))
 }
 pub fn equivalent(&self,other:&Self)->bool{
  if self.width!=other.width{return false}
  let included=|a:&Self,b:&Self|match &a.origin{
   None=>true,
   Some(o)=>b.contains(o)&&a.basis.iter().all(|(_,v)|b.contains(&o.iter().zip(v).map(|(x,y)|(x+y)%3).collect()))
  };
  included(self,other)&&included(other,self)
 }
}
#[cfg(test)]
mod residue_tests{
 use super::*;
 #[test]fn residue_alignment(){
  for width in 0..70{
   let mut words=BTreeSet::from([vec![2;width]]);
   for i in 0..width{let mut w=vec![2;width];w[i]=1;words.insert(w);}
   let f=AffineFrame::from_carrier(&Carrier::new(width,words).unwrap());
   for n in 0..=width{assert!(f.project(n).unwrap().equivalent(&f.residue_project(n).unwrap()));}
  }
 }
}

impl CompressedLockedState {
 /// Backward test against a closed affine target, before movement.
 pub fn backward_aligned(&self,target:&AffineFrame)->Result<bool,Error>{
  let n=target.width;if n>self.frame.width{return Err(Error::InvalidWidth)}
  let Some(o)=&self.frame.origin else{return Ok(true)};
  Ok(target.contains(&o[..n].to_vec())&&self.frame.basis.iter().all(|(_,b)|target.contains(&o.iter().zip(b).take(n).map(|(x,y)|(x+y)%3).collect())))
 }
}
#[cfg(test)]
mod backward_contract_tests{
 use super::*;
 #[test]fn backward_forward_equivalence(){
  let all=|n:usize| (0..3usize.pow(n as u32)).map(|mut i|{let mut w=Vec::new();for _ in 0..n{w.push((i%3)as u8);i/=3;}w}).collect::<Vec<Word>>();
  let w=all(2);let v=all(1);
  for mask in 0..512{
   let c=Carrier::new(2,w.iter().enumerate().filter(|(i,_)|mask&(1<<i)!=0).map(|(_,x)|x.clone()).collect()).unwrap();
   let r=Relation::from([(1,2)]);
   let s=CompressedLockedState::new(r.clone(),r.clone(),c).unwrap();
   for t in 0..8{
    let target=AffineFrame::from_carrier(&Carrier::new(1,v.iter().enumerate().filter(|(i,_)|t&(1<<i)!=0).map(|(_,x)|x.clone()).collect()).unwrap());
    let forward=s.advance(1).unwrap();
    assert_eq!(s.backward_aligned(&target).unwrap(),forward.anchored(&target));
    assert_eq!(forward.relation(),&r);
   }
  }
 }
}
#[derive(Clone)]
pub struct GuardedLockedState {
 state:CompressedLockedState,
 exact:Carrier,
}
impl GuardedLockedState {
 pub fn new(root:Relation,relation:Relation,exact:Carrier)->Result<Self,Error>{
  Ok(Self{state:CompressedLockedState::new(root,relation,exact.clone())?,exact})
 }
 pub fn accepts(&self,w:&Word)->bool{self.exact.words().contains(w)&&self.state.frame.contains(w)}
 pub fn advance(&self,n:usize)->Result<Self,Error>{
  Ok(Self{state:self.state.advance(n)?,exact:self.exact.project(n)?})
 }
 pub fn relation(&self)->&Relation{self.state.relation()}
}
#[cfg(test)]
mod guarded_tests{
 use super::*;
 #[test]fn square_guard_movement(){
  let word=|mut x:usize,n:usize|{let mut w=Vec::new();for _ in 0..n{w.push((x%3)as u8);x/=3;}w};
  let r=Relation::from([(1,2)]);
  let s=GuardedLockedState::new(r.clone(),r.clone(),Carrier::new(6,(0..512).map(|x|word(x,6)).collect()).unwrap()).unwrap();
  for x in 0..729{assert_eq!(s.accepts(&word(x,6)),x<512);}
  assert!(s.state.frame.contains(&word(540,6)));
  assert!(!s.accepts(&word(540,6)));
  let t=s.advance(5).unwrap().advance(4).unwrap();
  for x in 0..81{assert!(t.accepts(&word(x,4)));}
  assert_eq!(t.relation(),&r);
 }
}
impl GuardedLockedState {
 pub fn witnesses(&self,w:&Word)->Vec<Word>{
  if !self.accepts(w){return Vec::new()}
  self.state.generators.words().range(w.clone()..).take_while(|x|x.starts_with(w)).cloned().collect()
 }
}
#[cfg(test)]
mod witness_guard_tests{
 use super::*;
 #[test]fn exhaustive_witness_partition(){
  let word=|mut x:usize,n:usize|{let mut w=Vec::new();for _ in 0..n{w.push((x%3)as u8);x/=3;}w};
  let r=Relation::from([(1,2)]);
  let root=GuardedLockedState::new(r.clone(),r.clone(),Carrier::new(6,(0..512).map(|x|word(x,6)).collect()).unwrap()).unwrap();
  let mut s=root.clone();
  for n in (0..=6).rev(){
   s=s.advance(n).unwrap();
   let mut seen=BTreeSet::new();
   for x in 0..3usize.pow(n as u32){
    let p=word(x,n);let ws=s.witnesses(&p);
    assert_eq!(s.accepts(&p),!ws.is_empty());
    for w in ws{assert!(root.accepts(&w));assert!(w.starts_with(&p));assert!(seen.insert(w));}
   }
   assert_eq!(seen.len(),512);assert_eq!(s.relation(),&r);
  }
 }
}

#[derive(Clone,Debug,PartialEq,Eq)]
pub struct SignedRoles { origin:(i64,i64), step:u64, pair:(i64,i64) }
impl SignedRoles {
 pub fn new(a:i64,b:i64)->Self{Self{origin:(a,b),step:0,pair:(1,0)}}
 pub fn advance(&self)->Option<Self>{
  let (x,y)=self.pair;let (a,b)=self.origin;
  let u=x.checked_mul(a)?.checked_add(y.checked_mul(b)?)?;
  let v=x.checked_mul(b)?.checked_add(y.checked_mul(a)?)?;
  let s=Self{origin:self.origin,step:self.step.checked_add(1)?,pair:(u,v)};
  s.values()?;Some(s)
 }
 pub fn values(&self)->Option<[i64;3]>{
  let (x,y)=self.pair;Some([x.checked_add(y)?,x.checked_sub(y)?,y.checked_mul(2)?])
 }
 pub fn words(&self)->Option<[Word;3]>{
  fn encode(z:i64)->Word{
   let mut n=if z<0 {z.unsigned_abs().wrapping_mul(2).wrapping_sub(1)} else {(z as u64)*2};
   let mut w=Vec::new();while n>0{w.push((n%3)as u8);n/=3;}w
  }
  let mut w=self.values()?.map(encode);
  let n=w.iter().map(Vec::len).max().unwrap_or(0);
  for x in &mut w{x.resize(n,0);}Some(w)
 }
 pub fn guarded(&self)->Option<GuardedLockedState>{
  let w=self.words()?;let n=w[0].len();
  let r:Relation=self.values()?.iter().enumerate().map(|(i,z)|(i as u64,*z as u64)).collect();
  GuardedLockedState::new(r.clone(),r,Carrier::new(n,w.into()).ok()?).ok()
 }
}
#[cfg(test)]
mod signed_role_tests{
 use super::*;
 #[test]fn movement(){
  for a in -4i64..=4{for b in -4i64..=4{
   let mut s=SignedRoles::new(a,b);
   for k in 0..=8{
    let v=s.values().unwrap();assert_eq!(v,[(a+b).pow(k),(a-b).pow(k),(a+b).pow(k)-(a-b).pow(k)]);
    let w=s.words().unwrap();let g=s.guarded().unwrap();
    for x in &w{assert!(g.accepts(x));}
    let p=g.advance(0).unwrap();assert_eq!(p.relation().len(),3);
    assert_eq!(s.origin,(a,b));s=s.advance().unwrap();
   }
  }}
  assert!(SignedRoles::new(i64::MAX,i64::MAX).advance().is_none());
 }
}


impl SignedRoles {
 pub fn role_witnesses(&self,p:&Word)->Option<Vec<(u64,i64)>>{
  let w=self.words()?;let v=self.values()?;
  Some((0..3).filter(|&i|w[i].starts_with(p)).map(|i|(i as u64,v[i])).collect())
 }
 pub fn referent(&self)->(i64,i64){self.origin}
 pub fn repetition(&self)->u64{self.step}
}
#[cfg(test)]
mod signed_binding_tests{
 use super::*;
 #[test]fn roles_survive_collisions(){
  let mut s=SignedRoles::new(6,1);
  for j in 0..8{
   let g=s.guarded().unwrap();let w=s.words().unwrap();let v=s.values().unwrap();
   assert_eq!(s.referent(),(6,1));assert_eq!(s.repetition(),j);
   for n in 0..=w[0].len(){
    let t=g.advance(n).unwrap();
    for i in 0..3{
     let p=w[i][..n].to_vec();
     assert!(t.accepts(&p));
     assert!(s.role_witnesses(&p).unwrap().contains(&(i as u64,v[i])));
     assert!(t.relation().contains(&(i as u64,v[i] as u64)));
    }
   }
   assert_eq!(s.role_witnesses(&vec![]).unwrap().len(),3);
   s=s.advance().unwrap();
  }
 }
}
#[derive(Clone)]
pub struct SignedHistory { state:SignedRoles, parent:Option<Arc<SignedHistory>> }
impl SignedHistory {
 pub fn new(a:i64,b:i64)->Self{Self{state:SignedRoles::new(a,b),parent:None}}
 pub fn advance(&self)->Option<Self>{Some(Self{state:self.state.advance()?,parent:Some(Arc::new(self.clone()))})}
 pub fn state(&self)->&SignedRoles{&self.state}
 pub fn recover(&self,j:u64)->Option<&SignedRoles>{
  let mut p=self;loop{if p.state.repetition()==j{return Some(&p.state)}
   p=p.parent.as_deref()?;}
 }
 pub fn checkpoint(&self)->String{
  let (a,b)=self.state.referent();format!("SYS1 {} {} {}",a,b,self.state.repetition())
 }
 pub fn replay(s:&str,budget:u64)->Option<Self>{
  let mut p=s.split_whitespace();if p.next()? != "SYS1"{return None}
  let a=p.next()?.parse().ok()?;let b=p.next()?.parse().ok()?;
  let j:u64=p.next()?.parse().ok()?;if j>budget||p.next().is_some(){return None}
  let mut h=Self::new(a,b);for _ in 0..j{h=h.advance()?;}Some(h)
 }
}
#[cfg(test)]
mod signed_history_tests{
 use super::*;
 #[test]fn recover_and_replay(){
  let mut h=SignedHistory::new(-3,2);
  for _ in 0..12{h=h.advance().unwrap();}
  let r=SignedHistory::replay(&h.checkpoint(),12).unwrap();
  for j in 0..=12{assert_eq!(h.recover(j),r.recover(j));}
  assert!(r.recover(13).is_none());
  assert!(SignedHistory::replay(&h.checkpoint(),11).is_none());
  assert!(SignedHistory::replay("SYS1 1 2 3 extra",12).is_none());
  assert!(SignedHistory::replay("SYS1 9223372036854775807 1 2",12).is_none());
 }
}

impl SignedHistory {
    /// Replay the Lean primary-role recurrence without allocating ancestry.
    pub fn replay_roles_checkpoint(s: &str, budget: u64) -> Option<[i64; 3]> {
        let mut fields = s.split_whitespace();
        if fields.next()? != "SYS1" { return None; }
        let a: i64 = fields.next()?.parse().ok()?;
        let b: i64 = fields.next()?.parse().ok()?;
        let j: u64 = fields.next()?.parse().ok()?;
        if j > budget || fields.next().is_some() { return None; }
        let (mut p, mut q) = (1i64, 1i64);
        if j > 0 {
            let plus = a.checked_add(b)?;
            let minus = a.checked_sub(b)?;
            for _ in 0..j {
                p = p.checked_mul(plus)?;
                q = q.checked_mul(minus)?;
                p.checked_sub(q)?;
            }
        }
        Some([p, q, p.checked_sub(q)?])
    }
}
#[cfg(test)]
mod checkpoint_contract_tests {
    use super::*;
    #[test]
    fn lean_recurrence_checkpoint_equivalence() {
        for a in -4i64..=4 {
            for b in -4i64..=4 {
                for j in 0..=8 {
                    let s = format!("SYS1 {} {} {}", a,b,j);
                    let expected = [(a+b).pow(j), (a-b).pow(j),
                        (a+b).pow(j)-(a-b).pow(j)];
                    assert_eq!(SignedHistory::replay_roles_checkpoint(&s,8),Some(expected));
                    assert_eq!(SignedHistory::replay(&s,8).unwrap().state().values(),Some(expected));
                }
            }
        }
        assert_eq!(SignedHistory::replay_roles_checkpoint("SYS1 1 2 9",8),None);
        assert_eq!(SignedHistory::replay_roles_checkpoint("SYS1 1 2 1 extra",8),None);
        assert_eq!(SignedHistory::replay_roles_checkpoint("SYS1 9223372036854775807 1 2",8),None);
        assert_eq!(SignedHistory::replay_roles_checkpoint("SYS1 9223372036854775807 1 0",8),Some([1,1,0]));
    }
}

/// Locked product endpoints. Distinct indices remain distinct even at equal products.
pub fn locked_product_endpoints(a:u64, fa:i64, ga:i64, b:u64, fb:i64, gb:i64)
 -> Option<(GuardedLockedState, bool)> {
    let p=fa.checked_mul(ga)?;
    let q=fb.checked_mul(gb)?;
    if a==b && (fa!=fb || ga!=gb) {return None}
    fn word(z:i64)->Word {
        let mut n=if z<0 {z.unsigned_abs().wrapping_mul(2).wrapping_sub(1)} else {(z as u64)*2};
        let mut w=Vec::new();
        while n>0 {w.push((n%3) as u8);n/=3;}
        w
    }
    let (mut x,mut y)=(word(p),word(q));
    let n=x.len().max(y.len());x.resize(n,0);y.resize(n,0);
    let r=Relation::from([(a,p as u64),(b,q as u64)]);
    let state=GuardedLockedState::new(r.clone(),r,Carrier::new(n,[x,y].into_iter().collect()).ok()?).ok()?;
    Some((state,p==q))
}
pub fn product_delta(f0:i64,g0:i64,fn_:i64,gn:i64)->Option<i64>{
    fn_.checked_mul(gn)?.checked_sub(f0.checked_mul(g0)?)
}
#[cfg(test)]
mod product_transport_tests {
    use super::*;
    #[test]
    fn locked_product_movement(){
        for a in -3i64..=3 {for b in -3i64..=3 {
            for c in -3i64..=3 {for d in -3i64..=3 {
                let (s,e)=locked_product_endpoints(0,a,b,1,c,d).unwrap();
                assert_eq!(e,a*b==c*d);
                assert_eq!(product_delta(a,b,c,d),Some(c*d-a*b));
                let mut t=s.clone();
                for n in (0..=s.exact.width).rev(){
                    t=t.advance(n).unwrap();
                    assert_eq!(t.relation(),s.relation());
                    for w in t.exact.words(){assert!(t.accepts(w));assert!(!t.witnesses(w).is_empty());}
                }
                assert_eq!(t.relation().len(),2);
            }}
        }}
        assert!(locked_product_endpoints(0,1,2,0,2,1).is_none());
        assert!(product_delta(0,0,i64::MAX,2).is_none());
    }
}

/// Paired endpoint encoding matching the Lean signedCode construction.
pub fn packed_product_endpoint(index:u64, f:i64,g:i64)->Option<(u64,u64)>{
    let z=f.checked_mul(g)?;
    let code=if z<0 {z.unsigned_abs().wrapping_mul(2).wrapping_sub(1)} else {(z as u64)*2};
    Some((index,code))
}
pub fn recover_product_endpoint(pair:(u64,u64))->(u64,i64){
    let (i,c)=pair;
    let z=if c%2==0 {(c/2) as i64} else {-((c/2) as i64)-1};
    (i,z)
}
#[cfg(test)]
mod paired_product_tests{
    use super::*;
    #[test]
    fn exact_endpoint_roundtrip(){
        let mut seen=BTreeSet::new();
        for i in [0,1,u64::MAX]{
            for z in [i64::MIN,-100,-1,0,1,100,i64::MAX]{
                let p=packed_product_endpoint(i,z,1).unwrap();
                assert!(seen.insert(p));
                assert_eq!(recover_product_endpoint(p),(i,z));
            }
        }
        assert_ne!(packed_product_endpoint(0,2,3),packed_product_endpoint(1,3,2));
    }
}

/// Fixed-width ternary pair: 41 digits per u64, preserving both endpoint roles.
fn endpoint_word(pair:(u64,u64))->Word{
    let mut w=Vec::with_capacity(82);
    for mut v in [pair.0,pair.1]{
        for _ in 0..41 {w.push((v%3) as u8);v/=3;}
    }
    w
}
pub fn recover_endpoint_word(w:&Word)->Option<(u64,i64)>{
    if w.len()!=82{return None}
    fn decode(w:&[u8])->Option<u64>{
        let mut n=0u64;
        for &d in w.iter().rev(){if d>2{return None} n=n.checked_mul(3)?.checked_add(d as u64)?;}
        Some(n)
    }
    Some(recover_product_endpoint((decode(&w[..41])?,decode(&w[41..])?)))
}
pub fn guarded_paired_endpoints(a:u64,fa:i64,ga:i64,b:u64,fb:i64,gb:i64)->Option<GuardedLockedState>{
    let x=packed_product_endpoint(a,fa,ga)?;
    let y=packed_product_endpoint(b,fb,gb)?;
    if a==b && (fa!=fb || ga!=gb){return None}
    let r=Relation::from([(a,recover_product_endpoint(x).1 as u64),(b,recover_product_endpoint(y).1 as u64)]);
    GuardedLockedState::new(r.clone(),r,Carrier::new(82,[endpoint_word(x),endpoint_word(y)].into_iter().collect()).ok()?).ok()
}
#[cfg(test)]
mod paired_movement_tests{
    use super::*;
    #[test]
    fn paired_witness_continuity(){
        let s=guarded_paired_endpoints(0,2,3,u64::MAX,3,2).unwrap();
        let mut t=s.clone();
        for n in (0..=82).rev(){
            t=t.advance(n).unwrap();
            let mut recovered=BTreeSet::new();
            for p in t.exact.words(){
                for w in t.witnesses(p){assert!(recovered.insert(recover_endpoint_word(&w).unwrap()));}
            }
            assert_eq!(recovered,BTreeSet::from([(0,6),(u64::MAX,6)]));
            assert_eq!(t.relation(),s.relation());
        }
        for z in [i64::MIN,i64::MAX,0]{
            let p=packed_product_endpoint(u64::MAX,z,1).unwrap();
            assert_eq!(recover_endpoint_word(&endpoint_word(p)),Some((u64::MAX,z)));
        }
    }
}

pub fn residue_u64(a:u64,n:usize)->u64{
    if n>=41{return a}
    a % 3u64.pow(n as u32)
}
pub fn residue_transport(a:u64,b:u64,r:u64,n:usize,m:usize)->Option<bool>{
    if n>m{return None}
    Some(residue_u64(residue_u64(a,m),n)==r && b==r)
}
#[cfg(test)]
mod residue_transport_tests{
    use super::*;
    #[test]
    fn nested_residue_and_locked_witnesses(){
        for a in [0,1,2,3,81,999,u64::MAX]{
            let s=guarded_paired_endpoints(a,1,1,a^1,1,1).unwrap();
            for m in 0..=42 {for n in 0..=m{
                let r=residue_u64(a,n);
                assert_eq!(residue_transport(a,r,r,n,m),Some(true));
                assert_eq!(residue_transport(a,r^1,r,n,m),Some(false));
                let direct=s.advance(n).unwrap();
                let nested=s.advance(m).unwrap().advance(n).unwrap();
                assert_eq!(direct.exact.words(),nested.exact.words());
                assert_eq!(direct.relation(),nested.relation());
                for p in direct.exact.words(){assert_eq!(direct.witnesses(p),nested.witnesses(p));}
            }}
        }
        assert_eq!(residue_transport(1,1,1,2,1),None);
    }
}

pub fn tetra_encode(a:u8,b:u8)->Option<Word>{
    if a>2 || b>2{return None}
    Some(vec![a,b,(a+b)%3,(a+2*b)%3])
}
pub fn tetra_recover(i:usize,x:u8,j:usize,y:u8)->Option<(u8,u8)>{
    if i>=4 || j>=4 || i==j || x>2 || y>2{return None}
    for a in 0..3{for b in 0..3{
        let w=tetra_encode(a,b)?;
        if w[i]==x && w[j]==y{return Some((a,b))}
    }}
    None
}
#[cfg(test)]
mod tetra_bundle_tests{
    use super::*;
    #[test]
    fn exhaustive_tetra(){
        let mut words=BTreeSet::new();
        for a in 0..3{for b in 0..3{
            let w=tetra_encode(a,b).unwrap();
            words.insert(w.clone());
            for i in 0..4{for j in 0..4{if i!=j{
                assert_eq!(tetra_recover(i,w[i],j,w[j]),Some((a,b)));
            }}}
            if a!=0 || b!=0{assert_eq!(w.iter().filter(|&&x|x!=0).count(),3);}
            for k in 0..3{
                assert_eq!(tetra_encode(k*a%3,k*b%3).unwrap(),w.iter().map(|x|k*x%3).collect::<Word>());
            }
            for c in 0..3{for d in 0..3{
                let v=tetra_encode(c,d).unwrap();
                assert_eq!(tetra_encode((a+c)%3,(b+d)%3).unwrap(),w.iter().zip(&v).map(|(x,y)|(x+y)%3).collect::<Word>());
                if (a,b)!=(c,d){assert_eq!(w.iter().zip(&v).filter(|(x,y)|x!=y).count(),3);}
            }}
        }}
        let r=Relation::from([(0,0)]);
        let s=GuardedLockedState::new(r.clone(),r,Carrier::new(4,words.clone()).unwrap()).unwrap();
        for n in 0..=4{
            let t=s.advance(n).unwrap();
            let recovered:BTreeSet<_>=t.exact.words().iter().flat_map(|p|t.witnesses(p)).collect();
            assert_eq!(recovered,words);
            assert_eq!(t.relation(),s.relation());
        }
    }
}

impl Carrier {
    pub fn exact_meet(&self,b:&Self)->Result<Self,Error>{
        if self.width!=b.width{return Err(Error::InvalidWidth)}
        Self::new(self.width,self.words.intersection(&b.words).cloned().collect())
    }
    pub fn exact_join(&self,b:&Self)->Result<Self,Error>{
        if self.width!=b.width{return Err(Error::InvalidWidth)}
        Self::new(self.width,self.words.union(&b.words).cloned().collect())
    }
}
#[cfg(test)]
mod exact_distributivity_tests{
    use super::*;
    #[test]
    fn exhaustive_subset_laws(){
        let sets:Vec<_>=(0..8).map(|m|Carrier::new(1,(0..3).filter(|i|m&(1<<i)!=0).map(|i|vec![i]).collect()).unwrap()).collect();
        for s in &sets{for t in &sets{for u in &sets{
            assert_eq!(s.exact_meet(&t.exact_join(u).unwrap()).unwrap(),s.exact_meet(t).unwrap().exact_join(&s.exact_meet(u).unwrap()).unwrap());
            assert_eq!(s.exact_join(&t.exact_meet(u).unwrap()).unwrap(),s.exact_join(t).unwrap().exact_meet(&s.exact_join(u).unwrap()).unwrap());
        }}}
        let a=&sets[2];let b=&sets[4];
        assert_ne!(a.exact_meet(b).unwrap().project(0).unwrap(),a.project(0).unwrap().exact_meet(&b.project(0).unwrap()).unwrap());
        assert_eq!(a.exact_join(b).unwrap().project(0).unwrap(),a.project(0).unwrap().exact_join(&b.project(0).unwrap()).unwrap());
    }
}

impl GuardedLockedState {
    pub fn shared_witnesses(&self,b:&Self,p:&Word)->Result<Vec<Word>,Error>{
        if self.exact.width!=b.exact.width{return Err(Error::InvalidWidth)}
        if self.relation()!=b.relation(){return Err(Error::InvalidRelation)}
        let x:BTreeSet<_>=self.witnesses(p).into_iter().collect();
        let y:BTreeSet<_>=b.witnesses(p).into_iter().collect();
        Ok(x.intersection(&y).cloned().collect())
    }
}
#[cfg(test)]
mod shared_witness_tests{
    use super::*;
    #[test]
    fn recover_original_meet(){
        let r=Relation::from([(1,2)]);
        let sets:Vec<_>=(0..8).map(|m|Carrier::new(1,(0..3).filter(|i|m&(1<<i)!=0).map(|i|vec![i]).collect()).unwrap()).collect();
        for a in &sets{for b in &sets{
            let x=GuardedLockedState::new(r.clone(),r.clone(),a.clone()).unwrap();
            let y=GuardedLockedState::new(r.clone(),r.clone(),b.clone()).unwrap();
            for n in 0..=1{
                let p=x.advance(n).unwrap();let q=y.advance(n).unwrap();
                let expected=a.exact_meet(b).unwrap();
                for w in a.exact_join(b).unwrap().project(n).unwrap().words(){
                    let got:BTreeSet<_>=p.shared_witnesses(&q,w).unwrap().into_iter().collect();
                    assert_eq!(got,expected.words().iter().filter(|v|v.starts_with(w)).cloned().collect());
                }
            }
        }}
    }
}

/// Exact common-denominator Lorentz movement, with checked arithmetic.
pub fn lorentz_move(a:i128,b:i128,t:i128,x:i128)->Option<(i128,i128)>{
    Some((a.checked_mul(t)?.checked_add(b.checked_mul(x)?)?,b.checked_mul(t)?.checked_add(a.checked_mul(x)?)?))
}
pub fn lorentz_interval(t:i128,x:i128)->Option<i128>{
    t.checked_mul(t)?.checked_sub(x.checked_mul(x)?)
}
pub fn lorentz_recover(a:i128,b:i128,d:i128,t:i128,x:i128)->Option<(i128,i128)>{
    if d<=0 || lorentz_interval(a,b)?!=d.checked_mul(d)?{return None}
    let (u,v)=lorentz_move(a,b.checked_neg()?,t,x)?;
    let q=d.checked_mul(d)?;
    if u%q!=0 || v%q!=0{return None}
    Some((u/q,v/q))
}
#[cfg(test)]
mod lorentz_bundle_tests{
    use super::*;
    #[test]
    fn exact_interval_and_inverse(){
        for a in -4..=4{for b in -4..=4{for t in -4..=4{for x in -4..=4{
            let (u,v)=lorentz_move(a,b,t,x).unwrap();
            assert_eq!(lorentz_interval(u,v),Some((a*a-b*b)*(t*t-x*x)));
        }}}}
        for (a,b,d) in [(1,0,1),(5,3,4),(13,5,12),(17,-8,15),(-5,3,4)]{
            for t in -10..=10{for x in -10..=10{
                let (u,v)=lorentz_move(a,b,t,x).unwrap();
                assert_eq!(lorentz_interval(u,v),Some(d*d*(t*t-x*x)));
                assert_eq!(lorentz_recover(a,b,d,u,v),Some((t,x)));
            }}
        }
        assert_eq!(lorentz_move(i128::MAX,0,2,0),None);
        assert_eq!(lorentz_recover(2,1,1,0,0),None);
        assert_eq!(lorentz_recover(5,3,4,1,0),None);
    }
}

#[derive(Clone,Debug)]
pub struct LorentzHistory{
    root:Arc<(i128,i128)>,
    numerators:(i128,i128),
    denominator:i128,
    parent:Option<Arc<LorentzHistory>>,
    boost:Option<(i128,i128,i128)>,
}
impl LorentzHistory{
    pub fn new(t:i128,x:i128)->Self{Self{root:Arc::new((t,x)),numerators:(t,x),denominator:1,parent:None,boost:None}}
    pub fn advance(&self,a:i128,b:i128,d:i128)->Option<Self>{
        if d<=0 || lorentz_interval(a,b)?!=d.checked_mul(d)?{return None}
        let numerators=lorentz_move(a,b,self.numerators.0,self.numerators.1)?;
        let denominator=self.denominator.checked_mul(d)?;
        if lorentz_recover(a,b,d,numerators.0,numerators.1)?!=self.numerators{return None}
        Some(Self{root:self.root.clone(),numerators,denominator,parent:Some(Arc::new(self.clone())),boost:Some((a,b,d))})
    }
    pub fn recover_root(&self)->Option<(i128,i128)>{
        let mut s=self;
        while let Some(p)=s.parent.as_deref(){
            let (a,b,d)=s.boost?;
            if lorentz_recover(a,b,d,s.numerators.0,s.numerators.1)?!=p.numerators || p.denominator.checked_mul(d)?!=s.denominator || s.root!=p.root{return None}
            s=p;
        }
        if s.denominator==1 && s.numerators==*self.root{Some(s.numerators)}else{None}
    }
}
#[cfg(test)]
mod lorentz_history_tests{
    use super::*;
    #[test]
    fn locked_replay(){
        for t in -5..=5{for x in -5..=5{
            let mut s=LorentzHistory::new(t,x);
            for (a,b,d) in [(5,3,4),(13,-5,12),(5,-3,4),(13,5,12)]{
                s=s.advance(a,b,d).unwrap();
                assert_eq!(s.recover_root(),Some((t,x)));
                assert_eq!(lorentz_interval(s.numerators.0,s.numerators.1),Some(s.denominator*s.denominator*(t*t-x*x)));
            }
        }}
    }
}

fn lorentz_word(t:i128,x:i128,d:i128)->Word{
    let mut w=Vec::with_capacity(243);
    for v in [t,x,d]{
        let mut n=if v<0{v.unsigned_abs().wrapping_mul(2).wrapping_sub(1)}else{(v as u128)*2};
        for _ in 0..81{w.push((n%3) as u8);n/=3;}
    }
    w
}
impl LorentzHistory{
    pub fn locked_carrier(&self)->Option<GuardedLockedState>{
        self.recover_root()?;
        let mut words=BTreeSet::new();
        let mut s=self;
        loop{
            words.insert(lorentz_word(s.numerators.0,s.numerators.1,s.denominator));
            match s.parent.as_deref(){Some(p)=>s=p,None=>break}
        }
        let root=lorentz_word(self.root.0,self.root.1,1);
        let r:Relation=root.iter().enumerate().map(|(i,v)|(i as u64,*v as u64)).collect();
        GuardedLockedState::new(r.clone(),r,Carrier::new(243,words).ok()?).ok()
    }
}
#[cfg(test)]
mod lorentz_carrier_tests{
    use super::*;
    #[test]
    fn history_carrier(){
        let s=LorentzHistory::new(2,-3).advance(5,3,4).unwrap().advance(13,-5,12).unwrap();
        let g=s.locked_carrier().unwrap();
        assert_eq!(g.exact.words().len(),3);
        for n in [243,162,81,1,0]{
            let p=g.advance(n).unwrap();
            let recovered:BTreeSet<_>=p.exact.words().iter().flat_map(|w|p.witnesses(w)).collect();
            assert_eq!(&recovered,g.exact.words());
            assert_eq!(p.relation(),g.relation());
        }
    }
}

fn indexed_lorentz_word(i:u64,t:i128,x:i128,d:i128)->Word{
    let mut w=lorentz_word(t,x,d);
    let mut n=i;
    for _ in 0..41{w.push((n%3) as u8);n/=3;}
    w
}
pub fn decode_lorentz_word(w:&Word)->Option<(u64,i128,i128,i128)>{
    if w.len()!=284{return None}
    fn decode(w:&[u8])->Option<u128>{
        w.iter().rev().try_fold(0u128,|n,&v|if v<3{n.checked_mul(3)?.checked_add(v as u128)}else{None})
    }
    fn signed(n:u128)->i128{if n%2==0{(n/2) as i128}else{ -((n/2) as i128)-1 }}
    Some((u64::try_from(decode(&w[243..])?).ok()?,signed(decode(&w[..81])?),signed(decode(&w[81..162])?),signed(decode(&w[162..243])?)))
}
impl LorentzHistory{
    pub fn indexed_carrier(&self)->Option<GuardedLockedState>{
        self.recover_root()?;
        let mut history=Vec::new();
        let mut s=self;
        loop{
            history.push((s.numerators.0,s.numerators.1,s.denominator));
            match s.parent.as_deref(){Some(p)=>s=p,None=>break}
        }
        let words=history.into_iter().rev().enumerate().map(|(i,(t,x,d))|indexed_lorentz_word(i as u64,t,x,d)).collect();
        let root=lorentz_word(self.root.0,self.root.1,1);
        let r:Relation=root.iter().enumerate().map(|(i,v)|(i as u64,*v as u64)).collect();
        GuardedLockedState::new(r.clone(),r,Carrier::new(284,words).ok()?).ok()
    }
}
#[cfg(test)]
mod indexed_lorentz_tests{
    use super::*;
    #[test]
    fn repeated_states_and_extremes(){
        for t in [i128::MIN,-1,0,1,i128::MAX]{
            for x in [i128::MIN,-1,0,1,i128::MAX]{
                let w=indexed_lorentz_word(u64::MAX,t,x,1);
                assert_eq!(decode_lorentz_word(&w),Some((u64::MAX,t,x,1)));
            }
        }
        let s=LorentzHistory::new(2,3).advance(1,0,1).unwrap().advance(1,0,1).unwrap();
        let g=s.indexed_carrier().unwrap();
        assert_eq!(g.exact.words().len(),3);
        for n in 0..=284{
            let p=g.advance(n).unwrap();
            let mut recovered:Vec<_>=p.exact.words().iter().flat_map(|w|p.witnesses(w)).map(|w|decode_lorentz_word(&w).unwrap()).collect();
            recovered.sort();
            assert_eq!(recovered,vec![(0,2,3,1),(1,2,3,1),(2,2,3,1)]);
            assert_eq!(p.relation(),g.relation());
        }
    }
}

pub fn bit_carrier(b:bool)->Word{vec![u8::from(b)]}
pub fn recover_bit(w:&Word)->Option<bool>{match w.as_slice(){[0]=>Some(false),[1]=>Some(true),_=>None}}
pub fn context_bridge(r:&Relation,s:&Relation)->Option<Relation>{
    if r.iter().any(|&(_,b)|b>1)||s.iter().any(|&(b,_)|b>1){return None}
    let mut out=Relation::new();
    for &(a,b) in r{
        let w=bit_carrier(b==1);
        for &(c,z) in s{
            if w==bit_carrier(c==1){out.insert((a,z));}
        }
    }
    Some(out)
}
#[cfg(test)]
mod context_bridge_tests{
    use super::*;
    #[test]
    fn exhaustive_context(){
        for b in [false,true]{assert_eq!(recover_bit(&bit_carrier(b)),Some(b));}
        assert_eq!(recover_bit(&vec![2]),None);
        for i in 0u32..64{for j in 0u32..64{
            let r:Relation=(0u64..6).filter(|k|i&(1<<k)!=0).map(|k|(k/2,k%2)).collect();
            let s:Relation=(0u64..6).filter(|k|j&(1<<k)!=0).map(|k|(k/3,k%3)).collect();
            let expected:Relation=(0u64..3).flat_map(|a|(0u64..3).map(move|z|(a,z))).filter(|&(a,z)|(0..2).any(|b|r.contains(&(a,b))&&s.contains(&(b,z)))).collect();
            assert_eq!(context_bridge(&r,&s),Some(expected));
        }}
        assert_eq!(context_bridge(&[(0,2)].into_iter().collect(),&Relation::new()),None);
    }
}

pub fn context_witnesses(r:&Relation,s:&Relation)->Option<BTreeSet<(u64,bool,u64)>>{
    context_bridge(r,s)?;
    Some(r.iter().flat_map(|&(a,b)|s.iter().filter_map(move |&(c,z)|if b==c{Some((a,b==1,z))}else{None})).collect())
}
fn context_word(a:u64,b:bool,z:u64)->Word{
    let mut w=endpoint_word((a,z));
    w.push(u8::from(b));w
}
pub fn context_locked(r:&Relation,s:&Relation)->Option<GuardedLockedState>{
    let root=context_bridge(r,s)?;
    let words=context_witnesses(r,s)?.into_iter().map(|(a,b,z)|context_word(a,b,z)).collect();
    GuardedLockedState::new(root.clone(),root,Carrier::new(83,words).ok()?).ok()
}
#[cfg(test)]
mod context_retention_tests{
    use super::*;
    #[test]
    fn dual_witness(){
        let r:Relation=[(7,0),(7,1)].into_iter().collect();
        let s:Relation=[(0,9),(1,9)].into_iter().collect();
        let g=context_locked(&r,&s).unwrap();
        assert_eq!(g.exact.words().len(),2);
        assert_eq!(context_witnesses(&r,&s).unwrap().len(),2);
        for n in 0..=83{
            let p=g.advance(n).unwrap();
            let recovered:BTreeSet<_>=p.exact.words().iter().flat_map(|w|p.witnesses(w)).collect();
            assert_eq!(&recovered,g.exact.words());
            assert_eq!(p.relation(),g.relation());
        }
    }
}

pub const SQUARE_CONTEXTS:&[&[u8]]=&[&[0,1,2],&[3,4,5],&[6,7,8],&[0,3,6],&[1,4,7],&[2,5,8]];
pub const PENTAGRAM_CONTEXTS:&[&[u8]]=&[&[0,1,2,6],&[0,4,5,7],&[3,1,5,8],&[3,4,2,9],&[6,7,8,9]];
pub fn parity_violations(cs:&[&[u8]],a:u64)->Option<Vec<usize>>{
    let mut v=Vec::new();
    for (i,c) in cs.iter().enumerate(){
        let mut b=i+1==cs.len();
        for &j in *c{b^=(a.checked_shr(j as u32)?&1)!=0;}
        if b{v.push(i);}
    }
    Some(v)
}
#[cfg(test)]
mod parity_context_tests{
    use super::*;
    #[test]
    fn square_and_pentagram(){
        for (cs,count,total,bound) in [(SQUARE_CONTEXTS,512,7,5),(PENTAGRAM_CONTEXTS,1024,6,4)]{
            let mut minimum=usize::MAX;
            for a in 0..count{
                let v=parity_violations(cs,a).unwrap().len();
                minimum=minimum.min(v);
                assert!(v>=1);
                assert!((total-2*v as i32).abs()<=bound);
            }
            assert_eq!(minimum,1);
            assert_eq!(parity_violations(cs,0).unwrap().len(),1);
        }
    }
}

pub fn mixed_signed(a:(i64,i64),b:(i64,i64))->Option<(i64,i64)>{
    let (x,y)=lorentz_move(a.0 as i128,a.1 as i128,b.0 as i128,b.1 as i128)?;
    Some((i64::try_from(x).ok()?,i64::try_from(y).ok()?))
}
#[cfg(test)]
mod mixed_context_tests{
    use super::*;
    #[test]
    fn mixed_balance(){
        for a in -4i64..=4{for b in -4i64..=4{for c in -4i64..=4{for d in -4i64..=4{
            let (x,y)=mixed_signed((a,b),(c,d)).unwrap();
            assert_eq!(x+y,(a+b)*(c+d));
            assert_eq!(x-y,(a-b)*(c-d));
        }}}}
        for (a,b) in [(6,1),(5,1)]{
            let mut s=SignedRoles::new(a,b);
            for k in 0..=10{
                assert_eq!(s.values().unwrap()[2],(a+b).pow(k)-(a-b).pow(k));
                s=s.advance().unwrap();
            }
        }
        assert_eq!(mixed_signed((i64::MAX,0),(2,0)),None);
    }
}

pub fn parity_locked(cs:&[&[u8]],a:u64)->Option<GuardedLockedState>{
    let violations=parity_violations(cs,a)?;
    let root:Relation=violations.iter().map(|&i|(a,i as u64)).collect();
    let words=root.iter().map(|&(a,i)|endpoint_word((a,i))).collect();
    GuardedLockedState::new(root.clone(),root,Carrier::new(82,words).ok()?).ok()
}
#[cfg(test)]
mod parity_lock_tests{
    use super::*;
    #[test]
    fn retained_contexts(){
        for (cs,count) in [(SQUARE_CONTEXTS,512),(PENTAGRAM_CONTEXTS,1024)]{
            for a in 0..count{
                let g=parity_locked(cs,a).unwrap();
                let expected=parity_violations(cs,a).unwrap();
                assert_eq!(g.relation().len(),expected.len());
                for n in [0,1,41,42,82]{
                    let p=g.advance(n).unwrap();
                    let recovered:BTreeSet<_>=p.exact.words().iter().flat_map(|w|p.witnesses(w)).collect();
                    assert_eq!(&recovered,g.exact.words());
                    assert_eq!(p.relation(),g.relation());
                }
            }
        }
    }
}

pub fn bounded_balance_product(xs:&[i64],b:u64)->Option<(i128,u128)>{
    let mut p=1i128;
    let mut bound=1u128;
    for &x in xs{
        if x.unsigned_abs()>b{return None}
        p=p.checked_mul(x as i128)?;
        bound=bound.checked_mul(b as u128)?;
        if p.unsigned_abs()>bound{return None}
    }
    Some((p,bound))
}
#[cfg(test)]
mod balance_bound_tests{
    use super::*;
    #[test]
    fn exhaustive_bound(){
        for b in 0u64..=4{
            for a in -4i64..=4{for c in -4i64..=4{for d in -4i64..=4{
                let xs=[a,c,d];
                let expected=if xs.iter().all(|x|x.unsigned_abs()<=b){Some((a as i128*c as i128*d as i128,(b as u128).pow(3)))}else{None};
                assert_eq!(bounded_balance_product(&xs,b),expected);
            }}}
        }
        assert_eq!(bounded_balance_product(&[],0),Some((1,1)));
        assert_eq!(bounded_balance_product(&[i64::MIN],1u64<<63),Some((i64::MIN as i128,1u128<<63)));
        assert_eq!(bounded_balance_product(&[i64::MAX;3],i64::MAX as u64),None);
    }
}

pub fn balance_history(xs:&[i64],b:u64)->Option<Vec<(i128,u128)>>{
    let mut out=vec![(1i128,1u128)];
    for &x in xs{
        if x.unsigned_abs()>b{return None}
        let (p,q)=*out.last()?;
        let next=(p.checked_mul(x as i128)?,q.checked_mul(b as u128)?);
        if next.0.unsigned_abs()>next.1{return None}
        out.push(next);
    }
    Some(out)
}
#[cfg(test)]
mod balance_history_tests{
    use super::*;
    #[test]
    fn prefix_recovery(){
        for a in -4i64..=4{for b in -4i64..=4{for c in -4i64..=4{
            let xs=[a,b,c];let h=balance_history(&xs,4).unwrap();
            for n in 0..=3{assert_eq!(Some(h[n]),bounded_balance_product(&xs[..n],4));}
        }}}
        assert!(balance_history(&[0,5],4).is_none());
    }
}

#[derive(Clone)]
pub struct BalanceLock {
    factors:Vec<i64>,
    bound:u64,
    history:Vec<(i128,u128)>,
    carrier:GuardedLockedState,
}
impl BalanceLock{
    pub fn new(xs:&[i64],b:u64)->Option<Self>{
        let history=balance_history(xs,b)?;
        let root:Relation=xs.iter().enumerate().map(|(i,&x)|(i as u64,x as u64)).collect();
        let words=root.iter().map(|&(i,x)|endpoint_word((i,x))).collect();
        let carrier=GuardedLockedState::new(root.clone(),root,Carrier::new(82,words).ok()?).ok()?;
        Some(Self{factors:xs.to_vec(),bound:b,history,carrier})
    }
    pub fn advance(&self,n:usize)->Option<Self>{
        let mut next=self.clone();next.carrier=self.carrier.advance(n).ok()?;Some(next)
    }
    pub fn recover(&self,n:usize)->Option<(&[i64],u64,(i128,u128))>{
        Some((self.factors.get(..n)?,self.bound,*self.history.get(n)?))
    }
}
#[cfg(test)]
mod balance_lock_tests{
    use super::*;
    #[test]
    fn locked_prefix(){
        for xs in [vec![0,2,-2,2],vec![-4,4,-4],vec![],vec![1,1,1]]{
            let g=BalanceLock::new(&xs,4).unwrap();
            for n in 0..=82{
                let p=g.advance(n).unwrap();
                assert_eq!(p.carrier.relation(),g.carrier.relation());
                let recovered:BTreeSet<_>=p.carrier.exact.words().iter().flat_map(|w|p.carrier.witnesses(w)).collect();
                assert_eq!(&recovered,g.carrier.exact.words());
                for j in 0..=xs.len(){assert_eq!(p.recover(j),g.recover(j));}
            }
        }
    }
}

pub fn aggregate_invariants(xs:&[(i64,i64)],t:u64,b:u64)->Option<((i64,i64),i128,u128)>{
    let mut pair=(1,0);
    let mut total=1i128;
    let mut bound=1u128;
    for &(a,c) in xs{
        if a as i128+c as i128!=t as i128||(a as i128-c as i128).unsigned_abs()>b as u128{return None}
        pair=mixed_signed(pair,(a,c))?;
        total=total.checked_mul(t as i128)?;
        bound=bound.checked_mul(b as u128)?;
        if pair.0 as i128+pair.1 as i128!=total||(pair.0 as i128-pair.1 as i128).unsigned_abs()>bound{return None}
    }
    Some((pair,total,bound))
}
#[cfg(test)]
mod aggregate_invariant_tests{
    use super::*;
    #[test]
    fn lower_bound(){
        for t in 0u64..=6{for b in 0u64..=8{
            for a in -4i64..=4{for c in -4i64..=4{
                let xs=[(a,t as i64-a),(c,t as i64-c)];
                let valid=xs.iter().all(|&(x,y)|(x-y).unsigned_abs()<=b);
                let got=aggregate_invariants(&xs,t,b);
                assert_eq!(got.is_some(),valid);
                if let Some((p,total,bound))=got{assert!(total-bound as i128<=2*p.1 as i128);}
            }}
        }}
        assert_eq!(aggregate_invariants(&[],0,0),Some(((1,0),1,1)));
    }
}

#[derive(Clone)]
pub struct AggregateLock{
    inputs:Vec<(i64,i64)>,
    total:u64,
    bound:u64,
    carrier:GuardedLockedState,
}
impl AggregateLock{
    pub fn new(xs:&[(i64,i64)],t:u64,b:u64)->Option<Self>{
        aggregate_invariants(xs,t,b)?;
        let root:Relation=xs.iter().enumerate().flat_map(|(i,&(a,c))|[(2*i as u64,a as u64),(2*i as u64+1,c as u64)]).collect();
        let words=root.iter().map(|&(i,x)|endpoint_word((i,x))).collect();
        let carrier=GuardedLockedState::new(root.clone(),root,Carrier::new(82,words).ok()?).ok()?;
        Some(Self{inputs:xs.to_vec(),total:t,bound:b,carrier})
    }
    pub fn advance(&self,n:usize)->Option<Self>{
        let mut s=self.clone();s.carrier=self.carrier.advance(n).ok()?;Some(s)
    }
    pub fn recover(&self,n:usize)->Option<(&[(i64,i64)],((i64,i64),i128,u128))>{
        let xs=self.inputs.get(..n)?;
        Some((xs,aggregate_invariants(xs,self.total,self.bound)?))
    }
}
#[cfg(test)]
mod aggregate_lock_tests{
    use super::*;
    #[test]
    fn ancestry(){
        for xs in [vec![(3,2),(2,3),(3,2)],vec![(2,3),(3,2),(3,2)],vec![],vec![(5,0),(5,0)]]{
            let g=AggregateLock::new(&xs,5,5).unwrap();
            for n in 0..=82{
                let p=g.advance(n).unwrap();
                assert_eq!(p.carrier.relation(),g.carrier.relation());
                let recovered:BTreeSet<_>=p.carrier.exact.words().iter().flat_map(|w|p.carrier.witnesses(w)).collect();
                assert_eq!(&recovered,g.carrier.exact.words());
                for j in 0..=xs.len(){assert_eq!(p.recover(j),g.recover(j));}
            }
        }
    }
}

/// Base-nine digits mapped to two little-endian ternary digits each.
pub fn nested_word(xs:&[u8])->Option<Word>{
 let mut w=Vec::with_capacity(xs.len().checked_mul(2)?);
 for &x in xs {if x>=9{return None} w.push(x%3);w.push(x/3);}
 Some(w)
}
pub fn recover_nested_word(w:&Word)->Option<Vec<u8>>{
 if w.len()%2!=0{return None}
 w.chunks_exact(2).map(|c|if c[0]<3&&c[1]<3{Some(c[0]+3*c[1])}else{None}).collect()
}
#[cfg(test)]
mod nested_locked_binding_tests{
 use super::*;
 #[test]fn nested_locked_recovery(){
  let inputs:Vec<Vec<u8>>=(0..81).map(|i|vec![i%9,i/9]).collect();
  let words:BTreeSet<Word>=inputs.iter().map(|x|nested_word(x).unwrap()).collect();
  let r=Relation::from([(1,2)]);
  let root=GuardedLockedState::new(r.clone(),r.clone(),Carrier::new(4,words.clone()).unwrap()).unwrap();
  for n in 0..=4 {let t=root.advance(n).unwrap();assert_eq!(t.relation(),&r);
   for x in &inputs {let w=nested_word(x).unwrap();assert_eq!(recover_nested_word(&w),Some(x.clone()));
    let expected:Vec<_>=words.iter().filter(|v|v.starts_with(&w[..n])).cloned().collect();assert_eq!(t.witnesses(&w[..n].to_vec()),expected);}
  }
  assert_eq!(nested_word(&[9]),None);assert_eq!(recover_nested_word(&vec![3,0]),None);assert_eq!(recover_nested_word(&vec![0]),None);
 }
}
pub fn radix_nested_word(base:u8,xs:&[u8])->Option<Word>{
 if !(2..=9).contains(&base){return None}
 let width=xs.len().checked_mul(2)?;
 let mut w=vec![0u8;width];
 for &x in xs.iter().rev(){if x>=base{return None} let mut carry=x as u16; for d in &mut w {let v=(*d as u16)*(base as u16)+carry; *d=(v%3) as u8;carry=v/3;} if carry!=0{return None}}
 Some(w)
}
pub fn recover_radix_nested_word(base:u8,w:&Word)->Option<Vec<u8>>{
 if !(2..=9).contains(&base)||w.len()%2!=0||w.iter().any(|&d|d>=3){return None}
 let mut q=w.clone();let mut xs=Vec::with_capacity(w.len()/2);
 for _ in 0..w.len()/2 {let mut r=0u16;for d in q.iter_mut().rev(){let v=3*r+*d as u16;*d=(v/base as u16) as u8;r=v%base as u16;}xs.push(r as u8);}
 if q.iter().any(|&d|d!=0){return None} Some(xs)
}
#[cfg(test)]
mod radix_nested_tests{
 use super::*;
 #[test]fn general_radix(){for b in 2u8..=9 {for i in 0..b {for j in 0..b {for k in 0..b {let x=vec![i,j,k];let w=radix_nested_word(b,&x).unwrap();assert_eq!(recover_radix_nested_word(b,&w),Some(x.clone()));if b==9{assert_eq!(nested_word(&x),Some(w));}}}}let x=vec![b-1;128];assert_eq!(recover_radix_nested_word(b,&radix_nested_word(b,&x).unwrap()),Some(x));assert_eq!(radix_nested_word(b,&[b]),None);}assert_eq!(recover_radix_nested_word(2,&vec![2,2]),None);}
}
#[derive(Clone)]
pub struct RadixNestedLock {base:u8, length:usize, state:GuardedLockedState}
impl RadixNestedLock {
 pub fn new(base:u8,length:usize,inputs:&[Vec<u8>],root:Relation)->Option<Self>{
  if !(2..=9).contains(&base){return None} let width=length.checked_mul(2)?;
  let words=inputs.iter().map(|x|if x.len()==length{radix_nested_word(base,x)}else{None}).collect::<Option<BTreeSet<Word>>>()?;
  let state=GuardedLockedState::new(root.clone(),root,Carrier::new(width,words).ok()?).ok()?;
  Some(Self{base,length,state})
 }
 pub fn advance(&self,width:usize)->Option<Self>{Some(Self{base:self.base,length:self.length,state:self.state.advance(width).ok()?})}
 pub fn relation(&self)->&Relation{self.state.relation()}
 pub fn recover(&self,prefix:&Word)->Option<Vec<Vec<u8>>>{self.state.witnesses(prefix).iter().map(|w|{let x=recover_radix_nested_word(self.base,w)?;if x.len()==self.length{Some(x)}else{None}}).collect()}
}
#[cfg(test)]
mod radix_lock_tests{
 use super::*;
 #[test]fn ancestry_all_radices(){let r=Relation::from([(1,2)]);for b in 2u8..=9{let xs:Vec<Vec<u8>>=(0..b).flat_map(|i|(0..b).map(move|j|vec![i,j])).collect();let s=RadixNestedLock::new(b,2,&xs,r.clone()).unwrap();let mut t=s.clone();for n in (0..=4).rev(){t=t.advance(n).unwrap();assert_eq!(t.relation(),&r);for x in &xs{let w=radix_nested_word(b,x).unwrap();let p=w[..n].to_vec();let expected:BTreeSet<_>=xs.iter().filter(|y|radix_nested_word(b,y).unwrap().starts_with(&p)).cloned().collect();assert_eq!(t.recover(&p).unwrap().into_iter().collect::<BTreeSet<_>>(),expected);assert_eq!(s.advance(n).unwrap().recover(&p),t.recover(&p));}}}}
}
#[derive(Clone,Copy,Debug,PartialEq,Eq)]
pub enum EuclideanFamily { A(usize), D(usize), E6,E7,E8 }
impl EuclideanFamily {
 pub fn dimension(self)->Option<usize>{match self{Self::A(n) if n>=1=>n.checked_add(1),Self::D(n) if n>=2=>Some(n),Self::E6|Self::E7|Self::E8=>Some(8),_=>None}}
 pub fn contains(self,x:&[i64])->bool{if self.dimension()!=Some(x.len()){return false} let sum:i128=x.iter().map(|&v|v as i128).sum();match self{Self::A(_)=>sum==0,Self::D(_)=>sum%2==0,_=>{let e=x.iter().all(|v|v.rem_euclid(2)==x[0].rem_euclid(2))&&sum%4==0;e&&(self==Self::E8||x[0]==x[1])&&(self!=Self::E6||x[1]==x[2])}}}
 pub fn add(self,x:&[i64],y:&[i64])->Option<Vec<i64>>{if !self.contains(x)||!self.contains(y){return None}let z=x.iter().zip(y).map(|(a,b)|a.checked_add(*b)).collect::<Option<Vec<_>>>()?;self.contains(&z).then_some(z)}
 pub fn neg(self,x:&[i64])->Option<Vec<i64>>{if !self.contains(x){return None}x.iter().map(|v|v.checked_neg()).collect()}
 pub fn norm_numerator(self,x:&[i64])->Option<i128>{if !self.contains(x){return None}x.iter().try_fold(0i128,|a,&v|a.checked_add((v as i128)*(v as i128)))}
 pub fn norm_denominator(self)->i128{match self{Self::A(_)|Self::D(_)=>1,_=>4}}
}
#[cfg(test)]mod euclidean_family_tests{use super::*;#[test]fn classical_closure(){for n in 2..=16{for f in [EuclideanFamily::A(n),EuclideanFamily::D(n)]{for a in -12..=12{let mut x=vec![0;f.dimension().unwrap()];x[0]=a;x[1]=-a;assert!(f.contains(&x));assert_eq!(f.add(&x,&f.neg(&x).unwrap()),Some(vec![0;x.len()]));assert_eq!(f.norm_numerator(&x),Some(2*(a as i128).pow(2)));}}}}}

impl EuclideanFamily {
 pub fn basis(self)->Option<Vec<Vec<i64>>>{let b=match self{
 Self::E8=>vec![vec![-2,2,0,0,0,0,0,0],vec![2,2,0,0,0,0,0,0],vec![0,-2,2,0,0,0,0,0],vec![0,0,-2,2,0,0,0,0],vec![0,0,0,-2,2,0,0,0],vec![0,0,0,0,-2,2,0,0],vec![0,0,0,0,0,-2,2,0],vec![1,-1,-1,-1,-1,-1,-1,1]],
 Self::E7=>vec![vec![2,2,0,0,0,0,0,0],vec![0,0,-2,2,0,0,0,0],vec![0,0,2,2,0,0,0,0],vec![0,0,0,-2,2,0,0,0],vec![0,0,0,0,-2,2,0,0],vec![0,0,0,0,0,-2,2,0],vec![-1,-1,1,-1,-1,-1,-1,1]],
 Self::E6=>vec![vec![0,0,0,-2,2,0,0,0],vec![0,0,0,2,2,0,0,0],vec![0,0,0,0,-2,2,0,0],vec![0,0,0,0,0,-2,2,0],vec![1,1,1,-1,-1,-1,-1,1],vec![-1,-1,-1,1,-1,-1,-1,1]],
 Self::A(n)|Self::D(n)=>{let d=self.dimension()?;let mut b=Vec::new();for i in 0..d-1{let mut v=vec![0;d];v[i]=1;v[i+1]=-1;b.push(v);}if matches!(self,Self::D(_)){let mut v=vec![0;n];v[n-2]=1;v[n-1]=1;b.push(v);}b}};Some(b)}
 pub fn synth(self,c:&[i64])->Option<Vec<i64>>{let b=self.basis()?;if b.len()!=c.len(){return None}let mut x=vec![0i128;self.dimension()?];for (r,&v) in b.iter().zip(c){for (a,&z) in x.iter_mut().zip(r){*a=a.checked_add((v as i128)*(z as i128))?;}}let x=x.into_iter().map(|v|i64::try_from(v).ok()).collect::<Option<Vec<_>>>()?;self.contains(&x).then_some(x)}
 pub fn coefficients(self,x:&[i64])->Option<Vec<i64>>{if !self.contains(x){return None}let v:Vec<i128>=x.iter().map(|&z|z as i128).collect();let mut c=Vec::new();match self{Self::A(n)=>{let mut s=0;for &z in &v[..n]{s+=z;c.push(s);}},Self::D(n)=>{let mut s=0;for &z in &v[..n-2]{s+=z;c.push(s);}let t=v.iter().sum::<i128>()/2;c.push(t-v[n-1]);c.push(t);},_=>{let [a,b,d,e,f,g,h,i]:[i128;8]=v.try_into().ok()?;let q=match self{Self::E8=>vec![-a+b+d+e+f+g+h+7*i,a+b+d+e+f+g+h+5*i,2*(d+e+f+g+h+5*i),2*(e+f+g+h+4*i),2*(f+g+h+3*i),2*(g+h+2*i),2*(h+i),4*i],Self::E7=>vec![2*a+2*i,-d+e+f+g+h+5*i,d+e+f+g+h+3*i,2*(f+g+h+3*i),2*(g+h+2*i),2*(h+i),4*i],_=>vec![-a-e+f+g+h+3*i,a+e+f+g+h+3*i,2*(g+h+2*i),2*(h+i),2*(a+i),2*(-a+i)]};for z in q{if z%4!=0{return None}c.push(z/4);}}}let c=c.into_iter().map(|z|i64::try_from(z).ok()).collect::<Option<Vec<_>>>()?;(self.synth(&c)?.as_slice()==x).then_some(c)}
}
#[cfg(test)]mod euclidean_basis_tests{use super::*;#[test]fn recovery(){for f in [EuclideanFamily::A(5),EuclideanFamily::D(5),EuclideanFamily::E6,EuclideanFamily::E7,EuclideanFamily::E8]{let n=f.basis().unwrap().len();for i in 0..n{for j in 0..n{for a in -3..=3{for b in -3..=3{let mut c=vec![0;n];c[i]+=a;c[j]+=b;let x=f.synth(&c).unwrap();assert_eq!(f.coefficients(&x),Some(c));}}}}}}}

#[derive(Clone)]
pub struct EuclideanLock{family:EuclideanFamily,rank:usize,carrier:GuardedLockedState}
impl EuclideanLock{
 pub fn new(family:EuclideanFamily,x:&[i64])->Option<Self>{let c=family.coefficients(x)?;let root:Relation=c.iter().enumerate().map(|(i,&z)|(i as u64,((z as u64)<<1)^((z>>63) as u64))).collect();let words=root.iter().map(|&(i,z)|endpoint_word((i,z))).collect();Some(Self{family,rank:c.len(),carrier:GuardedLockedState::new(root.clone(),root,Carrier::new(82,words).ok()?).ok()?})}
 pub fn advance(&self,n:usize)->Option<Self>{Some(Self{family:self.family,rank:self.rank,carrier:self.carrier.advance(n).ok()?})}
 pub fn recover(&self)->Option<Vec<i64>>{let ws:BTreeSet<_>=self.carrier.exact.words().iter().flat_map(|w|self.carrier.witnesses(w)).collect();let mut c=vec![None;self.rank];for w in ws{let decode=|ds:&[u8]| ds.iter().rev().try_fold(0u64,|a,&d| if d<3 {a.checked_mul(3)?.checked_add(d as u64)} else {None});if w.len()!=82{return None}let i=decode(&w[..41])?;let u=decode(&w[41..])?;let v=((u>>1) as i64)^(-((u&1) as i64));if !self.carrier.relation().contains(&(i,u)){return None}let slot=c.get_mut(usize::try_from(i).ok()?)?;if slot.replace(v).is_some(){return None}}self.family.synth(&c.into_iter().collect::<Option<Vec<_>>>()?)}
}
#[cfg(test)]mod euclidean_lock_tests{use super::*;#[test]fn locked_recovery(){for f in [EuclideanFamily::A(5),EuclideanFamily::D(5),EuclideanFamily::E6,EuclideanFamily::E7,EuclideanFamily::E8]{let c:Vec<_>=(0..f.basis().unwrap().len()).map(|i|i as i64-3).collect();let x=f.synth(&c).unwrap();let mut s=EuclideanLock::new(f,&x).unwrap();for n in (0..=82).rev(){s=s.advance(n).unwrap();assert_eq!(s.recover(),Some(x.clone()));}}}}

// E6^4 glue, coordinates scaled by six (E6 basis uses doubled coordinates).
#[derive(Clone,Debug,PartialEq,Eq)]
pub struct E6Glue{pub coefficients:[[i64;6];4],pub glue:[u8;4]}
impl E6Glue{
 pub fn new(coefficients:[[i64;6];4],a:u8,b:u8)->Option<Self>{Some(Self{coefficients,glue:tetra_encode(a,b)?.try_into().ok()?})}
 // A dual generator in doubled coordinates is (0,0,0,0,0,0,0,0) plus the
 // rational fundamental weight obtained from the E6 Gram matrix.
 pub fn weight()->Option<[i64;8]>{EuclideanFamily::E6.synth(&[1,5,6,3,4,2])?.try_into().ok()}
 pub fn coordinates(&self)->Option<[[i64;8];4]>{if tetra_encode(self.glue[0],self.glue[1])?.as_slice()!=self.glue{return None}let w=Self::weight()?;let mut out=[[0;8];4];for j in 0..4{let x=EuclideanFamily::E6.synth(&self.coefficients[j])?;for i in 0..8{out[j][i]=x[i].checked_mul(3)?.checked_add(w[i].checked_mul(self.glue[j] as i64)?)?;}}Some(out)}
}
#[cfg(test)]mod e6_glue_tests{use super::*;#[test]fn glue_even(){assert!(E6Glue::weight().is_some());for a in 0..3{for b in 0..3{let x=E6Glue::new([[1,-2,3,0,1,-1];4],a,b).unwrap().coordinates().unwrap();let norm:i128=x.iter().flatten().map(|&v|(v as i128).pow(2)).sum();assert_eq!(norm%72,0);}}}}

impl E6Glue{
 pub fn recover(x:&[[i64;8];4])->Option<Self>{Self::pivot_recover(x)}
 #[cfg(test)] fn recover_reference(x:&[[i64;8];4])->Option<Self>{let w=Self::weight()?;let mut c=[[0;6];4];let mut glue=[0;4];for j in 0..4{let mut found=None;for g in 0..3u8{let mut v=Vec::new();for i in 0..8{let z=x[j][i] as i128-w[i] as i128*g as i128;if z%3!=0{break}v.push(i64::try_from(z/3).ok()?);}if let Some(k)=EuclideanFamily::E6.coefficients(&v){if found.is_some(){return None}found=Some((g,k));}}let (g,k)=found?;glue[j]=g;c[j]=k.try_into().ok()?;}let s=Self::new(c,glue[0],glue[1])?;(s.glue==glue&&s.coordinates()?.eq(x)).then_some(s)}
 pub fn add(&self,t:&Self)->Option<Self>{let a=self.coordinates()?;let b=t.coordinates()?;let mut x=[[0;8];4];for j in 0..4{for i in 0..8{x[j][i]=a[j][i].checked_add(b[j][i])?;}}Self::recover(&x)}
}
#[cfg(test)]mod glue_recovery_tests{use super::*;#[test]fn recover_and_close(){let mut states=Vec::new();for a in 0..3{for b in 0..3{let s=E6Glue::new([[1,-2,3,0,1,-1];4],a,b).unwrap();assert_eq!(E6Glue::recover(&s.coordinates().unwrap()),Some(s.clone()));states.push(s);}}for s in &states{for t in &states{let u=s.add(t).unwrap();assert_eq!(u.glue,tetra_encode((s.glue[0]+t.glue[0])%3,(s.glue[1]+t.glue[1])%3).unwrap().as_slice());}}}}

#[derive(Clone)]pub struct E6GlueLock{carrier:GuardedLockedState}
impl E6GlueLock{
 pub fn new(s:&E6Glue)->Option<Self>{s.coordinates()?;let root:Relation=s.coefficients.iter().flatten().copied().chain(s.glue.iter().map(|&v|v as i64)).enumerate().map(|(i,z)|(i as u64,((z as u64)<<1)^((z>>63) as u64))).collect();let words=root.iter().map(|&p|endpoint_word(p)).collect();Some(Self{carrier:GuardedLockedState::new(root.clone(),root,Carrier::new(82,words).ok()?).ok()?})}
 pub fn advance(&self,n:usize)->Option<Self>{Some(Self{carrier:self.carrier.advance(n).ok()?})}
 pub fn recover(&self)->Option<E6Glue>{let ws:BTreeSet<_>=self.carrier.exact.words().iter().flat_map(|w|self.carrier.witnesses(w)).collect();let mut c=[None;28];for w in ws{let (i,z)=recover_endpoint_word(&w)?;let code=((z as u64)<<1)^((z>>63) as u64);if !self.carrier.relation().contains(&(i,code)){return None}if c.get_mut(usize::try_from(i).ok()?)?.replace(z).is_some(){return None}}let v=c.into_iter().collect::<Option<Vec<_>>>()?;let mut k=[[0;6];4];for j in 0..4{k[j].copy_from_slice(&v[j*6..j*6+6]);}let s=E6Glue::new(k,u8::try_from(v[24]).ok()?,u8::try_from(v[25]).ok()?)?;s.glue.iter().zip(&v[24..]).all(|(&a,&b)|a as i64==b).then_some(s)}
}
#[cfg(test)]mod glue_lock_tests{use super::*;#[test]fn all_horizons(){for a in 0..3{for b in 0..3{let s=E6Glue::new([[1,-2,3,0,1,-1];4],a,b).unwrap();let mut l=E6GlueLock::new(&s).unwrap();for n in (0..=82).rev(){l=l.advance(n).unwrap();assert_eq!(l.recover(),Some(s.clone()));}}}}}

#[derive(Clone,Copy,Debug,PartialEq,Eq)]pub struct Atom{element:u8,neutrons:u64,electrons:u64}
impl Atom{pub fn new(element:u8,neutrons:u64,electrons:u64)->Option<Self>{(1..=118).contains(&element).then_some(Self{element,neutrons,electrons})}pub fn protons(self)->u64{self.element as u64}pub fn mass(self)->u128{self.protons() as u128+self.neutrons as u128}pub fn charge(self)->i128{self.protons() as i128-self.electrons as i128}pub fn isotope(self,b:Self)->bool{self.element==b.element&&self.neutrons==b.neutrons}pub fn recover(element:u8,mass:u128,charge:i128)->Option<Self>{Self::new(element,u64::try_from(mass.checked_sub(element as u128)?).ok()?,u64::try_from((element as i128).checked_sub(charge)?).ok()?)}pub fn nucleus(self)->Nucleus{Nucleus{p:self.protons(),n:self.neutrons}}pub fn element_word(self)->Word{let mut z=self.element-1;(0..5).map(|_|{let d=z%3;z/=3;d}).collect()}}
#[derive(Clone,Copy,Debug,PartialEq,Eq)]pub struct Nucleus{pub p:u64,pub n:u64}
impl Nucleus{pub fn baryons(self)->u128{self.p as u128+self.n as u128}pub fn beta_minus(self)->Option<Self>{Some(Self{p:self.p.checked_add(1)?,n:self.n.checked_sub(1)?})}pub fn beta_plus(self)->Option<Self>{Some(Self{p:self.p.checked_sub(1)?,n:self.n.checked_add(1)?})}}
#[cfg(test)]mod atomic_constitution_tests{use super::*;#[test]fn recover_and_conserve(){for z in 1..=118{for n in 0..=12{for e in 0..=12{let a=Atom::new(z,n,e).unwrap();assert_eq!(Atom::recover(z,a.mass(),a.charge()),Some(a));assert_eq!(a.nucleus().baryons(),a.mass());if let Some(b)=a.nucleus().beta_minus(){assert_eq!(b.baryons(),a.mass());assert_eq!(b.p as i128-e as i128-1,a.charge());}let b=a.nucleus().beta_plus().unwrap();assert_eq!(b.baryons(),a.mass());assert_eq!(b.p+1,a.protons());}}}}}

impl Atom{
 pub fn period(self)->u8{[2,10,18,36,54,86,118].iter().position(|&z|self.element<=z).unwrap() as u8+1}
 pub fn same_period(self,b:Self)->bool{self.period()==b.period()}
 pub fn predicted(self)->Vec<u8>{let mut left=self.element;[0u8,0,1,0,1,0,2,1,0,2,1,0,3,2,1,0,3,2,1,0].iter().map(|&l|{let n=left.min(4*l+2);left-=n;n}).collect()}
 pub fn with_neutrons(self,n:u64)->Self{Self{neutrons:n,..self}}
 pub fn ion(self,e:u64)->Self{Self{electrons:e,..self}}
}
pub fn atomic_carrier(elements:&BTreeSet<u8>)->Option<Carrier>{let words=elements.iter().map(|&z|Some(Atom::new(z,0,0)?.element_word())).collect::<Option<BTreeSet<_>>>()?;Carrier::new(5,words).ok()}
#[cfg(test)]mod atomic_period_tests{use super::*;#[test]fn population_movement_lattice(){let mut words=BTreeSet::new();for z in 1..=118{let a=Atom::new(z,4,5).unwrap();assert!(words.insert(a.element_word()));assert_eq!(a.predicted().iter().map(|&v|v as u16).sum::<u16>(),z as u16);assert_eq!(a.with_neutrons(8).ion(9),a.ion(9).with_neutrons(8));assert_eq!(a.with_neutrons(8).ion(9).with_neutrons(4).ion(5),a);assert_eq!(a.ion(9).mass(),a.mass());assert_eq!(a.with_neutrons(8).charge(),a.charge());}for p in 1..=7{let a:BTreeSet<_>=(1..=118).filter(|&z|Atom::new(z,0,0).unwrap().period()==p).collect();let b:BTreeSet<_>=(1..=118).filter(|z|z%2==0).collect();let x=atomic_carrier(&a).unwrap();let y=atomic_carrier(&b).unwrap();assert_eq!(x.exact_meet(&y).unwrap(),atomic_carrier(&a.intersection(&b).copied().collect()).unwrap());assert_eq!(x.exact_join(&y).unwrap(),atomic_carrier(&a.union(&b).copied().collect()).unwrap());}}}

impl Atom{pub fn residue(self)->u8{(self.element-1)%9}pub fn transfer(self,b:Self,k:u64)->Option<(Self,Self)>{Some((self.ion(self.electrons.checked_sub(k)?),b.ion(b.electrons.checked_add(k)?)))}}
pub fn atomic_replay(mut p:(Atom,Atom),ks:&[u64])->Option<(Atom,Atom)>{for &k in ks{if k<=p.0.electrons{p=p.0.transfer(p.1,k)?;}}Some(p)}
#[derive(Clone)]pub struct AtomicHistoryLock{initial:(Atom,Atom),length:usize,carrier:GuardedLockedState}
impl AtomicHistoryLock{pub fn new(initial:(Atom,Atom),ks:&[u64])->Option<Self>{atomic_replay(initial,ks)?;let root:Relation=ks.iter().enumerate().map(|(i,&k)|(i as u64,k)).collect();let words=root.iter().map(|&p|endpoint_word(p)).collect();Some(Self{initial,length:ks.len(),carrier:GuardedLockedState::new(root.clone(),root,Carrier::new(82,words).ok()?).ok()?})}pub fn advance(&self,n:usize)->Option<Self>{Some(Self{carrier:self.carrier.advance(n).ok()?,..self.clone()})}pub fn recover(&self)->Option<Vec<u64>>{let ws:BTreeSet<_>=self.carrier.exact.words().iter().flat_map(|w|self.carrier.witnesses(w)).collect();let mut out=vec![None;self.length];for w in ws{let(i,z)=recover_endpoint_word(&w)?;let k=((z as u64)<<1)^((z>>63) as u64);if !self.carrier.relation().contains(&(i,k)){return None}if out.get_mut(usize::try_from(i).ok()?)?.replace(k).is_some(){return None}}out.into_iter().collect()}pub fn replay(&self)->Option<(Atom,Atom)>{atomic_replay(self.initial,&self.recover()?)}}
#[cfg(test)]mod atomic_history_tests{use super::*;#[test]fn conservation_and_history(){for z in 1..=118{let a=Atom::new(z,3,12).unwrap();let b=Atom::new(119-z,4,5).unwrap();assert_eq!(a.residue(),a.element_word()[0]+3*a.element_word()[1]);for k in 0..=12{let(x,y)=a.transfer(b,k).unwrap();assert_eq!(x.charge()+y.charge(),a.charge()+b.charge());assert!(a.isotope(x)&&b.isotope(y));assert_eq!(y.transfer(x,k),Some((b,a)));}let ks=[2,2,99,1,0,7];let mut l=AtomicHistoryLock::new((a,b),&ks).unwrap();let target=atomic_replay((a,b),&ks).unwrap();for n in [82,41,40,1,0]{l=l.advance(n).unwrap();assert_eq!(l.recover().unwrap(),ks);assert_eq!(l.replay(),Some(target));}}}}

impl E6Glue {
 pub fn pivot_recover(x:&[[i64;8];4])->Option<Self>{let q=[1i128,5,6,3,4,2];let mut c=[[0i64;6];4];let mut g=[0u8;4];for j in 0..4{let k=EuclideanFamily::E6.coefficients(&x[j])?;g[j]=k[0].rem_euclid(3) as u8;for i in 0..6{let r=k[i] as i128-q[i]*g[j] as i128;if r%3!=0{return None}c[j][i]=i64::try_from(r/3).ok()?;}}let s=Self::new(c,g[0],g[1])?;(s.glue==g&&s.coordinates()?.eq(x)).then_some(s)}
}
#[cfg(test)]mod affine_pivot_tests{use super::*;#[test]fn pivot_roundtrip(){for a in 0..3{for b in 0..3{for k in -8..=8{let s=E6Glue::new([[k,-k,3,0,1,-1];4],a,b).unwrap();let x=s.coordinates().unwrap();assert_eq!(E6Glue::pivot_recover(&x),Some(s.clone()));assert_eq!(E6Glue::pivot_recover(&x),E6Glue::recover_reference(&x));}}}}}
impl Carrier {
    pub fn affine_join(&self, b: &Self, budget: usize) -> Result<Self, Error> {
        self.exact_join(b)?.hull(budget)
    }
}
#[cfg(test)]
mod affine_lattice_contract_tests {
    use super::*;
    #[test]
    fn exhaustive_affine_plane() {
        let points: Vec<Word> = (0..9).map(|i| vec![i%3,i/3]).collect();
        let sets: Vec<Carrier> = (0..512).map(|m| Carrier::new(2, points.iter().enumerate().filter(|(i,_)| m & (1<<i) != 0).map(|(_,w)| w.clone()).collect()).unwrap()).collect();
        let hulls: Vec<Carrier> = sets.iter().map(|s| {
            let h=s.hull(9).unwrap();
            assert_eq!(h,s.hull_basis(9).unwrap());
            assert!(s.words.is_subset(&h.words));
            assert_eq!(h,h.hull(9).unwrap());
            h
        }).collect();
        for s in &hulls { for t in &hulls {
            let j=s.affine_join(t,9).unwrap();
            let m=s.exact_meet(t).unwrap();
            assert_eq!(m,m.hull(9).unwrap());
            assert_eq!(*s,s.exact_meet(&j).unwrap());
            assert_eq!(*s,s.affine_join(&m,9).unwrap());
        }}
    }
}

pub mod affine_signed_residue {
    pub fn recover(m: i64, h: i64, x: i64) -> Option<i64> {
        if h < 0 || i128::from(m) <= 2*i128::from(h) || x < 0 || x >= m { return None; }
        if x <= h { Some(x) } else if x >= m-h { Some(x-m) } else { None }
    }
    pub fn recover_pair(m: i64, ha: i64, hr: i64, x: i64, y: i64) -> Option<(i64,i64)> {
        let a = recover(m,ha,x)?;
        let r = recover(m,hr,y)?;
        Some((a,a.checked_add(r)?))
    }
    pub fn recover_history(m: i64, h: i64, mut previous: i64, xs: &[i64]) -> Option<Vec<i64>> {
        if h < 0 || i128::from(m) <= 2*i128::from(h) || previous < 0 || previous >= m { return None; }
        let mut ds = Vec::with_capacity(xs.len());
        for &x in xs {
            if x < 0 || x >= m { return None; }
            ds.push(recover(m,h,(x-previous).rem_euclid(m))?);
            previous=x;
        }
        Some(ds)
    }
    pub fn replay_pair(mut pair: (i64,i64), ds: &[i64], reverse: bool) -> Option<(i64,i64)> {
        if reverse {
            for &d in ds.iter().rev() { pair=(pair.0.checked_sub(d)?,pair.1.checked_sub(d)?); }
        } else {
            for &d in ds { pair=(pair.0.checked_add(d)?,pair.1.checked_add(d)?); }
        }
        Some(pair)
    }
    #[cfg(test)]
    mod tests {
        use super::*;
        #[test] fn bounded_exhaustive() {
            for m in 1i64..64 { for h in 0..=(m-1)/2 {
                for a in -h..=h { assert_eq!(recover(m,h,a.rem_euclid(m)),Some(a)); }
                for x in 0..m { assert_eq!(recover(m,h,x).is_some(),x<=h || x>=m-h); }
            }}
        }
        #[test] fn affine_history() {
            assert_eq!(recover_pair(360,100,100,340,12),Some((-20,-8)));
            let ds=recover_history(15,7,13,&[3,14,1]).unwrap();
            assert_eq!(ds,vec![5,-4,2]);
            let end=replay_pair((13,17),&ds,false).unwrap();
            assert_eq!(end,(16,20));
            assert_eq!(replay_pair(end,&ds,true),Some((13,17)));
            assert_eq!(recover(360,100,348),Some(-12));
            assert_eq!(recover(10,5,5),None);
            assert_eq!(recover(i64::MAX,i64::MAX,0),None);
            assert_eq!(replay_pair((i64::MAX,0),&[1],false),None);
            assert_eq!(recover_history(15,7,13,&[15]),None);
        }
    }
}

pub mod affine_movement_tree {
    use super::affine_signed_residue::replay_pair;
    #[derive(Clone, Debug, PartialEq, Eq)]
    pub enum Tree { Leaf(i64), Bundle(Vec<Tree>) }
    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    pub enum Token { Leaf(i64), Bundle(usize) }
    impl Tree {
        pub fn encode(&self, out: &mut Vec<Token>) {
            match self {
                Self::Leaf(d) => out.push(Token::Leaf(*d)),
                Self::Bundle(ts) => { out.push(Token::Bundle(ts.len())); for t in ts { t.encode(out); } }
            }
        }
        pub fn flatten(&self, out: &mut Vec<i64>) {
            match self { Self::Leaf(d) => out.push(*d), Self::Bundle(ts) => for t in ts { t.flatten(out); } }
        }
        pub fn replay(&self, pair: (i64,i64), reverse: bool) -> Option<(i64,i64)> {
            let mut ds=Vec::new(); self.flatten(&mut ds); replay_pair(pair,&ds,reverse)
        }
    }
    pub fn decode_exact(tokens: &[Token]) -> Option<Tree> {
        let mut stack: Vec<(usize,Vec<Tree>)> = Vec::new();
        let mut root=None;
        for &token in tokens {
            if root.is_some() { return None; }
            let mut node=match token {
                Token::Leaf(d)=>Tree::Leaf(d),
                Token::Bundle(0)=>Tree::Bundle(Vec::new()),
                Token::Bundle(n)=>{ if n>tokens.len() || stack.len()>=256 { return None; } stack.push((n,Vec::new())); continue; }
            };
            loop {
                if let Some((n,children))=stack.last_mut() {
                    children.push(node);
                    if children.len()<*n { break; }
                    let (_,children)=stack.pop()?; node=Tree::Bundle(children);
                } else { root=Some(node); break; }
            }
        }
        if stack.is_empty() { root } else { None }
    }
    #[cfg(test)]
    mod tests {
        use super::*;
        #[test] fn structural_recovery() {
            let t=Tree::Bundle(vec![Tree::Bundle(vec![]),Tree::Bundle(vec![Tree::Leaf(5)]),Tree::Leaf(-4),Tree::Leaf(2)]);
            let mut tokens=Vec::new(); t.encode(&mut tokens);
            assert_eq!(decode_exact(&tokens),Some(t.clone()));
            let end=t.replay((13,17),false).unwrap();
            assert_eq!(end,(16,20)); assert_eq!(t.replay(end,true),Some((13,17)));
            assert_eq!(decode_exact(&tokens[..tokens.len()-1]),None);
            tokens.push(Token::Leaf(0)); assert_eq!(decode_exact(&tokens),None);
            assert_eq!(decode_exact(&[Token::Bundle(0)]),Some(Tree::Bundle(vec![])));
        }
    }
}

pub mod affine_movement_record {
    use super::affine_movement_tree::{Tree,Token,decode_exact};
    #[derive(Clone,Debug,PartialEq,Eq)]
    pub struct Record { pub anchor:i64, pub relation:i64, pub tokens:Vec<Token> }
    impl Record {
        pub fn encode(a:i64,b:i64,t:&Tree)->Option<Self>{
            let relation=b.checked_sub(a)?;
            let mut tokens=Vec::new(); t.encode(&mut tokens);
            Some(Self{anchor:a,relation,tokens})
        }
        pub fn recover(&self)->Option<((i64,i64),Tree)>{
            let b=self.anchor.checked_add(self.relation)?;
            Some(((self.anchor,b),decode_exact(&self.tokens)?))
        }
        pub fn endpoint(&self)->Option<(i64,i64)>{
            let (pair,t)=self.recover()?;
            t.replay(pair,false)
        }
        pub fn rewind(&self,endpoint:(i64,i64))->Option<(i64,i64)>{
            let (pair,t)=self.recover()?;
            let recovered=t.replay(endpoint,true)?;
            if recovered==pair { Some(recovered) } else { None }
        }
    }
    #[cfg(test)]
    mod tests{
        use super::*;
        #[test] fn unified_record(){
            let t=Tree::Bundle(vec![Tree::Leaf(5),Tree::Bundle(vec![]),Tree::Leaf(-4),Tree::Bundle(vec![Tree::Leaf(2)])]);
            let r=Record::encode(13,17,&t).unwrap();
            assert_eq!(r.recover(),Some(((13,17),t)));
            assert_eq!(r.endpoint(),Some((16,20)));
            assert_eq!(r.rewind((16,20)),Some((13,17)));
            assert_eq!(r.rewind((16,21)),None);
            assert!(Record::encode(i64::MIN,i64::MAX,&Tree::Leaf(0)).is_none());
            let mut broken=r; broken.tokens.push(Token::Leaf(0)); assert!(broken.recover().is_none());
        }
    }
}

pub mod affine_residue_lattice {
    use std::collections::BTreeSet;
    #[derive(Clone,Debug,PartialEq,Eq)]
    pub struct Cylinder { modulus:i64, residues:BTreeSet<i64> }
    impl Cylinder {
        pub fn image(m:i64, s:&BTreeSet<i64>)->Option<Self>{
            if m<=0 {return None}
            Some(Self{modulus:m,residues:s.iter().map(|x|x.rem_euclid(m)).collect()})
        }
        pub fn contains(&self,x:i64)->bool{self.residues.contains(&x.rem_euclid(self.modulus))}
        pub fn meet(&self,t:&Self)->Option<Self>{
            if self.modulus!=t.modulus{return None}
            Some(Self{modulus:self.modulus,residues:self.residues.intersection(&t.residues).copied().collect()})
        }
        pub fn join(&self,t:&Self)->Option<Self>{
            if self.modulus!=t.modulus{return None}
            Some(Self{modulus:self.modulus,residues:self.residues.union(&t.residues).copied().collect()})
        }
        pub fn translate(&self,d:i64)->Self{
            let m=i128::from(self.modulus);
            Self{modulus:self.modulus,residues:self.residues.iter().map(|x|(i128::from(*x)+i128::from(d)).rem_euclid(m) as i64).collect()}
        }
        pub fn coarsen(&self,m:i64)->Option<Self>{
            if m<=0 || self.modulus%m!=0{return None}
            Self::image(m,&self.residues)
        }
        pub fn recover_bounded(&self,h:i64)->Option<BTreeSet<i64>>{
            if h<0 || i128::from(self.modulus)<=2*i128::from(h){return None}
            Some(self.residues.iter().filter_map(|&x|super::affine_signed_residue::recover(self.modulus,h,x)).collect())
        }
    }
    #[cfg(test)]
    mod tests{
        use super::*;
        #[test] fn signed_lattice(){
            let s=BTreeSet::from([-7,-1,2,7]);
            let t=BTreeSet::from([-1,3,7]);
            for m in 15..40{
                let a=Cylinder::image(m,&s).unwrap();
                let b=Cylinder::image(m,&t).unwrap();
                assert_eq!(a.recover_bounded(7),Some(s.clone()));
                let meet=a.meet(&b).unwrap(); let join=a.join(&b).unwrap();
                for x in -50..=50{
                    assert_eq!(meet.contains(x),a.contains(x)&&b.contains(x));
                    assert_eq!(join.contains(x),a.contains(x)||b.contains(x));
                    assert_eq!(a.translate(-9).contains(x),a.contains(x+9));
                }
                assert_eq!(Cylinder::image(m*3,&s).unwrap().coarsen(m),Some(a));
            }
            assert!(Cylinder::image(0,&s).is_none());
            assert!(Cylinder::image(14,&s).unwrap().recover_bounded(7).is_none());
        }
    }
}

pub mod affine_crt {
    #[derive(Clone,Copy,Debug)]
    pub struct Stage {pub modulus:i64,pub u:i64,pub v:i64,pub residue:i64}
    pub fn combine(m:i64,x:i64,stages:&[Stage])->Option<(i64,i64)>{
        if m<=0{return None}
        let mut m=m; let mut x=x.rem_euclid(m);
        for s in stages {
            let n=s.modulus;
            if n<=0{return None}
            let (mi,ni,u,v)=(m as i128,n as i128,s.u as i128,s.v as i128);
            if u.checked_mul(mi)?.checked_add(v.checked_mul(ni)?)?!=1{return None}
            let p=m.checked_mul(n)?;
            let a=(x as i128*v).rem_euclid(p as i128);
            let b=(s.residue.rem_euclid(n) as i128*u).rem_euclid(p as i128);
            x=((a*ni+b*mi).rem_euclid(p as i128)) as i64;
            m=p;
        }
        Some((m,x))
    }
    pub fn recover(m:i64,x:i64,stages:&[Stage],h:i64)->Option<i64>{
        let (p,r)=combine(m,x,stages)?;
        super::affine_signed_residue::recover(p,h,r)
    }
    #[cfg(test)]
    mod tests{
        use super::*;
        #[test] fn recursive_signed_recovery(){
            for a in -179i64..=179{
                let stages=[Stage{modulus:9,u:-1,v:1,residue:a.rem_euclid(9)},
                            Stage{modulus:5,u:-2,v:29,residue:a.rem_euclid(5)}];
                assert_eq!(combine(8,a.rem_euclid(8),&stages),Some((360,a.rem_euclid(360))));
                assert_eq!(recover(8,a.rem_euclid(8),&stages,179),Some(a));
            }
            assert_eq!(combine(8,4,&[Stage{modulus:9,u:1,v:1,residue:6}]),None);
            assert_eq!(recover(8,4,&[],4),None);
        }
    }
}

pub mod affine_crt_pair {
    use super::affine_crt::{Stage,combine};
    pub fn recover(m:i64,a:i64,r:i64,sa:&[Stage],sr:&[Stage],ha:i64,hr:i64)->Option<(i64,i64)> {
        if sa.len()!=sr.len() || sa.iter().zip(sr).any(|(x,y)| x.modulus!=y.modulus || x.u!=y.u || x.v!=y.v){return None}
        let (p,x)=combine(m,a,sa)?;
        let (q,y)=combine(m,r,sr)?;
        if p!=q{return None}
        super::affine_signed_residue::recover_pair(p,ha,hr,x,y)
    }
    #[cfg(test)]
    mod tests {
        use super::*;
        #[test] fn locked_pair_reconstruction(){
            let stages=|x:i64| [Stage{modulus:9,u:-1,v:1,residue:x.rem_euclid(9)},Stage{modulus:5,u:-2,v:29,residue:x.rem_euclid(5)}];
            for a in -179i64..=179 {
                for r in -179i64..=179 {
                    assert_eq!(recover(8,a.rem_euclid(8),r.rem_euclid(8),&stages(a),&stages(r),179,179),Some((a,a+r)));
                }
            }
            assert_eq!(recover(8,4,4,&stages(4),&[],179,179),None);
        }
    }
}

pub mod affine_crt_certificates {
    use super::affine_crt::Stage;
    pub fn bezout(m:i64,n:i64)->Option<(i64,i64)>{
        if m<=0 || n<=0{return None}
        let (mut a,mut b)=(m as i128,n as i128);
        let (mut u,mut v)=(1i128,0i128);
        let (mut s,mut t)=(0i128,1i128);
        while b!=0{
            let q=a/b;
            (a,b)=(b,a-q*b);
            (u,s)=(s,u-q*s);
            (v,t)=(t,v-q*t);
        }
        if a!=1{return None}
        Some((i64::try_from(u).ok()?,i64::try_from(v).ok()?))
    }
    pub fn certify(m:i64,observations:&[(i64,i64)])->Option<Vec<Stage>>{
        if m<=0{return None}
        let mut p=m;
        let mut out=Vec::new();
        for &(n,residue) in observations{
            let (u,v)=bezout(p,n)?;
            out.push(Stage{modulus:n,u,v,residue});
            p=p.checked_mul(n)?;
        }
        Some(out)
    }
    #[cfg(test)]
    mod tests{
        use super::*;
        #[test] fn automatic_certificates(){
            for m in 1..=100i64{
                for n in 1..=100i64{
                    let (mut a,mut b)=(m,n);
                    while b!=0{(a,b)=(b,a%b);}
                    match bezout(m,n){
                        Some((u,v))=>{assert_eq!(a,1);assert_eq!(u*m+v*n,1);}
                        None=>assert_ne!(a,1),
                    }
                }
            }
            let stages=certify(8,&[(9,6),(5,3)]).unwrap();
            assert_eq!(super::super::affine_crt::recover(8,4,&stages,179),Some(-12));
            assert!(certify(8,&[(4,0)]).is_none());
            assert!(certify(i64::MAX,&[(2,0)]).is_none());
        }
    }
}

pub mod affine_leech {
    pub fn encode(m:u16)->Option<u32>{
        if m>=4096{return None}
        let mut c=0u32;
        for i in 0..12{if (m>>i)&1!=0{c^=2787<<i;}}
        Some(c|((c.count_ones()%2)<<23))
    }
    pub fn decode(c:u32)->Option<u16>{
        if c>=1<<24{return None}
        let mut x=c&((1<<23)-1);let mut m=0u16;
        for i in (0..12).rev(){if (x>>(i+11))&1!=0{x^=2787<<i;m|=1<<i;}}
        (encode(m)?==c).then_some(m)
    }
    pub fn member(x:&[i64;24])->bool{
        let p=x[0].rem_euclid(2);
        if x.iter().any(|v|v.rem_euclid(2)!=p){return false}
        let mut c=0u32;
        for (i,&v) in x.iter().enumerate(){if (v as i128-p as i128).rem_euclid(4)==2{c|=1<<i;}}
        decode(c).is_some() && x.iter().map(|&v|v as i128).sum::<i128>().rem_euclid(8)==4*p as i128
    }
    #[derive(Clone,Debug,PartialEq,Eq)]
    pub struct CoordinateRecord {
        pub parity:u8,
        pub message:u16,
        pub lifts:[i64;24],
    }
    impl CoordinateRecord {
        pub fn recover(x:&[i64;24])->Option<Self>{
            if !member(x){return None}
            let parity=x[0].rem_euclid(2) as u8;
            let mut word=0u32;
            let mut lifts=[0;24];
            for i in 0..24 {
                let z=x[i] as i128-parity as i128;
                if z.rem_euclid(4)==2 {word|=1<<i;}
                lifts[i]=i64::try_from(z.div_euclid(4)).ok()?;
            }
            Some(Self{parity,message:decode(word)?,lifts})
        }
        pub fn synth(&self)->Option<[i64;24]>{
            if self.parity>1{return None}
            let word=encode(self.message)?;
            let mut x=[0;24];
            for i in 0..24 {
                x[i]=i64::try_from(self.parity as i128+2*((word>>i)&1) as i128+4*self.lifts[i] as i128).ok()?;
            }
            member(&x).then_some(x)
        }
    }
    pub fn add(a:&[i64;24],b:&[i64;24])->Option<[i64;24]>{
        if !member(a)||!member(b){return None}
        let mut c=[0;24];
        for i in 0..24{c[i]=a[i].checked_add(b[i])?;}
        member(&c).then_some(c)
    }
    pub fn neg(a:&[i64;24])->Option<[i64;24]>{
        if !member(a){return None}
        let mut c=[0;24];
        for i in 0..24{c[i]=a[i].checked_neg()?;}
        member(&c).then_some(c)
    }
    pub fn third(a:&[i64;24],b:&[i64;24])->Option<[i64;24]>{
        if !member(a)||!member(b){return None}
        let mut c=[0;24];
        for i in 0..24{c[i]=i64::try_from(2*a[i] as i128-b[i] as i128).ok()?;}
        member(&c).then_some(c)
    }
    #[cfg(test)]mod tests{
        use super::*;
        #[test]fn golay_affine(){
            let odd={let mut x=[1;24];x[0]=-3;x};
            assert!(member(&odd));
            for m in 0..4096{
                let c=encode(m).unwrap();assert_eq!(decode(c),Some(m));
                assert!([0,8,12,16,24].contains(&c.count_ones()));
                let x=std::array::from_fn(|i|2*((c>>i)&1) as i64);
                assert!(member(&x));
                for (a,b) in [(&x,&odd),(&odd,&x),(&x,&x)]{assert!(third(a,b).is_some());}
            }
        }
    }
}

#[derive(Clone)]
pub struct LeechLock {carrier:GuardedLockedState}
impl LeechLock {
    pub fn new(x:&[i64;24])->Option<Self>{
        if !affine_leech::member(x){return None}
        let root:Relation=x.iter().enumerate().map(|(i,&z)|(i as u64,((z as u64)<<1)^((z>>63) as u64))).collect();
        let words=root.iter().map(|&p|endpoint_word(p)).collect();
        Some(Self{carrier:GuardedLockedState::new(root.clone(),root,Carrier::new(82,words).ok()?).ok()?})
    }
    pub fn advance(&self,n:usize)->Option<Self>{Some(Self{carrier:self.carrier.advance(n).ok()?})}
    pub fn recover(&self)->Option<[i64;24]>{
        let ws:BTreeSet<_>=self.carrier.exact.words().iter().flat_map(|w|self.carrier.witnesses(w)).collect();
        let mut c=[None;24];
        for w in ws{
            let(i,z)=recover_endpoint_word(&w)?;
            let code=((z as u64)<<1)^((z>>63) as u64);
            if !self.carrier.relation().contains(&(i,code)){return None}
            if c.get_mut(usize::try_from(i).ok()?)?.replace(z).is_some(){return None}
        }
        let x:[i64;24]=c.into_iter().collect::<Option<Vec<_>>>()?.try_into().ok()?;
        affine_leech::member(&x).then_some(x)
    }
}
#[cfg(test)]mod leech_lock_tests{
    use super::*;
    #[test]fn all_horizons(){
        let mut odd=[1;24];odd[0]=-3;
        for x in [[0;24],odd,std::array::from_fn(|i|2*((affine_leech::encode(1).unwrap()>>i)&1) as i64)]{
            let mut s=LeechLock::new(&x).unwrap();
            for n in (0..=82).rev(){s=s.advance(n).unwrap();assert_eq!(s.recover(),Some(x));}
        }
    }
}

#[cfg(test)]
mod leech_additive_regression {
    use super::affine_leech::{encode,member};
    #[test]
    fn signed_additive_samples(){
        let mut odd=[1i64;24];odd[0]=-3;
        let vectors:Vec<[i64;24]>=(0..4096).map(|m|{
            let c=encode(m).unwrap();
            std::array::from_fn(|i|2*((c>>i)&1) as i64)
        }).collect();
        for x in &vectors{
            assert!(member(&std::array::from_fn(|i|x[i]+odd[i])));
            assert!(member(&std::array::from_fn(|i| -x[i])));
            for j in 0..12{
                let y=&vectors[1<<j];
                assert!(member(&std::array::from_fn(|i|x[i]+y[i])));
            }
        }
        assert!(member(&std::array::from_fn(|i|2*odd[i])));
    }
}

#[cfg(test)]
mod leech_checked_operations {
    use super::affine_leech::*;
    #[test]
    fn checked_add_neg(){
        let mut odd=[1;24];odd[0]=-3;
        for m in 0..4096{
            let x=std::array::from_fn(|i|2*((encode(m).unwrap()>>i)&1) as i64);
            let nx=neg(&x).unwrap();
            assert_eq!(add(&x,&nx),Some([0;24]));
            assert_eq!(add(&x,&odd),Some(std::array::from_fn(|i|x[i]+odd[i])));
        }
        let lo=[i64::MIN;24];
        assert!(member(&lo));
        assert_eq!(neg(&lo),None);
        assert_eq!(add(&lo,&lo),None);
        let mut invalid=[0;24];invalid[0]=1;
        assert_eq!(add(&invalid,&odd),None);
        assert_eq!(neg(&invalid),None);
    }
}

impl LeechLock {
    pub fn recover_coordinates(&self)->Option<affine_leech::CoordinateRecord>{
        affine_leech::CoordinateRecord::recover(&self.recover()?)
    }
    pub fn from_coordinates(r:&affine_leech::CoordinateRecord)->Option<Self>{
        Self::new(&r.synth()?)
    }
}
#[cfg(test)]
mod leech_coordinate_regression {
    use super::*;
    use super::affine_leech::*;
    #[test]
    fn signed_roundtrip(){
        for message in 0..4096 {
            for parity in 0..=1 {
                let mut r=CoordinateRecord{parity,message,lifts:std::array::from_fn(|i|i as i64-12)};
                if r.synth().is_none(){r.lifts[0]+=1;}
                let x=r.synth().unwrap();
                assert_eq!(CoordinateRecord::recover(&x),Some(r.clone()));
                assert_eq!(CoordinateRecord::recover(&x).unwrap().synth(),Some(x));
            }
        }
        for x in [[i64::MIN;24],[i64::MAX-3;24]] {
            assert!(member(&x));
            assert_eq!(CoordinateRecord::recover(&x).unwrap().synth(),Some(x));
        }
        let mut r=CoordinateRecord{parity:0,message:0,lifts:[0;24]};
        r.lifts[0]=1;assert!(r.synth().is_none());
        r.lifts[0]=i64::MAX;assert!(r.synth().is_none());
        r.lifts[0]=0;r.parity=2;assert!(r.synth().is_none());
        r.parity=0;r.message=4096;assert!(r.synth().is_none());
        let mut odd=[1;24];odd[0]=-3;
        let r=CoordinateRecord::recover(&odd).unwrap();
        let mut s=LeechLock::from_coordinates(&r).unwrap();
        for n in (0..=82).rev(){
            s=s.advance(n).unwrap();
            assert_eq!(s.recover_coordinates(),Some(r.clone()));
        }
    }
}

pub mod leech_lift_recovery {
    use super::affine_leech::{CoordinateRecord,encode};
    #[derive(Clone,Debug,PartialEq,Eq)]
    pub struct LiftRecord {
        pub parity:u8,
        pub message:u16,
        pub free:[i64;23],
        pub last:i64,
    }
    impl LiftRecord {
        fn offset(parity:u8,message:u16,free:&[i64;23])->Option<i128>{
            if parity>1{return None}
            let weight=encode(message)?.count_ones() as i128;
            // 24m+2wt+4sum(q)=4m mod 8.
            let base=20*parity as i128+2*weight;
            if base%4!=0{return None}
            Some((-base/4-free.iter().map(|&q|q as i128).sum::<i128>()).rem_euclid(2))
        }
        pub fn recover(x:&[i64;24])->Option<Self>{
            let r=CoordinateRecord::recover(x)?;
            let free:[i64;23]=r.lifts[..23].try_into().ok()?;
            let offset=Self::offset(r.parity,r.message,&free)?;
            let z=r.lifts[23] as i128-offset;
            if z%2!=0{return None}
            Some(Self{parity:r.parity,message:r.message,free,last:i64::try_from(z/2).ok()?})
        }
        pub fn synth(&self)->Option<[i64;24]>{
            let offset=Self::offset(self.parity,self.message,&self.free)?;
            let mut lifts=[0;24];
            lifts[..23].copy_from_slice(&self.free);
            lifts[23]=i64::try_from(2*self.last as i128+offset).ok()?;
            CoordinateRecord{parity:self.parity,message:self.message,lifts}.synth()
        }
    }
    #[cfg(test)]
    mod tests{
        use super::*;
        #[test]
        fn free_lift_roundtrip(){
            for message in 0..4096{
                for parity in 0..=1{
                    for last in [-17,0,19]{
                        let r=LiftRecord{parity,message,free:std::array::from_fn(|i|i as i64-11),last};
                        let x=r.synth().unwrap();
                        assert_eq!(LiftRecord::recover(&x),Some(r));
                    }
                }
            }
            for x in [[i64::MIN;24],[i64::MAX-3;24]]{
                assert_eq!(LiftRecord::recover(&x).unwrap().synth(),Some(x));
            }
        }
    }
}

// Inherit the verified affine movement; preserve anchor order for reversal.
pub fn leech_observation_path(mut b:[i64;24], anchors:&[[i64;24]]) -> Option<[i64;24]> {
    if !affine_leech::member(&b) { return None; }
    for a in anchors { b=affine_leech::third(a,&b)?; }
    Some(b)
}
pub fn leech_observation_reverse(mut b:[i64;24], anchors:&[[i64;24]]) -> Option<[i64;24]> {
    if !affine_leech::member(&b) { return None; }
    for a in anchors.iter().rev() { b=affine_leech::third(a,&b)?; }
    Some(b)
}
#[cfg(test)]
mod inherited_observation_tests {
    use super::*;
    #[test]
    fn changing_anchor_recovery() {
        let mut odd=[1i64;24]; odd[0]=-3;
        let anchors=[[0;24],odd,std::array::from_fn(|i|2*((affine_leech::encode(1).unwrap()>>i)&1) as i64)];
        for m in 0..4096 {
            let c=affine_leech::encode(m).unwrap();
            let b=std::array::from_fn(|i|2*((c>>i)&1) as i64);
            let end=leech_observation_path(b,&anchors).unwrap();
            assert_eq!(leech_observation_reverse(end,&anchors),Some(b));
        }
    }
}

impl LeechLock {
    pub fn recover_lifts(&self)->Option<leech_lift_recovery::LiftRecord>{
        leech_lift_recovery::LiftRecord::recover(&self.recover()?)
    }
    pub fn from_lifts(r:&leech_lift_recovery::LiftRecord)->Option<Self>{
        Self::new(&r.synth()?)
    }
}
#[cfg(test)]
mod leech_locked_lift_regression {
    use super::*;
    use super::leech_lift_recovery::LiftRecord;
    #[test]
    fn locked_lifts_all_horizons(){
        for (parity,message) in [(0,0),(1,0),(0,4095),(1,2731)]{
            let r=LiftRecord{parity,message,free:std::array::from_fn(|i|i as i64-11),last:-17};
            let mut s=LeechLock::from_lifts(&r).unwrap();
            for n in (0..=82).rev(){
                s=s.advance(n).unwrap();
                assert_eq!(s.recover_lifts(),Some(r.clone()));
            }
        }
        let bad=LiftRecord{parity:2,message:0,free:[0;23],last:0};
        assert!(LeechLock::from_lifts(&bad).is_none());
    }
}

pub mod leech_integer_basis {
    use super::affine_leech::member;
    const MASKS:[u32;11]=[7973,8559,17118,34236,68472,133589,265359,525883,1051766,2099145,4198290];
    // Columns of the integer Hermite basis in the existing sqrt(8) scaling.
    pub fn basis(j:usize)->[i64;24]{
        std::array::from_fn(|i| match j {
            0=>if i==0{8}else{0},
            1..=11=>if i==0||i==j{4}else{0},
            12..=22=>2*((MASKS[j-12]>>i)&1) as i64,
            23=>if i==0{5}else{1},
            _=>0
        })
    }
    pub fn recover(x:&[i64;24])->Option<[i128;24]>{
        if !member(x){return None}
        let mut r=x.map(i128::from);
        let mut c=[0;24];
        for j in (0..24).rev(){
            let v=basis(j);let d=v[j] as i128;
            if r[j]%d!=0{return None}
            c[j]=r[j]/d;
            for i in 0..=j{r[i]=r[i].checked_sub(c[j].checked_mul(v[i] as i128)?)?;}
        }
        (r==[0;24]).then_some(c)
    }
    pub fn synth(c:&[i128;24])->Option<[i64;24]>{
        let mut r=[0i128;24];
        for j in 0..24{let v=basis(j);for i in 0..24{
            r[i]=r[i].checked_add(c[j].checked_mul(v[i] as i128)?)?;
        }}
        let mut x=[0;24];for i in 0..24{x[i]=i64::try_from(r[i]).ok()?;}
        member(&x).then_some(x)
    }
    #[cfg(test)]mod tests{
        use super::*;
        use crate::leech_lift_recovery::LiftRecord;
        #[test]fn integer_basis_roundtrip(){
            let mut det=1i128;
            for j in 0..24{
                let v=basis(j);assert!(member(&v));assert!(v[j+1..].iter().all(|&z|z==0));
                det*=v[j] as i128;
                let mut e=[0;24];e[j]=1;assert_eq!(recover(&v),Some(e));
            }
            assert_eq!(det,1i128<<36);
            for message in 0..4096{for parity in 0..=1{
                let r=LiftRecord{parity,message,free:std::array::from_fn(|i|i as i64-11),last:-17};
                let x=r.synth().unwrap();let c=recover(&x).unwrap();assert_eq!(synth(&c),Some(x));
            }}
            for x in [[i64::MIN;24],[i64::MAX-3;24]]{assert_eq!(synth(&recover(&x).unwrap()),Some(x));}
            let c=std::array::from_fn(|i|i as i128-12);
            assert_eq!(recover(&synth(&c).unwrap()),Some(c));
        }
    }
}

impl LeechLock {
    pub fn from_coefficients(c:&[i128;24])->Option<Self>{
        Self::new(&leech_integer_basis::synth(c)?)
    }
    pub fn recover_coefficients(&self)->Option<[i128;24]>{
        leech_integer_basis::recover(&self.recover()?)
    }
}
#[cfg(test)]
mod leech_integer_lock_regression {
    use super::*;
    #[test]
    fn leech_integer_lock_horizons(){
        for c in [[0;24],std::array::from_fn(|i|i as i128-12),
            std::array::from_fn(|i|if i%2==0{31}else{-17})]{
            let mut s=LeechLock::from_coefficients(&c).unwrap();
            for n in (0..=82).rev(){
                s=s.advance(n).unwrap();
                assert_eq!(s.recover_coefficients(),Some(c));
            }
        }
        let mut invalid=[0;24];invalid[0]=i128::MAX;
        assert!(LeechLock::from_coefficients(&invalid).is_none());
    }
}

#[cfg(test)]
mod leech_span_certificate {
    use super::{leech_integer_basis as basis,leech_lift_recovery::LiftRecord};
    #[test]
    fn finite_cosets_and_lift_generators(){
        // Every valid lift record is its zero-parameter representative
        // plus an integer combination of these 24 homogeneous generators.
        for j in 0..24{
            let mut r=LiftRecord{parity:0,message:0,free:[0;23],last:0};
            if j<23{r.free[j]=1;}else{r.last=1;}
            let x=r.synth().unwrap();
            assert_eq!(basis::synth(&basis::recover(&x).unwrap()),Some(x));
        }
        // For free coordinates, use 4(e_j-e_23); final generator 8e_23.
        for j in 0..23{
            let mut x=[0;24];x[j]=4;x[23]=-4;
            assert_eq!(basis::synth(&basis::recover(&x).unwrap()),Some(x));
        }
        for message in 0..4096{
            for parity in 0..=1{
                let r=LiftRecord{parity,message,free:[0;23],last:0};
                let x=r.synth().unwrap();
                assert_eq!(basis::synth(&basis::recover(&x).unwrap()),Some(x));
            }
        }
    }
}

pub mod leech_gram_certificate {
    use super::leech_integer_basis::basis;
    pub fn gram()->Option<[[i64;24];24]>{
        let mut g=[[0;24];24];
        for i in 0..24{for j in 0..24{
            let a=basis(i);let b=basis(j);
            let dot:i64=a.iter().zip(b.iter()).map(|(x,y)|x*y).sum();
            if dot%8!=0{return None}
            g[i][j]=dot/8;
        }}
        Some(g)
    }
    #[cfg(test)]mod tests{
        use super::*;
        #[test]fn integral_even_gram(){
            let g=gram().unwrap();
            for i in 0..24{
                assert!(g[i][i]>0 && g[i][i]%2==0);
                for j in 0..24{assert_eq!(g[i][j],g[j][i]);}
            }
            // Exact fraction-free determinant, with positive leading minors.
            let mut a=g.map(|row|row.map(i128::from));
            let mut prev=1i128;
            for k in 0..23{
                let pivot=a[k][k];assert!(pivot>0);
                for i in k+1..24{for j in k+1..24{
                    let n=a[i][j]*pivot-a[i][k]*a[k][j];
                    assert_eq!(n%prev,0);a[i][j]=n/prev;
                }}
                for i in k+1..24{a[i][k]=0;}
                prev=pivot;
            }
            assert_eq!(a[23][23],1);
        }
    }
}

#[cfg(test)]
mod leech_minimum_certificate {
    use super::affine_leech::{member,encode};
    #[test]
    fn rootless_scaled_norm(){
        // Odd coordinates have squared norm >=24; norm 24 would
        // require all entries +/-1. Their residue word has weight
        // divisible by four, so their sum is 0 mod 8, not 4.
        for m in 0..4096 {
            let w=encode(m).unwrap().count_ones();
            assert!([0,8,12,16,24].contains(&w));
            assert_eq!((24i64-2*w as i64).rem_euclid(8),0);
        }
        // Even nonzero codeword requires >=8 entries of abs >=2.
        // Zero codeword: multiples of four; one +/-4 is excluded
        // by the coordinate sum condition.
        for i in 0..24 {for sign in [-4,4]{
            let mut x=[0;24];x[i]=sign;assert!(!member(&x));
        }}
        let mut witness=[0;24];witness[0]=4;witness[1]=-4;
        assert!(member(&witness));
        assert_eq!(witness.iter().map(|x|x*x).sum::<i64>(),32);
        // Odd norm below 32 is necessarily 24, since changing
        // any absolute coordinate from 1 to 3 adds eight.
    }
}

pub mod unary_occurrence {
    use super::{GuardedLockedState,Relation,Error};
    #[derive(Clone,Debug,PartialEq,Eq)]
    pub struct Occurrence {pub root:usize,pub path:Vec<usize>,pub label:u64}
    #[derive(Clone)]
    pub struct History {
        anchor:GuardedLockedState,
        initial:Vec<Occurrence>,
        layers:Vec<Vec<Occurrence>>,
        events:Vec<Vec<ReplacementEvent>>,
    }
    #[derive(Clone,Debug,PartialEq,Eq)]
    pub struct ReplacementEvent {pub generation:usize,pub parent:Occurrence,pub children:Vec<Occurrence>}
    impl History {
        pub fn new(anchor:GuardedLockedState,labels:&[u64])->Self{
            let initial=labels.iter().enumerate().map(|(root,&label)|Occurrence{root,path:vec![],label}).collect::<Vec<_>>();
            Self{anchor,initial:initial.clone(),layers:vec![initial],events:vec![]}
        }
        pub fn relation(&self)->&Relation{self.anchor.relation()}
        pub fn current(&self)->&[Occurrence]{self.layers.last().unwrap()}
        pub fn step(&self,input:u64,output:&[u64],budget:usize)->Result<Self,Error>{
            let mut count=0usize;
            for o in self.current(){count=count.checked_add(if o.label==input{output.len()}else{1}).ok_or(Error::Budget)?;}
            if count>budget{return Err(Error::Budget)}
            let mut next=Vec::with_capacity(count);
            let mut events=Vec::new();
            for o in self.current(){
                if o.label==input{
                    let start=next.len();
                    for (i,&label) in output.iter().enumerate(){
                        let mut child=o.clone();child.path.push(i);child.label=label;next.push(child);
                    }
                    events.push(ReplacementEvent{generation:self.layers.len(),parent:o.clone(),children:next[start..].to_vec()});
                }else{next.push(o.clone());}
            }
            let mut h=self.clone();h.layers.push(next);h.events.push(events);Ok(h)
        }
        pub fn rewind(&self)->Option<Self>{
            if self.layers.len()==1{return None}
            let mut h=self.clone();h.layers.pop();h.events.pop();Some(h)
        }
        pub fn events(&self)->&[Vec<ReplacementEvent>]{&self.events}
        // None allocates a fresh vertex for this output occurrence.
        // Some(label) retains the specified vertex.
        pub fn step_fresh(&self,input:u64,output:&[Option<u64>],budget:usize)->Result<Self,Error>{
            let mut used:std::collections::BTreeSet<u64>=self.layers.iter().flatten().map(|o|o.label).collect();
            used.extend(output.iter().flatten().copied());
            let mut cursor=0u64;
            let mut count=0usize;
            for o in self.current(){count=count.checked_add(if o.label==input{output.len()}else{1}).ok_or(Error::Budget)?;}
            if count>budget{return Err(Error::Budget)}
            let mut next=Vec::with_capacity(count);
            let mut events=Vec::new();
            for o in self.current(){
                if o.label!=input{next.push(o.clone());continue}
                let start=next.len();
                for (i,label) in output.iter().enumerate(){
                    let label=match label{
                        Some(v)=>*v,
                        None=>{
                            while used.contains(&cursor){cursor=cursor.checked_add(1).ok_or(Error::Budget)?;}
                            used.insert(cursor);cursor
                        }
                    };
                    let mut child=o.clone();child.path.push(i);child.label=label;next.push(child);
                }
                events.push(ReplacementEvent{generation:self.layers.len(),parent:o.clone(),children:next[start..].to_vec()});
            }
            let mut h=self.clone();h.layers.push(next);h.events.push(events);Ok(h)
        }
        // Under unary incidence semantics labels identify vertices; no edge joins distinct vertices.
        pub fn unary_components(&self)->usize{
            self.current().iter().map(|o|o.label).collect::<std::collections::BTreeSet<_>>().len()
        }
        pub fn advance_anchor(&self,n:usize)->Result<Self,Error>{
            Ok(Self{anchor:self.anchor.advance(n)?,..self.clone()})
        }
        pub fn initial(&self)->&[Occurrence]{&self.initial}
    }
    #[cfg(test)]mod tests{
        use super::*;
        use crate::{Carrier,endpoint_word};
        #[test]fn duplication_and_history(){
            let root=Relation::from([(1,2)]);
            let anchor=GuardedLockedState::new(root.clone(),root.clone(),Carrier::new(82,root.iter().map(|&p|endpoint_word(p)).collect()).unwrap()).unwrap();
            let mut h=History::new(anchor,&[7,7]);
            for t in 1..=8{
                h=h.step(7,&[7,7],512).unwrap();
                assert_eq!(h.current().len(),2usize<<t);
                assert_eq!(h.relation(),&root);
                let ids:std::collections::BTreeSet<_>=h.current().iter().map(|o|(o.root,&o.path)).collect();
                assert_eq!(ids.len(),h.current().len());
            }
            assert!(h.step(7,&[7,7],512).is_err());
            h=h.advance_anchor(0).unwrap();
            for t in (0..8).rev(){h=h.rewind().unwrap();assert_eq!(h.current().len(),2usize<<t);}
            assert_eq!(h.current(),h.initial());assert_eq!(h.relation(),&root);
        }
    }
}

#[cfg(test)]
mod unary_event_regression {
    use super::*;
    use crate::unary_occurrence::History;
    #[test]
    fn event_identity_and_incidence(){
        let root=Relation::from([(1,2)]);
        let anchor=GuardedLockedState::new(root.clone(),root.clone(),Carrier::new(82,root.iter().map(|&p|endpoint_word(p)).collect()).unwrap()).unwrap();
        let h=History::new(anchor,&[7,7,8]);
        assert_eq!(h.unary_components(),2);
        let a=h.step(7,&[7,7],10).unwrap();
        assert_eq!(a.events()[0].len(),2);
        assert_eq!(a.unary_components(),2);
        let b=a.step(7,&[],10).unwrap();
        assert_eq!(b.events()[1].len(),4);
        assert!(b.events()[1].iter().all(|e|e.generation==2&&e.children.is_empty()));
        assert_eq!(b.unary_components(),1);
        assert_eq!(b.rewind().unwrap().events(),a.events());
        assert_eq!(b.relation(),&root);
    }
}

#[cfg(test)]
mod unary_fresh_regression {
    use super::*;
    use crate::unary_occurrence::History;
    #[test]
    fn fresh_vertices_and_replay(){
        let root=Relation::from([(1,2)]);
        let anchor=GuardedLockedState::new(root.clone(),root.clone(),Carrier::new(82,root.iter().map(|&p|endpoint_word(p)).collect()).unwrap()).unwrap();
        let h=History::new(anchor,&[7,7,0]);
        let a=h.step_fresh(7,&[Some(7),None],10).unwrap();
        assert_eq!(a.current().len(),5);assert_eq!(a.unary_components(),4);
        let b=a.step_fresh(7,&[Some(7),None],10).unwrap();
        assert_eq!(b.current().len(),7);assert_eq!(b.unary_components(),6);
        assert_eq!(b.rewind().unwrap().step_fresh(7,&[Some(7),None],10).unwrap().current(),b.current());
        assert_eq!(b.relation(),&root);
        assert!(b.step_fresh(7,&[None,None],1).is_err());
    }
}

pub mod binary_occurrence {
    use super::{GuardedLockedState,Relation,Error};
    use std::collections::{BTreeMap,BTreeSet};
    #[derive(Clone,Debug,PartialEq,Eq)]
    pub struct Occurrence {pub root:usize,pub path:Vec<usize>,pub pair:(u64,u64)}
    #[derive(Clone,Copy,Debug,PartialEq,Eq)]
    pub enum Vertex {A,B,Fresh(usize)}
    #[derive(Clone,Debug,PartialEq,Eq)]
    pub struct Event {pub generation:usize,pub parent:Occurrence,pub children:Vec<Occurrence>}
    #[derive(Clone)]
    pub struct History {anchor:GuardedLockedState,layers:Vec<Vec<Occurrence>>,events:Vec<Vec<Event>>}
    impl History {
        pub fn new(anchor:GuardedLockedState,pairs:&[(u64,u64)])->Self{
            Self{anchor,layers:vec![pairs.iter().enumerate().map(|(root,&pair)|Occurrence{root,path:vec![],pair}).collect()],events:vec![]}
        }
        pub fn relation(&self)->&Relation{self.anchor.relation()}
        pub fn current(&self)->&[Occurrence]{self.layers.last().unwrap()}
        pub fn events(&self)->&[Vec<Event>]{&self.events}
        pub fn step(&self,output:&[(Vertex,Vertex)],budget:usize)->Result<Self,Error>{
            let count=self.current().len().checked_mul(output.len()).ok_or(Error::Budget)?;
            if count>budget{return Err(Error::Budget)}
            let mut used:BTreeSet<u64>=self.layers.iter().flatten().flat_map(|o|[o.pair.0,o.pair.1]).collect();
            let mut cursor=0u64;
            let mut next=Vec::with_capacity(count);
            let mut events=Vec::new();
            for o in self.current(){
                let mut fresh=BTreeMap::new();
                let mut resolve=|v:Vertex|->Result<u64,Error>{
                    match v{
                        Vertex::A=>Ok(o.pair.0),Vertex::B=>Ok(o.pair.1),
                        Vertex::Fresh(k)=>{
                            if let Some(&x)=fresh.get(&k){return Ok(x)}
                            while used.contains(&cursor){cursor=cursor.checked_add(1).ok_or(Error::Budget)?;}
                            used.insert(cursor);fresh.insert(k,cursor);Ok(cursor)
                        }
                    }
                };
                let start=next.len();
                for (i,&(a,b)) in output.iter().enumerate(){
                    let mut child=o.clone();child.path.push(i);child.pair=(resolve(a)?,resolve(b)?);next.push(child);
                }
                events.push(Event{generation:self.layers.len(),parent:o.clone(),children:next[start..].to_vec()});
            }
            let mut h=self.clone();h.layers.push(next);h.events.push(events);Ok(h)
        }
        pub fn rewind(&self)->Option<Self>{
            if self.layers.len()==1{return None}
            let mut h=self.clone();h.layers.pop();h.events.pop();Some(h)
        }
        pub fn advance_anchor(&self,n:usize)->Result<Self,Error>{
            Ok(Self{anchor:self.anchor.advance(n)?,..self.clone()})
        }
    }
    #[cfg(test)]mod tests{
        use super::*;
        use crate::{Carrier,endpoint_word};
        #[test]fn binary_subdivision_history(){
            use Vertex::*;
            let root=Relation::from([(1,2)]);
            let anchor=GuardedLockedState::new(root.clone(),root.clone(),Carrier::new(82,root.iter().map(|&p|endpoint_word(p)).collect()).unwrap()).unwrap();
            let h=History::new(anchor,&[(1,2),(1,2)]);
            let a=h.step(&[(A,Fresh(0)),(Fresh(0),B)],4).unwrap();
            assert_eq!(a.current().len(),4);
            assert_eq!(a.current()[0].pair.1,a.current()[1].pair.0);
            assert_ne!(a.current()[0].pair.1,a.current()[2].pair.1);
            assert_eq!(a.events()[0].len(),2);
            let b=a.step(&[(A,Fresh(0)),(Fresh(0),B)],8).unwrap().advance_anchor(0).unwrap();
            assert_eq!(b.current().len(),8);
            assert_eq!(b.relation(),&root);
            assert_eq!(b.rewind().unwrap().current(),a.current());
            assert_eq!(b.rewind().unwrap().step(&[(A,Fresh(0)),(Fresh(0),B)],8).unwrap().current(),b.current());
            assert!(b.step(&[(A,B),(B,A)],8).is_err());
        }
    }
}

pub mod binary_topology {
    use super::binary_occurrence::Occurrence;
    use std::collections::{BTreeMap,BTreeSet};
    #[derive(Debug,PartialEq,Eq)]
    pub struct Topology {
        pub vertices:usize,pub edges:usize,pub components:usize,
        pub cycle_rank:usize,pub branching_vertices:usize,
    }
    pub fn classify(edges:&[Occurrence])->Topology{
        let mut adj:BTreeMap<u64,Vec<u64>>=BTreeMap::new();
        for e in edges{
            let(a,b)=e.pair;
            adj.entry(a).or_default().push(b);
            adj.entry(b).or_default().push(a);
        }
        let mut seen=BTreeSet::new();let mut components=0;
        for &v in adj.keys(){
            if seen.contains(&v){continue}
            components+=1;
            let mut stack=vec![v];
            while let Some(u)=stack.pop(){
                if seen.insert(u){stack.extend(adj[&u].iter().copied());}
            }
        }
        Topology{vertices:adj.len(),edges:edges.len(),components,
            cycle_rank:edges.len()+components-adj.len(),
            branching_vertices:adj.values().filter(|v|v.len()>2).count()}
    }
    #[cfg(test)]
    mod tests{
        use super::*;
        use crate::{binary_occurrence::{History,Vertex::*},GuardedLockedState,Relation,Carrier,endpoint_word};
        #[test]fn binary_topology_subdivision(){
            let root=Relation::from([(1,2)]);
            let anchor=GuardedLockedState::new(root.clone(),root.clone(),Carrier::new(82,root.iter().map(|&p|endpoint_word(p)).collect()).unwrap()).unwrap();
            for (pairs,components,rank,branch) in [
                (vec![(1,2)],1,0,0),
                (vec![(1,2),(2,3),(3,1)],1,1,0),
                (vec![(1,2),(1,3),(1,4)],1,0,1),
                (vec![(1,2),(3,4)],2,0,0),
                (vec![(1,2),(1,2)],1,1,0),
                (vec![(1,1)],1,1,0)]{
                let mut h=History::new(anchor.clone(),&pairs);
                for _ in 0..4{
                    let t=classify(h.current());
                    assert_eq!((t.components,t.cycle_rank,t.branching_vertices),(components,rank,branch));
                    h=h.step(&[(A,Fresh(0)),(Fresh(0),B)],256).unwrap();
                }
                assert_eq!(h.relation(),&root);
            }
        }
    }
}

impl binary_occurrence::History {
    pub fn directed_reachability(&self)->BTreeSet<(u64,u64)>{
        let mut adj=std::collections::BTreeMap::<u64,Vec<u64>>::new();
        for o in self.current(){let(a,b)=o.pair;adj.entry(a).or_default().push(b);adj.entry(b).or_default();}
        let mut reach=BTreeSet::new();
        for &a in adj.keys(){
            let mut seen=BTreeSet::new();
            let mut stack=adj[&a].clone();
            while let Some(b)=stack.pop(){
                if seen.insert(b){reach.insert((a,b));stack.extend(adj[&b].iter().copied());}
            }
        }
        reach
    }
}
#[cfg(test)]
mod binary_directed_regression {
    use super::*;
    use binary_occurrence::{History,Vertex::*};
    #[test]
    fn directed_subdivision_and_reversal(){
        let root=Relation::from([(1,2)]);
        let anchor=GuardedLockedState::new(root.clone(),root.clone(),Carrier::new(82,root.iter().map(|&p|endpoint_word(p)).collect()).unwrap()).unwrap();
        for pairs in [vec![(1,2),(2,3)],vec![(1,2),(2,1)],vec![(1,1)],vec![(1,2),(3,4)],vec![(1,2),(1,2)]] {
            let h=History::new(anchor.clone(),&pairs);
            let vertices:BTreeSet<_>=pairs.iter().flat_map(|&(a,b)|[a,b]).collect();
            let original=h.directed_reachability();
            let s=h.step(&[(A,Fresh(0)),(Fresh(0),B)],64).unwrap();
            let restricted=s.directed_reachability().into_iter().filter(|(a,b)|vertices.contains(a)&&vertices.contains(b)).collect::<BTreeSet<_>>();
            assert_eq!(original,restricted);
            let reverse=h.step(&[(B,A)],64).unwrap();
            assert_eq!(reverse.directed_reachability(),original.iter().map(|&(a,b)|(b,a)).collect());
            assert_eq!(s.rewind().unwrap().directed_reachability(),original);
            assert_eq!(s.relation(),&root);
        }
    }
}

#[cfg(test)]
mod binary_topology_change_regression {
    use super::*;
    use binary_occurrence::{History,Vertex::*};
    use binary_topology::classify;
    #[test]
    fn topology_changes_and_recovery(){
        let root=Relation::from([(1,2)]);
        let anchor=GuardedLockedState::new(root.clone(),root.clone(),Carrier::new(82,root.iter().map(|&p|endpoint_word(p)).collect()).unwrap()).unwrap();
        let h=History::new(anchor,&[(1,2)]);
        let cases:Vec<(Vec<(binary_occurrence::Vertex,binary_occurrence::Vertex)>,(usize,usize,usize,usize,usize))>=vec![
            (vec![(A,B),(A,B)],(2,2,1,1,0)),
            (vec![],(0,0,0,0,0)),
            (vec![(A,B),(A,Fresh(0)),(A,Fresh(1))],(4,3,1,0,1)),
            (vec![(A,B),(Fresh(0),Fresh(1))],(4,2,2,0,0)),
            (vec![(A,B),(B,Fresh(0)),(Fresh(0),A)],(3,3,1,1,0))
        ];
        for (rule,expected) in cases{
            let s=h.step(&rule,16).unwrap();
            let t=classify(s.current());
            assert_eq!((t.vertices,t.edges,t.components,t.cycle_rank,t.branching_vertices),expected);
            assert_eq!(s.events()[0][0].children,s.current());
            assert_eq!(s.rewind().unwrap().current(),h.current());
            assert_eq!(s.relation(),&root);
        }
    }
}

pub mod ternary_occurrence {
    use super::{GuardedLockedState,Relation,Error};
    use std::collections::{BTreeMap,BTreeSet};
    #[derive(Clone,Debug,PartialEq,Eq)]
    pub struct Occurrence {pub root:usize,pub path:Vec<usize>,pub triple:[u64;3]}
    #[derive(Clone,Copy,Debug,PartialEq,Eq)]
    pub enum Vertex {A,B,C,Fresh(usize)}
    #[derive(Clone,Debug,PartialEq,Eq)]
    pub struct Event {pub generation:usize,pub parent:Occurrence,pub children:Vec<Occurrence>}
    #[derive(Clone)]
    pub struct History {anchor:GuardedLockedState,layers:Vec<Vec<Occurrence>>,events:Vec<Vec<Event>>}
    impl History {
        pub fn new(anchor:GuardedLockedState,triples:&[[u64;3]])->Self{
            Self{anchor,layers:vec![triples.iter().enumerate().map(|(root,&triple)|Occurrence{root,path:vec![],triple}).collect()],events:vec![]}
        }
        pub fn relation(&self)->&Relation{self.anchor.relation()}
        pub fn current(&self)->&[Occurrence]{self.layers.last().unwrap()}
        pub fn events(&self)->&[Vec<Event>]{&self.events}
        pub fn step(&self,pattern:[usize;3],output:&[[Vertex;3]],budget:usize)->Result<Self,Error>{
            let matches=|o:&Occurrence|(0..3).all(|i|(0..3).all(|j|pattern[i]!=pattern[j]||o.triple[i]==o.triple[j]));
            let mut count=0usize;
            for o in self.current(){count=count.checked_add(if matches(o){output.len()}else{1}).ok_or(Error::Budget)?;}
            if count>budget{return Err(Error::Budget)}
            let mut used:BTreeSet<u64>=self.layers.iter().flatten().flat_map(|o|o.triple).collect();
            let mut cursor=0u64;let mut next=Vec::with_capacity(count);let mut events=Vec::new();
            for o in self.current(){
                if !matches(o){next.push(o.clone());continue}
                let mut fresh=BTreeMap::new();
                let mut resolve=|v:Vertex|->Result<u64,Error>{
                    match v{
                        Vertex::A=>Ok(o.triple[0]),Vertex::B=>Ok(o.triple[1]),Vertex::C=>Ok(o.triple[2]),
                        Vertex::Fresh(k)=>{
                            if let Some(&x)=fresh.get(&k){return Ok(x)}
                            while used.contains(&cursor){cursor=cursor.checked_add(1).ok_or(Error::Budget)?;}
                            used.insert(cursor);fresh.insert(k,cursor);Ok(cursor)
                        }
                    }
                };
                let start=next.len();
                for (i,&[a,b,c]) in output.iter().enumerate(){
                    let mut child=o.clone();child.path.push(i);child.triple=[resolve(a)?,resolve(b)?,resolve(c)?];next.push(child);
                }
                events.push(Event{generation:self.layers.len(),parent:o.clone(),children:next[start..].to_vec()});
            }
            let mut h=self.clone();h.layers.push(next);h.events.push(events);Ok(h)
        }
        pub fn rewind(&self)->Option<Self>{
            if self.layers.len()==1{return None}
            let mut h=self.clone();h.layers.pop();h.events.pop();Some(h)
        }
        pub fn advance_anchor(&self,n:usize)->Result<Self,Error>{
            Ok(Self{anchor:self.anchor.advance(n)?,..self.clone()})
        }
    }
    #[cfg(test)]mod tests{
        use super::*;
        use crate::{Carrier,endpoint_word};
        #[test]fn ternary_match_and_history(){
            use Vertex::*;
            let root=Relation::from([(1,2)]);
            let anchor=GuardedLockedState::new(root.clone(),root.clone(),Carrier::new(82,root.iter().map(|&p|endpoint_word(p)).collect()).unwrap()).unwrap();
            let h=History::new(anchor,&[[1,1,2],[1,2,3],[1,1,2]]);
            let rule=[[A,B,Fresh(0)],[Fresh(0),B,C]];
            let a=h.step([0,0,1],&rule,5).unwrap();
            assert_eq!(a.current().len(),5);
            assert_eq!(a.events()[0].len(),2);
            assert_eq!(a.current()[0].triple[2],a.current()[1].triple[0]);
            assert_ne!(a.current()[0].triple[2],a.current()[3].triple[2]);
            assert_eq!(a.current()[2],h.current()[1]);
            let b=a.advance_anchor(0).unwrap();
            assert_eq!(b.relation(),&root);
            assert_eq!(b.rewind().unwrap().current(),h.current());
            assert_eq!(b.rewind().unwrap().step([0,0,1],&rule,5).unwrap().current(),b.current());
            assert!(h.step([0,0,1],&rule,4).is_err());
        }
    }
}

#[cfg(test)]
mod ternary_growth_regression {
    use super::*;
    use ternary_occurrence::{History,Vertex::*};
    #[test]
    fn ternary_linear_and_exponential_growth(){
        let root=Relation::from([(1,2)]);
        let anchor=GuardedLockedState::new(root.clone(),root.clone(),Carrier::new(82,root.iter().map(|&p|endpoint_word(p)).collect()).unwrap()).unwrap();
        let mut linear=History::new(anchor.clone(),&[[1,1,2]]);
        let mut exponential=History::new(anchor,&[[1,2,3]]);
        for t in 1..=8{
            linear=linear.step([0,0,1],&[[A,A,C],[A,Fresh(0),C]],256).unwrap();
            exponential=exponential.step([0,1,2],&[[A,B,C],[A,B,Fresh(0)]],256).unwrap();
            assert_eq!(linear.current().len(),t+1);
            assert_eq!(exponential.current().len(),1usize<<t);
            assert_eq!(linear.events().last().unwrap().len(),1);
            assert_eq!(linear.relation(),&root);
            assert_eq!(exponential.relation(),&root);
        }
        for t in (0..8).rev(){
            linear=linear.rewind().unwrap();
            exponential=exponential.rewind().unwrap();
            assert_eq!(linear.current().len(),t+1);
            assert_eq!(exponential.current().len(),1usize<<t);
        }
    }
}

#[cfg(test)]
mod ternary_quadratic_fibonacci {
    use super::*;
    use ternary_occurrence::{History,Vertex::*};
    #[test]
    fn scheduled_growth(){
        let root=Relation::from([(1,2)]);
        let anchor=GuardedLockedState::new(root.clone(),root.clone(),Carrier::new(82,root.iter().map(|&p|endpoint_word(p)).collect()).unwrap()).unwrap();
        // Two staged rules: first grow the active population, then
        // emit one inert occurrence per active occurrence.
        let mut q=History::new(anchor.clone(),&[[1,1,1]]);
        let _=anchor;
        for t in 1..=8{
            q=q.step([0,0,0],&[[A,A,A],[A,A,Fresh(0)]],1024).unwrap();
            q=q.step([0,0,1],&[[A,B,C],[A,Fresh(0),C]],1024).unwrap();
            // All-equal occurrences also match the second rule;
            // their extra output becomes inert, and the original stays active.
            assert_eq!(q.current().len(),1+t*(t+3)/2+t);
            assert_eq!(q.relation(),&root);
        }
    }
}

#[cfg(test)]
mod ternary_fibonacci_regression {
    use super::*;
    use ternary_occurrence::{History,Vertex::*};
    #[test]
    fn fibonacci_occurrence_growth(){
        let root=Relation::from([(1,2)]);
        let anchor=GuardedLockedState::new(root.clone(),root.clone(),Carrier::new(82,root.iter().map(|&p|endpoint_word(p)).collect()).unwrap()).unwrap();
        // AAB -> ABA + ABB; ABB -> AAB; ABA -> ABB.
        // At macrostep boundaries only AAB and ABB occur.
        let mut h=History::new(anchor,&[[1,1,2]]);
        let (mut a,mut b)=(1usize,0usize);
        for _ in 0..9{
            let before=h.current().to_vec();
            h=h.step([0,0,1],&[[A,C,A],[A,C,C]],256).unwrap();
            h=h.step([0,1,1],&[[A,A,B]],256).unwrap();
            h=h.step([0,1,0],&[[A,B,B]],256).unwrap();
            (a,b)=(a+b,a);
            let active=h.current().iter().filter(|o|o.triple[0]==o.triple[1]&&o.triple[1]!=o.triple[2]).count();
            let dormant=h.current().iter().filter(|o|o.triple[1]==o.triple[2]&&o.triple[0]!=o.triple[1]).count();
            assert_eq!((active,dormant,h.current().len()),(a,b,a+b));
            assert_eq!(h.rewind().unwrap().rewind().unwrap().rewind().unwrap().current(),before.as_slice());
            assert_eq!(h.relation(),&root);
        }
    }
}

#[cfg(test)]
mod ternary_recursive_triangle {
    use super::*;
    use ternary_occurrence::{History,Vertex::*};
    #[test]
    fn recursive_triangle_incidence(){
        let root=Relation::from([(1,2)]);
        let anchor=GuardedLockedState::new(root.clone(),root.clone(),Carrier::new(82,root.iter().map(|&p|endpoint_word(p)).collect()).unwrap()).unwrap();
        let mut h=History::new(anchor,&[[1,2,3]]);
        let rule=[[A,Fresh(0),Fresh(2)],[Fresh(0),B,Fresh(1)],[Fresh(2),Fresh(1),C]];
        for t in 1..=6u32{
            let prior=h.current().to_vec();
            h=h.step([0,1,2],&rule,729).unwrap();
            let vertices:BTreeSet<_>=h.current().iter().flat_map(|o|o.triple).collect();
            assert_eq!(h.current().len(),3usize.pow(t));
            assert_eq!(vertices.len(),(3usize.pow(t+1)+3)/2);
            for e in h.events().last().unwrap(){
                let [a,b,c]=e.parent.triple;
                let x=e.children[0].triple;let y=e.children[1].triple;let z=e.children[2].triple;
                assert_eq!([x[0],y[1],z[2]],[a,b,c]);
                assert_eq!(x[1],y[0]);assert_eq!(y[2],z[1]);assert_eq!(z[0],x[2]);
                assert_eq!([x[1],y[2],z[0]].into_iter().collect::<BTreeSet<_>>().len(),3);
            }
            assert_eq!(h.rewind().unwrap().current(),prior.as_slice());
            assert_eq!(h.relation(),&root);
        }
    }
}

pub mod ternary_rule_count {
    // Canonical labels in first-occurrence order; quotient by RHS permutations.
    pub fn count_two_outputs()->usize{
        fn visit(w:&mut [u8;9],i:usize,next:u8,total:&mut usize){
            if i==9{
                let shares=|a:usize,b:usize|w[a..a+3].iter().any(|x|w[b..b+3].contains(x));
                let (a,b,c)=(shares(0,3),shares(0,6),shares(3,6));
                if !(a&&b||a&&c||b&&c){return}
                let mut swapped=*w;
                for j in 0..3{swapped.swap(3+j,6+j);}
                let mut map=[u8::MAX;9];let mut n=0;
                for x in &mut swapped{let k=*x as usize;if map[k]==u8::MAX{map[k]=n;n+=1;}*x=map[k];}
                if *w<=swapped{*total+=1;}
                return
            }
            for x in 0..=next{w[i]=x;visit(w,i+1,next.max(x+1),total);}
        }
        let mut total=0;visit(&mut [0;9],1,1,&mut total);total
    }
    #[test]fn ternary_two_output_enumeration(){
        assert_eq!(count_two_outputs(),9373);
    }
}

pub mod ternary_three_rule_count {
    pub fn count()->usize{
        const PERMS:[[usize;3];5]=[[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]];
        fn visit(w:&mut [u8;12],i:usize,next:u8,total:&mut usize){
            if i==12{
                let mut reached=1u8;
                for _ in 0..3{
                    for a in 0..4{
                        if reached&(1<<a)==0{continue}
                        for b in 1..4{
                            if w[3*a..3*a+3].iter().any(|x|w[3*b..3*b+3].contains(x)){reached|=1<<b;}
                        }
                    }
                }
                if reached!=15{return}
                for p in PERMS{
                    let mut v=*w;
                    for j in 0..3{v[3+3*j..6+3*j].copy_from_slice(&w[3+3*p[j]..6+3*p[j]]);}
                    let mut map=[u8::MAX;12];let mut n=0;
                    for x in &mut v{let k=*x as usize;if map[k]==u8::MAX{map[k]=n;n+=1;}*x=map[k];}
                    if v<*w{return}
                }
                *total+=1;return
            }
            for x in 0..=next{w[i]=x;visit(w,i+1,next.max(x+1),total);}
        }
        let mut total=0;visit(&mut [0;12],1,1,&mut total);total
    }
    #[test]fn ternary_three_output_enumeration(){assert_eq!(count(),637568);}
}

pub mod binary_multi_input {
    use super::{GuardedLockedState,Relation,Error};
    use std::collections::{BTreeMap,BTreeSet};
    #[derive(Clone,Debug,PartialEq,Eq)]
    pub struct Edge<const N:usize=2>{pub id:usize,pub pair:[u64;N]}
    #[derive(Clone,Debug,PartialEq,Eq)]
    pub struct Event<const N:usize=2>{pub inputs:Vec<Edge<N>>,pub outputs:Vec<Edge<N>>}
    #[derive(Clone)]
    pub struct History<const N:usize=2>{anchor:GuardedLockedState,edges:Vec<Edge<N>>,next:usize,used:BTreeSet<u64>,prior:Option<Box<History<N>>>,event:Option<Event<N>>}
    impl<const N:usize> History<N>{
        pub fn new(anchor:GuardedLockedState,pairs:&[[u64;N]])->Self{
            Self{anchor,edges:pairs.iter().enumerate().map(|(id,&pair)|Edge{id,pair}).collect(),next:pairs.len(),used:pairs.iter().flatten().copied().collect(),prior:None,event:None}
        }
        pub fn current(&self)->&[Edge<N>]{&self.edges}
        pub fn relation(&self)->&Relation{self.anchor.relation()}
        pub fn event(&self)->Option<&Event<N>>{self.event.as_ref()}
        pub fn matches(&self,lhs:[[usize;N];2])->Vec<[usize;2]>{
            let mut result=Vec::new();
            for a in &self.edges{for b in &self.edges{
                if a.id==b.id{continue}
                let mut env=BTreeMap::new();
                if lhs.into_iter().flatten().zip(a.pair.into_iter().chain(b.pair)).all(|(k,v)|env.insert(k,v).map_or(true,|old|old==v)){
                    result.push([a.id,b.id]);
                }
            }}
            result
        }
        pub fn apply(&self,lhs:[[usize;N];2],rhs:&[[usize;N]],ids:[usize;2],budget:usize)->Result<Self,Error>{
            self.apply_many(&lhs,rhs,&ids,budget)
        }
        pub fn apply_many(&self,lhs:&[[usize;N]],rhs:&[[usize;N]],ids:&[usize],budget:usize)->Result<Self,Error>{
            if N==0||lhs.is_empty()||lhs.len()!=ids.len()||ids.iter().collect::<BTreeSet<_>>().len()!=ids.len(){return Err(Error::InvalidRelation)}
            let inputs:Vec<Edge<N>>=ids.iter().map(|id|self.edges.iter().find(|e|e.id==*id).cloned().ok_or(Error::InvalidRelation)).collect::<Result<_,_>>()?;
            let mut env=BTreeMap::new();
            for (k,v) in lhs.iter().flatten().copied().zip(inputs.iter().flat_map(|e|e.pair)){
                if env.insert(k,v).is_some_and(|old|old!=v){return Err(Error::InvalidRelation)}
            }
            if self.edges.len().checked_sub(ids.len()).and_then(|n|n.checked_add(rhs.len())).ok_or(Error::Budget)?>budget{return Err(Error::Budget)}
            let mut used=self.used.clone();let mut cursor=0u64;
            let mut outputs=Vec::new();let mut next=self.next;
            for pair in rhs{
                let mut values=[0;N];
                for (i,&k) in pair.iter().enumerate(){
                    values[i]=if let Some(&v)=env.get(&k){v}else{
                        while used.contains(&cursor){cursor=cursor.checked_add(1).ok_or(Error::Budget)?;}
                        used.insert(cursor);env.insert(k,cursor);cursor
                    };
                }
                outputs.push(Edge{id:next,pair:values});next=next.checked_add(1).ok_or(Error::Budget)?;
            }
            let mut edges:Vec<_>=self.edges.iter().filter(|e|!ids.contains(&e.id)).cloned().collect();
            edges.extend(outputs.iter().cloned());
            Ok(Self{anchor:self.anchor.clone(),edges,next,used,prior:Some(Box::new(self.clone())),event:Some(Event{inputs,outputs})})
        }
        pub fn rewind(&self)->Option<Self>{self.prior.as_deref().cloned()}
    }
    #[test]fn overlapping_binary_matches(){
        use super::{Carrier,endpoint_word};
        let root=Relation::from([(1,2)]);
        let anchor=GuardedLockedState::new(root.clone(),root.clone(),Carrier::new(82,root.iter().map(|&p|endpoint_word(p)).collect()).unwrap()).unwrap();
        let h=History::new(anchor,&[[1,2],[2,3],[3,4]]);
        let lhs=[[0,1],[1,2]];let rhs=[[0,3],[3,1],[1,2]];
        assert_eq!(h.matches(lhs),vec![[0,1],[1,2]]);
        let a=h.apply(lhs,&rhs,[0,1],4).unwrap();
        let b=h.apply(lhs,&rhs,[1,2],4).unwrap();
        assert_ne!(a.current(),b.current());
        assert_eq!(a.event().unwrap().outputs.len(),3);
        assert_eq!(a.event().unwrap().outputs[0].pair[1],a.event().unwrap().outputs[1].pair[0]);
        assert!(a.apply(lhs,&rhs,[1,2],8).is_err());
        assert_eq!(a.rewind().unwrap().current(),h.current());
        assert_eq!(b.rewind().unwrap().current(),h.current());
        assert_eq!(a.relation(),&root);assert_eq!(b.relation(),&root);
    }
}

#[cfg(test)]
mod binary_independent_updates {
    use super::*;
    use binary_multi_input::History;
    #[test]
    fn independent_updates_commute_up_to_fresh_labels(){
        let root=Relation::from([(1,2)]);
        let anchor=GuardedLockedState::new(root.clone(),root.clone(),Carrier::new(82,root.iter().map(|&p|endpoint_word(p)).collect()).unwrap()).unwrap();
        let h=History::new(anchor,&[[1,2],[2,3],[4,5],[5,6]]);
        let lhs=[[0,1],[1,2]];let rhs=[[0,3],[3,1],[1,2]];
        let ab=h.apply(lhs,&rhs,[0,1],6).unwrap().apply(lhs,&rhs,[2,3],6).unwrap();
        let ba=h.apply(lhs,&rhs,[2,3],6).unwrap().apply(lhs,&rhs,[0,1],6).unwrap();
        // The two allocations exchange fresh labels 0 and 7.
        // Derive the renaming from corresponding event output positions.
        let ab_first=ab.rewind().unwrap();
        let ba_first=ba.rewind().unwrap();
        let mut rename=std::collections::BTreeMap::new();
        for (x,y) in [(ab_first.event().unwrap(),ba.event().unwrap()),(ab.event().unwrap(),ba_first.event().unwrap())]{
            for (e,f) in x.outputs.iter().zip(&y.outputs){
                for (a,b) in e.pair.into_iter().zip(f.pair){assert!(rename.insert(a,b).map_or(true,|old|old==b));}
            }
        }
        assert_eq!(rename.values().copied().collect::<BTreeSet<_>>().len(),rename.len());
        let mut left:Vec<_>=ab.current().iter().map(|e|e.pair.map(|v|rename[&v])).collect();
        let mut right:Vec<_>=ba.current().iter().map(|e|e.pair).collect();
        left.sort();right.sort();assert_eq!(left,right);
        assert_eq!(ab.rewind().unwrap().rewind().unwrap().current(),h.current());
        assert_eq!(ba.rewind().unwrap().rewind().unwrap().current(),h.current());
        assert_eq!(ab.relation(),&root);assert_eq!(ba.relation(),&root);
    }
}

pub mod binary_multi_rule_count {
    pub fn count()->usize{
        const PERMS:[[usize;3];6]=[[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]];
        fn visit(w:&mut [u8;10],i:usize,next:u8,total:&mut usize){
            if i==10{
                let shares=|a:usize,b:usize|w[2*a..2*a+2].iter().any(|x|w[2*b..2*b+2].contains(x));
                if !shares(0,1){return}
                let mut reached=3u8;
                for _ in 0..4{
                    for a in 0..5{
                        if reached&(1<<a)==0{continue}
                        for b in 2..5{if shares(a,b){reached|=1<<b;}}
                    }
                }
                if reached!=31{return}
                for swap in [false,true]{
                    for p in PERMS{
                        let mut v=*w;
                        if swap{v[..2].copy_from_slice(&w[2..4]);v[2..4].copy_from_slice(&w[..2]);}
                        for j in 0..3{v[4+2*j..6+2*j].copy_from_slice(&w[4+2*p[j]..6+2*p[j]]);}
                        let mut map=[u8::MAX;10];let mut n=0;
                        for x in &mut v{let k=*x as usize;if map[k]==u8::MAX{map[k]=n;n+=1;}*x=map[k];}
                        if v<*w{return}
                    }
                }
                *total+=1;return
            }
            for x in 0..=next{w[i]=x;visit(w,i+1,next.max(x+1),total);}
        }
        let mut total=0;visit(&mut [0;10],1,1,&mut total);total
    }
    #[test]fn binary_multi_rule_enumeration(){assert_eq!(count(),4702);}
}

pub mod binary_four_rule_count {
    pub fn count()->usize{
        fn canonical(w:&[u8;12])->bool{
            for swap in [false,true]{
                for a in 0..4{for b in 0..4{if b==a{continue}
                for c in 0..4{if c==a||c==b{continue}
                    let p=[a,b,c,6-a-b-c];
                    let mut v=*w;
                    if swap{v[..2].copy_from_slice(&w[2..4]);v[2..4].copy_from_slice(&w[..2]);}
                    for j in 0..4{v[4+2*j..6+2*j].copy_from_slice(&w[4+2*p[j]..6+2*p[j]]);}
                    let mut map=[u8::MAX;12];let mut n=0;
                    for x in &mut v{let k=*x as usize;if map[k]==u8::MAX{map[k]=n;n+=1;}*x=map[k];}
                    if v<*w{return false}
                }}}
            }
            true
        }
        fn visit(w:&mut [u8;12],i:usize,next:u8,total:&mut usize){
            if i==12{
                let shares=|a:usize,b:usize|w[2*a..2*a+2].iter().any(|x|w[2*b..2*b+2].contains(x));
                if !shares(0,1){return}
                let mut reached=3u8;
                for _ in 0..4{for a in 0..6{if reached&(1<<a)!=0{
                    for b in 2..6{if shares(a,b){reached|=1<<b;}}
                }}}
                if reached==63&&canonical(w){*total+=1;}return
            }
            for x in 0..=next{w[i]=x;visit(w,i+1,next.max(x+1),total);}
        }
        let mut total=0;visit(&mut [0;12],1,1,&mut total);total
    }
    #[test]fn binary_four_output_enumeration(){assert_eq!(count(),40405);}
}

impl binary_multi_input::History {
    pub fn topology(&self)->binary_topology::Topology{
        let occurrences:Vec<_>=self.current().iter().map(|e|binary_occurrence::Occurrence{root:e.id,path:vec![],pair:(e.pair[0],e.pair[1])}).collect();
        binary_topology::classify(&occurrences)
    }
}
#[cfg(test)]
mod binary_four_output_growth {
    use super::*;
    use binary_multi_input::History;
    #[test]
    fn four_output_cross_connected_growth(){
        let root=Relation::from([(1,2)]);
        let anchor=GuardedLockedState::new(root.clone(),root.clone(),Carrier::new(82,root.iter().map(|&p|endpoint_word(p)).collect()).unwrap()).unwrap();
        let mut h=History::new(anchor,&[[1,2],[2,3]]);
        let lhs=[[0,1],[1,2]];
        let rhs=[[0,1],[1,2],[0,3],[3,2]];
        for t in 1..=8{
            let prior=h.current().to_vec();
            h=h.apply(lhs,&rhs,[2*(t-1)+2*(t-1),4*(t-1)+1],32).unwrap();
            let shape=h.topology();
            assert_eq!((shape.vertices,shape.edges,shape.components,shape.cycle_rank),(3+t,2+2*t,1,t));
            assert_eq!(h.rewind().unwrap().current(),prior.as_slice());
            assert_eq!(h.relation(),&root);
        }
    }
}

impl binary_multi_input::History {
    // Weak graph distances on the active incidence carrier.
    pub fn distance_profile(&self)->std::collections::BTreeMap<u64,Vec<usize>>{
        let mut adj=std::collections::BTreeMap::<u64,Vec<u64>>::new();
        for e in self.current(){let [a,b]=e.pair;adj.entry(a).or_default().push(b);adj.entry(b).or_default().push(a);}
        let mut result=std::collections::BTreeMap::new();
        for &start in adj.keys(){
            let mut seen=BTreeSet::from([start]);
            let mut layer=vec![start];let mut profile=vec![1];
            loop{
                let mut next=Vec::new();
                for a in layer{for &b in &adj[&a]{if seen.insert(b){next.push(b);}}}
                if next.is_empty(){break}
                profile.push(next.len());layer=next;
            }
            result.insert(start,profile);
        }
        result
    }
}
#[cfg(test)]
mod binary_distance_growth {
    use super::*;
    use binary_multi_input::History;
    #[test]
    fn bounded_diameter_cross_connected_growth(){
        let root=Relation::from([(1,2)]);
        let anchor=GuardedLockedState::new(root.clone(),root.clone(),Carrier::new(82,root.iter().map(|&p|endpoint_word(p)).collect()).unwrap()).unwrap();
        let mut h=History::new(anchor,&[[1,2],[2,3]]);
        for t in 0..=8{
            let profile=h.distance_profile();
            assert_eq!(profile.len(),3+t);
            assert!(profile.values().all(|p|p.iter().sum::<usize>()==3+t));
            assert_eq!(profile.values().map(|p|p.len()-1).max(),Some(2));
            assert_eq!(profile[&1],vec![1,1+t,1]);
            assert_eq!(h.relation(),&root);
            if t<8{
                let ids=if t==0{[0,1]}else{[4*t-2,4*t-1]};
                let prior=profile;
                h=h.apply([[0,1],[1,2]],&[[0,1],[1,2],[0,3],[3,2]],ids,32).unwrap();
                assert_eq!(h.rewind().unwrap().distance_profile(),prior);
            }
        }
    }
}

impl binary_multi_input::History {
    // Non-destructive multigraph 2-core: iteratively remove degree < 2.
    pub fn core_edges(&self)->Vec<binary_multi_input::Edge>{
        let mut edges=self.current().to_vec();
        loop{
            let mut degree=std::collections::BTreeMap::<u64,usize>::new();
            for e in &edges{for v in e.pair{*degree.entry(v).or_default()+=1;}}
            let before=edges.len();
            edges.retain(|e|e.pair.iter().all(|v|degree[v]>=2));
            if edges.len()==before{return edges}
        }
    }
}
#[cfg(test)]
mod binary_five_output_growth {
    use super::*;
    use binary_multi_input::History;
    #[test]
    fn dangling_end_recovery(){
        let root=Relation::from([(1,2)]);
        let anchor=GuardedLockedState::new(root.clone(),root.clone(),Carrier::new(82,root.iter().map(|&p|endpoint_word(p)).collect()).unwrap()).unwrap();
        let mut h=History::new(anchor,&[[1,2],[2,3]]);
        for t in 1..=6{
            let before=h.current().to_vec();
            let ids=if t==1{[0,1]}else{[2+5*(t-2),3+5*(t-2)]};
            h=h.apply([[0,1],[1,2]],&[[0,1],[1,2],[0,3],[3,2],[3,4]],ids,32).unwrap();
            let core=h.core_edges();
            assert_eq!(h.current().len(),2+3*t);
            assert_eq!(core.len(),2+2*t);
            assert_eq!(h.topology().cycle_rank,t);
            assert_eq!(h.rewind().unwrap().current(),before.as_slice());
            assert_eq!(h.relation(),&root);
        }
    }
}

#[cfg(test)]
mod binary_many_input_regression {
    use super::*;
    use binary_multi_input::History;
    #[test]
    fn three_input_replacement(){
        let root=Relation::from([(1,2)]);
        let anchor=GuardedLockedState::new(root.clone(),root.clone(),Carrier::new(82,root.iter().map(|&p|endpoint_word(p)).collect()).unwrap()).unwrap();
        let h=History::new(anchor,&[[1,2],[2,3],[3,4],[8,9]]);
        let lhs=[[0,1],[1,2],[2,3]];
        let rhs=[[0,4],[4,3],[0,3]];
        let a=h.apply_many(&lhs,&rhs,&[0,1,2],4).unwrap();
        assert_eq!(a.event().unwrap().inputs.len(),3);
        assert_eq!(a.current().len(),4);
        assert_eq!(a.current()[0],h.current()[3]);
        assert_eq!(a.topology().cycle_rank,1);
        assert_eq!(a.rewind().unwrap().current(),h.current());
        assert_eq!(a.relation(),&root);
        assert!(h.apply_many(&lhs,&rhs,&[0,0,2],4).is_err());
        assert!(h.apply_many(&lhs,&rhs,&[0,1,3],4).is_err());
        assert!(h.apply_many(&lhs,&rhs,&[0,1,2],3).is_err());
    }
}

impl<const N:usize> binary_multi_input::History<N> {
    pub fn matches_many(&self,lhs:&[[usize;N]],budget:usize)->Result<Vec<Vec<usize>>,Error>{
        fn visit<const N:usize>(edges:&[binary_multi_input::Edge<N>],lhs:&[[usize;N]],ids:&mut Vec<usize>,env:&std::collections::BTreeMap<usize,u64>,out:&mut Vec<Vec<usize>>,budget:usize)->Result<(),Error>{
            if ids.len()==lhs.len(){
                if out.len()>=budget{return Err(Error::Budget)}
                out.push(ids.clone());return Ok(())
            }
            for e in edges{
                if ids.contains(&e.id){continue}
                let mut bindings=env.clone();
                if lhs[ids.len()].into_iter().zip(e.pair).all(|(k,v)|bindings.insert(k,v).map_or(true,|old|old==v)){
                    ids.push(e.id);visit(edges,lhs,ids,&bindings,out,budget)?;ids.pop();
                }
            }
            Ok(())
        }
        if N==0||lhs.is_empty(){return Err(Error::InvalidRelation)}
        let mut out=Vec::new();
        visit(self.current(),lhs,&mut Vec::new(),&std::collections::BTreeMap::new(),&mut out,budget)?;
        Ok(out)
    }
}
#[cfg(test)]
mod binary_many_matching {
    use super::*;
    use binary_multi_input::History;
    #[test]fn automatic_multi_input_matching(){
        let root=Relation::from([(1,2)]);
        let anchor=GuardedLockedState::new(root.clone(),root.clone(),Carrier::new(82,root.iter().map(|&p|endpoint_word(p)).collect()).unwrap()).unwrap();
        let h=History::new(anchor,&[[1,2],[2,3],[3,4],[4,5]]);
        let lhs=[[0,1],[1,2],[2,3]];
        assert_eq!(h.matches_many(&lhs,2).unwrap(),vec![vec![0,1,2],vec![1,2,3]]);
        assert!(h.matches_many(&lhs,1).is_err());
        assert_eq!(h.matches_many(&[[0,0]],2).unwrap().len(),0);
        assert_eq!(h.matches_many(&lhs[..2],10).unwrap(),h.matches([lhs[0],lhs[1]]).into_iter().map(|x|x.to_vec()).collect::<Vec<_>>());
        for ids in h.matches_many(&lhs,2).unwrap(){
            let a=h.apply_many(&lhs,&[[0,3]],&ids,4).unwrap();
            assert_eq!(a.rewind().unwrap().current(),h.current());
            assert_eq!(a.relation(),&root);
        }
    }
}

impl binary_multi_input::History {
    pub fn is_terminal(&self,lhs:&[[usize;2]])->Result<bool,Error>{
        match self.matches_many(lhs,0){
            Ok(v)=>Ok(v.is_empty()),
            Err(Error::Budget)=>Ok(false),
            Err(e)=>Err(e),
        }
    }
}
#[cfg(test)]
mod binary_termination_regression {
    use super::*;
    use binary_multi_input::History;
    #[test]fn decreasing_replacement_termination(){
        let root=Relation::from([(1,2)]);
        let anchor=GuardedLockedState::new(root.clone(),root.clone(),Carrier::new(82,root.iter().map(|&p|endpoint_word(p)).collect()).unwrap()).unwrap();
        let lhs=[[0,1],[1,2]];let rhs=[[0,2]];
        let mut h=History::new(anchor,&[[1,2],[2,3],[3,4],[4,5],[5,6]]);
        for n in (2..=5).rev(){
            assert!(!h.is_terminal(&lhs).unwrap());
            let ids=h.matches_many(&lhs,32).unwrap().remove(0);
            let prior=h.current().to_vec();
            h=h.apply_many(&lhs,&rhs,&ids,5).unwrap();
            assert_eq!(h.current().len(),n-1);
            assert_eq!(h.rewind().unwrap().current(),prior.as_slice());
            assert_eq!(h.relation(),&root);
        }
        assert!(h.is_terminal(&lhs).unwrap());
        assert!(h.is_terminal(&[]).is_err());
        assert!(!h.rewind().unwrap().is_terminal(&lhs).unwrap());
        assert_eq!(h.current()[0].pair,[1,6]);
    }
}

#[cfg(test)]
mod ternary_multi_input_regression {
    use super::*;
    use binary_multi_input::History;
    #[test]fn ternary_multi_input_replacement(){
        let root=Relation::from([(1,2)]);
        let anchor=GuardedLockedState::new(root.clone(),root.clone(),Carrier::new(82,root.iter().map(|&p|endpoint_word(p)).collect()).unwrap()).unwrap();
        let h=History::new(anchor,&[[1,2,3],[3,2,4],[9,9,9]]);
        let lhs=[[0,1,2],[2,1,3]];
        let rhs=[[0,1,4],[4,1,3],[2,4,4]];
        assert_eq!(h.matches_many(&lhs,4).unwrap(),vec![vec![0,1]]);
        let a=h.apply(lhs,&rhs,[0,1],4).unwrap();
        assert_eq!(a.current().len(),4);
        let e=a.event().unwrap();
        assert_eq!(e.outputs[0].pair[2],e.outputs[1].pair[0]);
        assert_eq!(e.outputs[2].pair[1],e.outputs[2].pair[2]);
        assert_eq!(a.current()[0],h.current()[2]);
        assert_eq!(a.rewind().unwrap().current(),h.current());
        assert_eq!(a.relation(),&root);
    }
}

#[cfg(test)]
mod ternary_localized_growth {
    use super::*;
    use binary_multi_input::History;
    #[test]
    fn moving_marker_and_localized_growth(){
        let root=Relation::from([(1,2)]);
        let anchor=GuardedLockedState::new(root.clone(),root.clone(),Carrier::new(82,root.iter().map(|&p|endpoint_word(p)).collect()).unwrap()).unwrap();
        let mut h=History::new(anchor,&[[1,1,1],[1,2,3],[90,91,92]]);
        let lhs=[[0,0,0],[0,1,2]];
        let rhs=[[1,1,1],[1,2,3],[0,2,3]];
        for t in 1..=8{
            let before=h.current().to_vec();
            let matches=h.matches_many(&lhs,16).unwrap();
            let ids=matches.iter().find(|ids|ids[0]!=ids[1]).unwrap();
            h=h.apply_many(&lhs,&rhs,ids,16).unwrap();
            let e=h.event().unwrap();
            assert_eq!(e.outputs[0].pair,[e.inputs[1].pair[1];3]);
            assert_eq!(h.current().iter().filter(|e|e.pair[0]==e.pair[1]&&e.pair[1]==e.pair[2]).count(),1);
            assert_eq!(h.current().len(),3+t);
            assert!(h.current().iter().any(|e|e.id==2&&e.pair==[90,91,92]));
            assert_eq!(h.rewind().unwrap().current(),before.as_slice());
            assert_eq!(h.relation(),&root);
        }
    }
}

#[cfg(test)]
mod ternary_square_affine_regression {
    use super::*;
    use binary_multi_input::History;
    #[test]fn square_strip_coordinate_recovery(){
        let root=Relation::from([(1,2)]);
        let anchor=GuardedLockedState::new(root.clone(),root.clone(),Carrier::new(82,root.iter().map(|&p|endpoint_word(p)).collect()).unwrap()).unwrap();
        let mut h=History::new(anchor,&[[1,2,3],[2,4,3]]);
        let mut coords=std::collections::BTreeMap::from([(1,(0i64,0i64)),(2,(1,0)),(3,(0,1)),(4,(1,1))]);
        let mut front=[0,1];
        // Preserve the existing two triangles and append the next square.
        let lhs=[[0,1,2],[1,3,2]];
        let rhs=[[0,1,2],[1,3,2],[1,4,3],[4,5,3]];
        for t in 1..=8i64{
            let prior=h.current().to_vec();
            h=h.apply(lhs,&rhs,front,32).unwrap();
            let e=h.event().unwrap();
            let a=e.outputs[2].pair[1];let b=e.outputs[3].pair[1];
            coords.insert(a,(t+1,0));coords.insert(b,(t+1,1));
            front=[e.outputs[2].id,e.outputs[3].id];
            for edge in h.current(){
                let [p,q,r]=edge.pair.map(|v|coords[&v]);
                let area=(q.0-p.0)*(r.1-p.1)-(q.1-p.1)*(r.0-p.0);
                assert_eq!(area.abs(),1);
                for (x,y) in [p,q,r]{
                    assert_eq!(affine_signed_residue::recover(31,15,x.rem_euclid(31)),Some(x));
                    assert_eq!(affine_signed_residue::recover(31,15,y.rem_euclid(31)),Some(y));
                }
            }
            assert_eq!(h.current().len(),2+2*t as usize);
            assert_eq!(coords.len(),4+2*t as usize);
            assert_eq!(h.rewind().unwrap().current(),prior.as_slice());
            assert_eq!(h.relation(),&root);
        }
    }
}

pub mod ternary_multi_rule_count {
    // Canonical augmentation: reject a nonminimal prefix under
    // permutations of completed input or output triples.
    fn normalized_less(w:&[u8;15],order:&[usize])->bool{
        let mut map=[u8::MAX;15];let mut next=0u8;
        let mut i=0;
        for &block in order{
            for j in 0..3{
                let k=w[3*block+j] as usize;
                if map[k]==u8::MAX{map[k]=next;next+=1;}
                let x=map[k];
                if x!=w[i]{return x<w[i]}
                i+=1;
            }
        }
        false
    }
    fn visit(w:&mut [u8;15],i:usize,next:u8,total:&mut u64){
        if i==6{
            if !w[..3].iter().any(|x|w[3..6].contains(x)){return}
            if normalized_less(w,&[1,0]){return}
        }
        if i==12{
            if normalized_less(w,&[0,1,3,2])||normalized_less(w,&[1,0,2,3])||normalized_less(w,&[1,0,3,2]){return}
        }
        if i==15{
            let mut reached=3u8;
            for _ in 0..3{for a in 0..5{if reached&(1<<a)!=0{
                for b in 2..5{if w[3*a..3*a+3].iter().any(|x|w[3*b..3*b+3].contains(x)){reached|=1<<b;}}
            }}}
            if reached!=31{return}
            for swap in [false,true]{
                for a in 2..5{for b in 2..5{if a!=b{
                    let (x,y)=if swap{(1,0)}else{(0,1)};
                    if normalized_less(w,&[x,y,a,b,9-a-b]){return}
                }}}
            }
            *total+=1;return
        }
        for x in 0..=next{w[i]=x;visit(w,i+1,next.max(x+1),total);}
    }
    pub fn count()->u64{let mut total=0;visit(&mut [0;15],1,1,&mut total);total}
    // Expensive exhaustive audit: invoke explicitly in release mode.
    #[test]#[ignore]fn ternary_multi_published_count(){assert_eq!(count(),79359764);}
}

#[derive(Clone)]
pub struct E8BlocksLock { rank: usize, carrier: GuardedLockedState }
impl E8BlocksLock {
    pub fn new(xs: &[[i64;8]]) -> Option<Self> {
        let mut c=Vec::new();
        for x in xs { c.extend(EuclideanFamily::E8.coefficients(x)?); }
        let root:Relation=c.iter().enumerate().map(|(i,&z)|(i as u64,((z as u64)<<1)^((z>>63) as u64))).collect();
        let words=root.iter().map(|&p|endpoint_word(p)).collect();
        Some(Self{rank:c.len(),carrier:GuardedLockedState::new(root.clone(),root,Carrier::new(82,words).ok()?).ok()?})
    }
    pub fn advance(&self,n:usize)->Option<Self>{
        Some(Self{rank:self.rank,carrier:self.carrier.advance(n).ok()?})
    }
    pub fn recover(&self)->Option<Vec<[i64;8]>>{
        let ws:BTreeSet<_>=self.carrier.exact.words().iter().flat_map(|w|self.carrier.witnesses(w)).collect();
        let mut c=vec![None;self.rank];
        for w in ws {
            let (i,z)=recover_endpoint_word(&w)?;
            let code=((z as u64)<<1)^((z>>63) as u64);
            if !self.carrier.relation().contains(&(i,code)){return None}
            if c.get_mut(usize::try_from(i).ok()?)?.replace(z).is_some(){return None}
        }
        let c=c.into_iter().collect::<Option<Vec<_>>>()?;
        c.chunks_exact(8).map(|b|EuclideanFamily::E8.synth(b)?.try_into().ok()).collect()
    }
}
#[cfg(test)]
mod e8_blocks_lock_tests {
    use super::*;
    #[test] fn ordered_recovery(){
        for count in [1usize,2,3,5] {
            let xs:Vec<[i64;8]>=(0..count).map(|j|{
                let c:Vec<i64>=(0..8).map(|i|i as i64-4+j as i64).collect();
                EuclideanFamily::E8.synth(&c).unwrap().try_into().unwrap()
            }).collect();
            let mut l=E8BlocksLock::new(&xs).unwrap();
            for n in (0..=82).rev(){l=l.advance(n).unwrap();assert_eq!(l.recover(),Some(xs.clone()));}
        }
    }
}

impl<const N:usize> binary_multi_input::History<N> {
    pub fn incidence_components(&self)->Vec<Vec<u64>>{
        let mut adj=std::collections::BTreeMap::<u64,BTreeSet<u64>>::new();
        for e in self.current(){
            for &a in &e.pair{
                adj.entry(a).or_default().extend(e.pair);
            }
        }
        let mut seen=BTreeSet::new();let mut out=Vec::new();
        for &a in adj.keys(){
            if seen.contains(&a){continue}
            let mut stack=vec![a];let mut component=Vec::new();
            while let Some(v)=stack.pop(){
                if seen.insert(v){component.push(v);stack.extend(adj[&v].iter().copied());}
            }
            component.sort();out.push(component);
        }
        out
    }
}
#[cfg(test)]
mod larger_ternary_signatures {
    use super::*;
    use binary_multi_input::History;
    #[test]fn larger_ternary_growth_and_disconnection(){
        let root=Relation::from([(1,2)]);
        let anchor=GuardedLockedState::new(root.clone(),root.clone(),Carrier::new(82,root.iter().map(|&p|endpoint_word(p)).collect()).unwrap()).unwrap();
        let h=History::new(anchor,&[[1,2,3],[3,4,5],[5,6,7]]);
        let lhs=[[0,1,2],[2,3,4]];
        let rhs=[[0,1,2],[2,3,4],[0,2,5],[5,4,4]];
        let mut a=h.clone();let mut ids=[0,1];
        for t in 1..=6{
            let before=a.current().to_vec();
            a=a.apply(lhs,&rhs,ids,32).unwrap();
            let e=a.event().unwrap();ids=[e.outputs[0].id,e.outputs[1].id];
            assert_eq!(a.current().len(),3+2*t);
            assert_eq!(a.incidence_components().len(),1);
            assert_eq!(a.rewind().unwrap().current(),before.as_slice());
            assert_eq!(a.relation(),&root);
        }
        let lhs3=[[0,1,2],[2,3,4],[4,5,6]];
        for rhs in [vec![[0,1,2],[0,2,1],[3,4,5],[5,6,3]],vec![[0,1,2],[0,2,1],[3,4,5],[5,6,3],[3,5,6]]]{
            let s=h.apply_many(&lhs3,&rhs,&[0,1,2],8).unwrap();
            assert_eq!(s.current().len(),rhs.len());
            assert_eq!(s.incidence_components(),vec![vec![1,2,3],vec![4,5,6,7]]);
            assert_eq!(s.rewind().unwrap().current(),h.current());
            assert_eq!(s.relation(),&root);
        }
    }
}

pub mod leech_residue_recovery {
    use super::affine_leech::member;
    pub fn decompose(x:&[i64;24])->Option<([i64;24],[i64;24])>{
        if !member(x){return None}
        Some((std::array::from_fn(|i|x[i].rem_euclid(8)),
              std::array::from_fn(|i|x[i].div_euclid(8))))
    }
    pub fn reconstruct(r:&[i64;24],z:&[i64;24])->Option<[i64;24]>{
        if r.iter().any(|&v| !(0..8).contains(&v)) || !member(r){return None}
        let mut x=[0;24];
        for i in 0..24{x[i]=i64::try_from(r[i] as i128+8*z[i] as i128).ok()?;}
        if member(&x){Some(x)}else{None}
    }
    #[test]
    fn residue_roundtrip(){
        for m in 0..4096{
            let c=super::affine_leech::encode(m).unwrap();
            for p in 0..2{
                let x=std::array::from_fn(|i|2*((c>>i)&1) as i64+if p==1{if i==0{-3}else{1}}else{0}+8*(i as i64-12));
                let (r,z)=decompose(&x).unwrap();
                assert_eq!(reconstruct(&r,&z),Some(x));
            }
        }
        for v in [i64::MIN,i64::MAX-7]{
            let x=[v;24];let (r,z)=decompose(&x).unwrap();
            assert_eq!(reconstruct(&r,&z),Some(x));
        }
        assert!(reconstruct(&[0;24],&[i64::MAX;24]).is_none());
    }
}

pub mod affine_heap;

pub mod affine_observation;

pub mod affine_observation_nest;

pub mod affine_linear_carrier;

pub mod affine_linear_reconstruction;

pub mod affine_rank_certificate;

pub mod affine_metric;

pub mod affine_hermitian;

pub mod affine_hermitian_carrier;

pub mod affine_hermitian_displacement;

pub mod affine_operator;


// AffineHistoryBridge: little-endian ternary residue and quotient retention.
impl GuardedLockedState {
    pub fn replay_projection_widths(&self, removed: &[usize]) -> Result<Self, Error> {
        let mut state = self.clone();
        for &k in removed {
            let n = state.exact.width.checked_sub(k).ok_or(Error::InvalidWidth)?;
            state = state.advance(n)?;
        }
        Ok(state)
    }
    pub fn recover_projection_witness(&self, residue: &Word, quotient: &Word) -> Option<Word> {
        if !self.accepts(residue) || quotient.iter().any(|&d| d > 2) { return None; }
        let mut w = residue.clone();
        w.extend_from_slice(quotient);
        self.witnesses(residue).into_iter().find(|candidate| candidate == &w)
    }
}
#[cfg(test)]
mod affine_history_bridge_tests {
    use super::*;
    #[test]
    fn ordered_projection_roundtrip() {
        let words: BTreeSet<Word> = (0..81).map(|mut i| {
            (0..4).map(|_| { let d = (i % 3) as u8; i /= 3; d }).collect()
        }).collect();
        let r = Relation::from([(1,2)]);
        let s = GuardedLockedState::new(r.clone(),r.clone(),Carrier::new(4,words.clone()).unwrap()).unwrap();
        for ks in [vec![],vec![0],vec![4],vec![1,0,2,1],vec![2,2],vec![1,1,1,1]] {
            let t = s.replay_projection_widths(&ks).unwrap();
            let n = 4-ks.iter().sum::<usize>();
            assert_eq!(t.relation(), &r);
            assert_eq!(t.exact, s.exact.project(n).unwrap());
            for w in &words {
                let residue = w[..n].to_vec();
                let quotient = w[n..].to_vec();
                let recovered = t.recover_projection_witness(&residue,&quotient).unwrap();
                assert_eq!(&recovered,w);
                let mut width = 4;
                for &k in &ks {
                    width -= k;
                    assert_eq!(recovered[..width],w[..width]);
                }
            }
        }
        assert!(matches!(s.replay_projection_widths(&[5]),Err(Error::InvalidWidth)));
        assert!(s.recover_projection_witness(&vec![0;4],&vec![3]).is_none());
    }
    #[test]
    fn guarded_quotient_rejects_nonmembers() {
        let r = Relation::from([(1,2)]);
        let s = GuardedLockedState::new(r.clone(),r,Carrier::new(2,BTreeSet::from([vec![0,0],vec![0,2]])).unwrap()).unwrap();
        let t=s.replay_projection_widths(&[1]).unwrap();
        assert_eq!(t.recover_projection_witness(&vec![0],&vec![2]),Some(vec![0,2]));
        assert!(t.recover_projection_witness(&vec![0],&vec![1]).is_none());
        assert!(t.recover_projection_witness(&vec![0],&vec![]).is_none());
        assert!(t.recover_projection_witness(&vec![1],&vec![2]).is_none());
    }
}

pub mod affine_movement;

pub mod affine_occurrence;

pub mod affine_ternary_rule;

pub mod affine_witness_admission;

pub mod affine_stage_growth;

mod affine_horizon;

pub mod setspace_residue;

 pub mod occurrence_identity;

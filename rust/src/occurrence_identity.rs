use std::collections::BTreeSet;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Event { pub id: u64, pub a: i64, pub b: i64 }
impl Event {
    pub fn shape(self) -> (u64,i64,i128) {
        (self.id,self.a,i128::from(self.b)-i128::from(self.a))
    }
    pub fn recover((id,a,r):(u64,i64,i128)) -> Option<Self> {
        Some(Self {id,a,b:i64::try_from(i128::from(a).checked_add(r)?).ok()?})
    }
    pub fn project(self) -> Self {
        Self {id:self.id,a:self.a.rem_euclid(3),b:self.b.rem_euclid(3)}
    }
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct State { live: Vec<Event>, used: Vec<u64> }
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Receipt {
    before: Vec<Event>, consumed: (u64,i64,i128), after: Vec<Event>,
    created: Vec<Event>, prior_used: Vec<u64>,
}
impl State {
    pub fn new(live:Vec<Event>, used:Vec<u64>) -> Option<Self> {
        let ids:BTreeSet<_>=used.iter().copied().collect();
        let live_ids:BTreeSet<_>=live.iter().map(|e|e.id).collect();
        (ids.len()==used.len() && live_ids.len()==live.len() &&
          live_ids.is_subset(&ids)).then_some(Self{live,used})
    }
    pub fn live(&self)-> &[Event] { &self.live }
    pub fn used(&self)-> &[u64] { &self.used }
    pub fn advance(&self,id:u64,created:&[Event])->Option<(Self,Receipt)> {
        let pos=self.live.iter().position(|e|e.id==id)?;
        let mut ids:BTreeSet<_>=self.used.iter().copied().collect();
        if !created.iter().all(|e|ids.insert(e.id)){return None}
        let r=Receipt{before:self.live[..pos].to_vec(),
            consumed:self.live[pos].shape(),after:self.live[pos+1..].to_vec(),
            created:created.to_vec(),prior_used:self.used.clone()};
        Some((r.destination()?,r))
    }
}
impl Receipt {
    fn destination(&self)->Option<State>{
        State::new([self.before.as_slice(),self.after.as_slice(),self.created.as_slice()].concat(),
          self.prior_used.iter().copied().chain(self.created.iter().map(|e|e.id)).collect())
    }
    pub fn undo(&self,state:&State)->Option<State>{
        if &self.destination()? != state {return None}
        State::new([self.before.as_slice(),&[Event::recover(self.consumed)?],self.after.as_slice()].concat(),self.prior_used.clone())
    }
}
pub fn replay(root:&State,steps:&[(u64,Vec<Event>)])->Option<(State,Vec<Receipt>)>{
    let mut s=root.clone(); let mut rs=Vec::new();
    for (id,ys) in steps {let (t,r)=s.advance(*id,ys)?;s=t;rs.push(r);}
    Some((s,rs))
}
pub fn undo_replay(end:&State,rs:&[Receipt])->Option<State>{
    let mut s=end.clone();
    for r in rs.iter().rev(){s=r.undo(&s)?;}
    Some(s)
}
#[cfg(test)]
mod tests{
    use super::*;
    fn e(id:u64,a:i64,b:i64)->Event{Event{id,a,b}}
    #[test]fn affine_extremes(){
        for a in [i64::MIN,-3,0,3,i64::MAX] {
            for b in [i64::MIN,-3,0,3,i64::MAX]{
                let x=e(1,a,b);
                assert_eq!(Event::recover(x.shape()),Some(x));
                assert_eq!(x.project().id,1);
            }
        }
        assert!(Event::recover((1,i64::MAX,i128::MAX)).is_none());
    }
    #[test]fn ordered_exhaustive(){
        for mask in 1..256u64 {
            let live:Vec<_>=(0..8).filter(|i|mask&(1<<i)!=0).map(|i|e(i,-3,7)).collect();
            let root=State::new(live.clone(),live.iter().map(|e|e.id).collect()).unwrap();
            for x in &live{
                for n in 0..=3 {
                    let ys:Vec<_>=(8..8+n).map(|i|e(i,-3,7)).collect();
                    let (t,r)=root.advance(x.id,&ys).unwrap();
                    let expected:Vec<_>=live.iter().filter(|f|f.id!=x.id).copied().chain(ys.iter().copied()).collect();
                    assert_eq!(t.live(),expected);
                    assert_eq!(r.undo(&t),Some(root.clone()));
                    assert!(t.used().contains(&x.id));
                    assert!(root.advance(x.id,&[*x]).is_none());
                    if let Some(y)=t.live().first(){assert!(t.advance(y.id,&[*x]).is_none());}
                    assert!(root.advance(x.id,&[e(9,0,0),e(9,1,1)]).is_none());
                }
            }
        }
    }
    #[test]fn multistep_and_rejection(){
        let root=State::new(vec![e(0,2,5),e(1,2,5)],vec![0,1]).unwrap();
        let steps:Vec<_>=(1..257).map(|i|(i,vec![e(i+1,2,5)])).collect();
        let (t,rs)=replay(&root,&steps).unwrap();
        assert_eq!(undo_replay(&t,&rs),Some(root.clone()));
        assert!(undo_replay(&root,&rs).is_none());
        assert!(t.advance(257,&[e(1,0,0)]).is_none());
        assert!(State::new(vec![e(0,0,0),e(0,1,1)],vec![0]).is_none());
        assert!(State::new(vec![e(0,0,0)],vec![]).is_none());
        assert!(State::new(vec![],vec![0,0]).is_none());
        assert_eq!(undo_replay(&root,&[]),Some(root.clone()));
        assert!(replay(&root,&[(99,vec![])]).is_none());
    }
}
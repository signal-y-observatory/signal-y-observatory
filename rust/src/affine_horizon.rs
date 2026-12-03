//! Originating affine basis and saturation bound, without hull enumeration.
use crate::{Carrier, Error, Word};
use std::collections::BTreeSet;

impl Carrier {
    /// Retain the actual seed members selected by independent elimination.
    /// The first member is the anchor; normalized elimination rows are temporary.
    pub fn originating_basis(&self) -> Self {
        let mut selected = BTreeSet::new();
        let mut rows: Vec<(usize, Word)> = Vec::new();
        if let Some(a) = self.words.first() {
            selected.insert(a.clone());
            for w in &self.words {
                let mut r: Word = w.iter().zip(a).map(|(&x,&y)| (x+3-y)%3).collect();
                for (p,b) in &rows {
                    let c = r[*p];
                    for (x,&y) in r.iter_mut().zip(b) { *x=(*x+6-c*y)%3; }
                }
                if let Some(p) = r.iter().position(|&x| x!=0) {
                    let c = r[p];
                    for x in &mut r { *x=(*x*c)%3; }
                    rows.push((p,r));
                    selected.insert(w.clone());
                }
            }
        }
        Self { width:self.width, words:selected }
    }

    /// ceil(log2(2*rank)), with zero for empty and singleton carriers.
    /// Uses bit length of rank-1, avoiding multiplication overflow.
    pub fn sharp_growth_bound(&self) -> usize {
        let rank = self.originating_basis().words.len().saturating_sub(1);
        if rank==0 { 0 } else { 1+(usize::BITS-(rank-1).leading_zeros()) as usize }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::AffineFrame;
    fn word(mut x:usize,n:usize)->Word {
        (0..n).map(|_| { let d=(x%3) as u8; x/=3; d }).collect()
    }
    #[test]
    fn originating_basis_contract() {
        let mut seeds=0;
        for n in 0..=2 {
            let cap=3usize.pow(n as u32);
            for mask in 0..(1usize<<cap) {
                let s=Carrier::new(n,(0..cap).filter(|i| mask&(1<<i)!=0)
                    .map(|i|word(i,n)).collect()).unwrap();
                let b=s.originating_basis();
                assert!(b.words().is_subset(s.words()));
                assert_eq!(b.words().first(),s.words().first());
                assert_eq!(b.words().len(),if s.words().is_empty(){0}else{AffineFrame::from_carrier(&s).rank()+1});
                let hull=s.hull_basis(cap).unwrap();
                assert_eq!(b.hull_basis(cap).unwrap(),hull);
                let t=s.sharp_growth_bound();
                assert_eq!(s.growth_stage(t,cap).unwrap(),hull);
                assert_eq!(b.growth_stage(t,cap).unwrap(),hull);
                if t>0 { assert_ne!(b.growth_stage(t-1,cap).unwrap(),hull); }
                seeds+=1;
            }
        }
        println!("originating basis seeds={seeds}");
    }
    #[test]
    fn large_rank_bound_without_hull() {
        for n in [1usize,2,3,4,8,16,24,64,128] {
            let mut words=BTreeSet::from([vec![0;n]]);
            for j in 0..n { let mut w=vec![0;n]; w[j]=1; words.insert(w); }
            let s=Carrier::new(n,words).unwrap();
            assert_eq!(s.originating_basis(),s);
            let t=s.sharp_growth_bound();
            assert!(2usize.pow(t as u32)>=2*n);
            assert!(2usize.pow((t-1) as u32)<2*n);
        }
    }
}

impl Carrier {
    /// Exact maximum shortest additive displacement length from the first seed
    /// member. Empty support has budget zero by convention. The support limit
    /// bounds visited displacements, not pairwise work or total memory.
    pub fn exact_displacement_budget(&self, budget: usize) -> Result<usize, Error> {
        match self.words.first() {
            None => Ok(0),
            Some(a) => self.exact_displacement_budget_at(a,budget),
        }
    }

    /// Exact displacement budget with a caller-supplied, admitted anchor.
    pub fn exact_displacement_budget_at(&self, a: &Word, budget: usize) -> Result<usize, Error> {
        if a.len()!=self.width || a.iter().any(|&d|d>2) { return Err(Error::InvalidWord); }
        if !self.words.contains(a) { return Err(Error::InvalidRelation); }
        if self.words.len()>budget { return Err(Error::Budget); }
        let generators:Vec<Word>=self.words.iter().map(|w|
            w.iter().zip(a).map(|(&x,&y)|(x+3-y)%3).collect()).collect();
        let zero=vec![0;self.width];
        let mut seen=BTreeSet::from([zero.clone()]);
        let mut frontier=vec![zero];
        let mut depth=0usize;
        loop {
            let mut next=Vec::new();
            for r in &frontier {
                for g in &generators {
                    let q:Word=r.iter().zip(g).map(|(&x,&y)|(x+y)%3).collect();
                    if seen.contains(&q) { continue; }
                    if seen.len()>=budget { return Err(Error::Budget); }
                    seen.insert(q.clone());
                    next.push(q);
                }
            }
            if next.is_empty() { return Ok(depth); }
            depth=depth.checked_add(1).ok_or(Error::Budget)?;
            frontier=next;
        }
    }

    /// Exact saturation horizon from the least universal displacement budget.
    pub fn exact_growth_horizon(&self, budget: usize) -> Result<usize, Error> {
        let d=self.exact_displacement_budget(budget)?;
        Ok(if d<=1 {0} else {(usize::BITS-(d-1).leading_zeros()) as usize})
    }
}

#[cfg(test)]
mod exact_tests {
    use super::*;
    fn word(mut x:usize,n:usize)->Word {
        (0..n).map(|_| { let d=(x%3) as u8; x/=3; d }).collect()
    }
    #[test]
    fn exact_budget_against_saturation() {
        let mut seeds=0;
        let mut projections=0;
        for n in 0..=2 {
            let cap=3usize.pow(n as u32);
            for mask in 0..(1usize<<cap) {
                let s=Carrier::new(n,(0..cap).filter(|i|mask&(1<<i)!=0)
                    .map(|i|word(i,n)).collect()).unwrap();
                let hull=s.hull_basis(cap).unwrap();
                let d=s.exact_displacement_budget(cap).unwrap();
                let t=s.exact_growth_horizon(cap).unwrap();
                assert!(t<=s.sharp_growth_bound());
                assert_eq!(s.growth_stage(t,cap).unwrap(),hull);
                if t>0 {assert_ne!(s.growth_stage(t-1,cap).unwrap(),hull);}
                let b=s.originating_basis();
                assert_eq!(b.exact_displacement_budget(cap).unwrap(),
                    2*b.words().len().saturating_sub(1));
                for p in 0..=n {
                    let q=s.project(p).unwrap();
                    // Lexicographic first anchor may change after projection,
                    // so compare budgets only when the originating anchor survives.
                    if s.words().first().map(|a|a[..p].to_vec())==q.words().first().cloned() {
                        assert!(q.exact_displacement_budget(cap).unwrap()<=d);
                    }
                    assert!(q.exact_growth_horizon(cap).unwrap()<=t);
                    projections+=1;
                }
                if !hull.words().is_empty() {
                    assert_eq!(s.exact_displacement_budget(hull.words().len()-1),Err(Error::Budget));
                }
                seeds+=1;
            }
        }
        println!("exact budget seeds={seeds} projections={projections}");
    }
    #[test]
    fn exact_budget_boundaries() {
        let empty=Carrier::new(0,BTreeSet::new()).unwrap();
        assert_eq!(empty.exact_growth_horizon(0),Ok(0));
        let single=Carrier::new(0,BTreeSet::from([vec![]])).unwrap();
        assert_eq!(single.exact_displacement_budget(0),Err(Error::Budget));
        assert_eq!(single.exact_displacement_budget(1),Ok(0));
        let full=Carrier::new(1,BTreeSet::from([vec![0],vec![1],vec![2]])).unwrap();
        assert_eq!(full.exact_displacement_budget(3),Ok(1));
        assert_eq!(full.exact_growth_horizon(3),Ok(0));
    }
}

impl Carrier {
    /// Exact horizon with an explicitly admitted anchor.
    pub fn exact_growth_horizon_at(&self, anchor: &Word, budget: usize) -> Result<usize, Error> {
        let d=self.exact_displacement_budget_at(anchor,budget)?;
        Ok(if d<=1 {0} else {(usize::BITS-(d-1).leading_zeros()) as usize})
    }
}

#[cfg(test)]
mod anchor_tests {
    use super::*;
    #[test]
    fn locked_anchor_projection() {
        let mut anchors=0;
        let mut projections=0;
        let mut reordered=0;
        for n in 0..=2 {
            let cap=3usize.pow(n as u32);
            let universe:Vec<Word>=(0..cap).map(|mut x|
                (0..n).map(|_| {let d=(x%3) as u8; x/=3; d}).collect()).collect();
            for mask in 0..(1usize<<cap) {
                let s=Carrier::new(n,universe.iter().enumerate()
                    .filter(|(i,_)|mask&(1<<i)!=0).map(|(_,w)|w.clone()).collect()).unwrap();
                let t=s.exact_growth_horizon(cap).unwrap();
                for a in s.words() {
                    let d=s.exact_displacement_budget_at(a,cap).unwrap();
                    assert_eq!(s.exact_growth_horizon_at(a,cap).unwrap(),t);
                    for p in 0..=n {
                        let q=s.project(p).unwrap();
                        let b=a[..p].to_vec();
                        assert!(q.words().contains(&b));
                        assert!(q.exact_displacement_budget_at(&b,cap).unwrap()<=d);
                        assert!(q.exact_growth_horizon_at(&b,cap).unwrap()<=t);
                        if q.words().first()!=Some(&b) {reordered+=1;}
                        projections+=1;
                    }
                    anchors+=1;
                }
            }
        }
        assert!(reordered>0);
        println!("locked anchors={anchors} projections={projections} nonfirst={reordered}");
    }
    #[test]
    fn invalid_anchor_rejected() {
        let s=Carrier::new(1,BTreeSet::from([vec![0],vec![1]])).unwrap();
        assert_eq!(s.exact_displacement_budget_at(&vec![2],3),Err(Error::InvalidRelation));
        assert_eq!(s.exact_displacement_budget_at(&vec![],3),Err(Error::InvalidWord));
        assert_eq!(s.exact_displacement_budget_at(&vec![3],3),Err(Error::InvalidWord));
        assert_eq!(s.exact_displacement_budget_at(&vec![1],2),Err(Error::Budget));
        let empty=Carrier::new(1,BTreeSet::new()).unwrap();
        assert_eq!(empty.exact_displacement_budget_at(&vec![0],3),Err(Error::InvalidRelation));
    }
}

fn packed_prefix(w: &Word, n: usize) -> Result<Word, Error> {
    if n>w.len() {return Err(Error::InvalidWidth);}
    let mut p=crate::pack_word(w)?;
    p.truncate(n.div_ceil(5));
    if n%5!=0 {if let Some(b)=p.last_mut(){*b%=3u8.pow((n%5) as u32);}}
    crate::unpack_word(n,&p)
}

impl Carrier {
    /// Exact residue support, without replacing the seed by its affine hull.
    pub fn residue_support(&self,n:usize)->Result<Self,Error>{
        if n>self.width {return Err(Error::InvalidWidth);}
        Self::new(n,self.words.iter().map(|w|packed_prefix(w,n))
            .collect::<Result<BTreeSet<_>,_>>()?)
    }
    /// Earliest stage of complete residue support at the retained prefix.
    pub fn residue_growth_horizon_at(&self,a:&Word,n:usize,budget:usize)->Result<usize,Error>{
        if a.len()!=self.width || a.iter().any(|&d|d>2){return Err(Error::InvalidWord);}
        if !self.words.contains(a){return Err(Error::InvalidRelation);}
        self.residue_support(n)?.exact_growth_horizon_at(&packed_prefix(a,n)?,budget)
    }
}

#[cfg(test)]
mod residue_tests {
    use super::*;
    #[test]
    fn residue_threshold_contract(){
        let mut checks=0;
        for n in 0..=2 {
            let cap=3usize.pow(n as u32);
            let universe:Vec<Word>=(0..cap).map(|mut x|
                (0..n).map(|_|{let d=(x%3) as u8;x/=3;d}).collect()).collect();
            for mask in 0..(1usize<<cap) {
                let s=Carrier::new(n,universe.iter().enumerate().filter(|(i,_)|mask&(1<<i)!=0)
                    .map(|(_,w)|w.clone()).collect()).unwrap();
                let hull=s.hull_basis(cap).unwrap();
                for p in 0..=n {
                    let q=s.residue_support(p).unwrap();
                    assert_eq!(q,s.project(p).unwrap());
                    let rh=hull.residue_support(p).unwrap();
                    for a in s.words(){
                        let d=q.exact_displacement_budget_at(&packed_prefix(a,p).unwrap(),cap).unwrap();
                        let h=s.residue_growth_horizon_at(a,p,cap).unwrap();
                        for t in 0..=s.sharp_growth_bound()+1 {
                            let stage=s.growth_stage(t,cap).unwrap().residue_support(p).unwrap();
                            assert_eq!(stage,q.growth_stage(t,cap).unwrap());
                            assert_eq!(stage==rh,d<=2usize.pow(t as u32));
                            assert_eq!(stage==rh,h<=t);
                            checks+=1;
                        }
                    }
                }
            }
        }
        println!("residue threshold comparisons={checks}");
    }
    #[test]
    fn packed_boundaries(){
        let a:Word=(0..17).map(|i|(i%3)as u8).collect();
        let mut b=a.clone(); b[5]=(b[5]+1)%3;
        let s=Carrier::new(17,BTreeSet::from([a.clone(),b])).unwrap();
        for p in 0..=17 {
            assert_eq!(s.residue_support(p),s.project(p));
            assert_eq!(s.residue_growth_horizon_at(&a,p,3),Ok(if p<=5{0}else{1}));
        }
        assert_eq!(s.residue_support(18),Err(Error::InvalidWidth));
    }
}

//! Explicit affine growth stages on the retained ternary carrier.
use crate::{AffineFrame, Carrier, Error, Word};

impl Carrier {
    /// One simultaneous saturation step, with a bound on exact support.
    pub fn saturate_once(&self, budget: usize) -> Result<Self, Error> {
        if self.words.len() > budget { return Err(Error::Budget); }
        let mut words = self.words.clone();
        for a in &self.words {
            for b in &self.words {
                let c: Word = a.iter().zip(b).map(|(&x,&y)| (2*x+3-y)%3).collect();
                words.insert(c);
                if words.len() > budget { return Err(Error::Budget); }
            }
        }
        Self::new(self.width, words)
    }

    /// Exact support after t simultaneous steps; a fixed stage persists.
    pub fn growth_stage(&self, t: usize, budget: usize) -> Result<Self, Error> {
        if self.words.len() > budget { return Err(Error::Budget); }
        let mut current = self.clone();
        for _ in 0..t {
            let next = current.saturate_once(budget)?;
            if next == current { break; }
            current = next;
        }
        Ok(current)
    }

    /// Retain all t+1 stages, including repeated fixed stages.
    /// Bounds apply separately to stage support and the number of stages.
    pub fn growth_history(&self, t: usize, support_budget: usize,
                          stage_budget: usize) -> Result<Vec<Self>, Error> {
        let len = t.checked_add(1).ok_or(Error::Budget)?;
        if len > stage_budget || self.words.len() > support_budget {
            return Err(Error::Budget);
        }
        let mut history = Vec::new();
        history.try_reserve_exact(len).map_err(|_| Error::Budget)?;
        history.push(self.clone());
        for _ in 0..t {
            let next = history.last().unwrap().saturate_once(support_budget)?;
            history.push(next);
        }
        Ok(history)
    }

    /// Nonempty hull size is 3^rank. Empty support is a separate case.
    pub fn growth_dimension_bound(&self) -> Result<usize, Error> {
        if self.words.is_empty() { return Ok(0); }
        let rank = AffineFrame::from_carrier(self).rank();
        let hull = (0..rank).try_fold(1usize, |a,_|
            a.checked_mul(3).ok_or(Error::Budget))?;
        hull.checked_sub(self.words.len()).ok_or(Error::InvalidRelation)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    fn word(mut x: usize, n: usize) -> Word {
        (0..n).map(|_| { let d=(x%3) as u8; x/=3; d }).collect()
    }
    fn encode(w: &Word) -> usize {
        w.iter().rev().fold(0, |a,&d| 3*a+d as usize)
    }
    #[test]
    fn exhaustive_growth_contract() {
        let mut seeds=0;
        let mut stages=0;
        let mut projections=0;
        for n in 0..=2 {
            let cap=3usize.pow(n as u32);
            let universe: Vec<Word>=(0..cap).map(|i| word(i,n)).collect();
            for mask in 0..(1usize<<cap) {
                let seed=Carrier::new(n, universe.iter().enumerate()
                    .filter(|(i,_)| mask&(1<<i)!=0)
                    .map(|(_,w)|w.clone()).collect()).unwrap();
                let frame=AffineFrame::from_carrier(&seed);
                let hull=seed.hull_basis(cap).unwrap();
                let bound=seed.growth_dimension_bound().unwrap();
                assert_eq!(bound,hull.words().len()-seed.words().len());
                if !seed.words().is_empty() {
                    assert_eq!(hull.words().len(),3usize.pow(frame.rank() as u32));
                }
                let hist=seed.growth_history(bound+1,cap,cap+2).unwrap();
                assert_eq!(hist[bound],hull);
                assert_eq!(hist[bound+1],hull);
                assert_eq!(seed.growth_stage(usize::MAX,cap).unwrap(),hull);
                for (t,stage) in hist.iter().enumerate() {
                    assert_eq!(*stage,seed.growth_stage(t,cap).unwrap());
                    assert!(seed.words().is_subset(stage.words()));
                    assert!(stage.words().iter().all(|w|frame.contains(w)));
                    if t>0 {
                        assert!(hist[t-1].words().is_subset(stage.words()));
                        if hist[t-1]!=hull { assert!(hist[t-1].words().len()<stage.words().len()); }
                    }
                    for p in 0..=n {
                        let projected=stage.project(p).unwrap();
                        assert_eq!(projected,seed.project(p).unwrap().growth_stage(t,cap).unwrap());
                        let residues: std::collections::BTreeSet<_>=stage.words().iter()
                            .map(|w|encode(w)%3usize.pow(p as u32)).collect();
                        assert_eq!(residues,projected.words().iter().map(encode).collect());
                        projections+=1;
                    }
                    stages+=1;
                }
                seeds+=1;
            }
        }
        println!("growth seeds={seeds} stages={stages} projections={projections}");
    }
    #[test]
    fn growth_boundaries() {
        use std::collections::BTreeSet;
        let empty=Carrier::new(0,BTreeSet::new()).unwrap();
        assert_eq!(empty.growth_dimension_bound(),Ok(0));
        assert_eq!(empty.growth_stage(usize::MAX,0),Ok(empty.clone()));
        let singleton=Carrier::new(0,BTreeSet::from([vec![]])).unwrap();
        assert_eq!(singleton.growth_dimension_bound(),Ok(0));
        assert_eq!(singleton.growth_stage(0,0),Err(Error::Budget));
        let seed=Carrier::new(1,BTreeSet::from([vec![0],vec![1]])).unwrap();
        assert_eq!(seed.growth_dimension_bound(),Ok(1));
        assert_eq!(seed.saturate_once(2),Err(Error::Budget));
        assert_eq!(seed.growth_history(2,3,2),Err(Error::Budget));
        assert_eq!(seed.growth_history(usize::MAX,3,usize::MAX),Err(Error::Budget));
        assert_eq!(seed.growth_history(2,3,3).unwrap().len(),3);
    }
}

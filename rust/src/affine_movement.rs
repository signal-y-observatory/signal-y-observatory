use crate::{Word, Carrier, Error};
use std::collections::BTreeSet;

/// Ordered originating pair, retained independently of its exact support.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AffineMovement { a: Word, b: Word }
impl AffineMovement {
    pub fn new(a: Word, b: Word) -> Result<Self, Error> {
        Carrier::new(a.len(), BTreeSet::from([a.clone(), b.clone()]))?;
        Ok(Self { a, b })
    }
    pub fn displacement(&self) -> Word {
        self.a.iter().zip(&self.b).map(|(a,b)| (b+3-a)%3).collect()
    }
    fn third(b: &Word, a: &Word) -> Word {
        b.iter().zip(a).map(|(b,a)| (2*b+3-a)%3).collect()
    }
    pub fn history(&self, k: usize, budget: usize) -> Result<Vec<Word>, Error> {
        let len = k.checked_add(1).ok_or(Error::Budget)?;
        if len > budget { return Err(Error::Budget); }
        let mut out = Vec::new();
        out.try_reserve_exact(len).map_err(|_| Error::Budget)?;
        let (mut a,mut b) = (self.a.clone(),self.b.clone());
        for _ in 0..len {
            let c = Self::third(&b,&a);
            out.push(a);
            a=b; b=c;
        }
        Ok(out)
    }
    pub fn support(&self, k: usize) -> Carrier {
        let mut words=BTreeSet::from([self.a.clone()]);
        if k>=1 { words.insert(self.b.clone()); }
        if k>=2 { words.insert(Self::third(&self.b,&self.a)); }
        Carrier::new(self.a.len(),words).expect("validated ternary carrier")
    }
    pub fn period(&self) -> usize { if self.a==self.b {1} else {3} }
    pub fn project(&self,n:usize) -> Result<Self,Error> {
        if n>self.a.len() { return Err(Error::InvalidWidth); }
        Self::new(self.a[..n].to_vec(),self.b[..n].to_vec())
    }
}
#[cfg(test)]
mod tests {
    use super::*;
    fn word(mut z:usize,n:usize)->Word {(0..n).map(|_| {let d=(z%3) as u8;z/=3;d}).collect()}
    fn encode(w:&Word)->usize {w.iter().rev().fold(0,|a,&d|3*a+d as usize)}
    #[test]
    fn exhaustive_contract() {
        let mut pairs=0; let mut horizons=0; let mut projections=0;
        for n in 0..=4 {
            for i in 0..3usize.pow(n as u32) { for j in 0..3usize.pow(n as u32) {
                let a=word(i,n);let b=word(j,n);
                let m=AffineMovement::new(a.clone(),b.clone()).unwrap();
                let r=m.displacement(); pairs+=1;
                for k in 0..=8 {
                    let h=m.history(k,9).unwrap();
                    let expected:Vec<Word>=(0..=k).map(|t|a.iter().zip(&b).map(|(&x,&y)|((x as i32+t as i32*(y as i32-x as i32)).rem_euclid(3)) as u8).collect()).collect();
                    assert_eq!(h,expected);
                    assert_eq!(h.len(),k+1);
                    for p in h.windows(2) { assert_eq!(p[0].iter().zip(&p[1]).map(|(x,y)|(y+3-x)%3).collect::<Word>(),r); }
                    let s=m.support(k);
                    assert_eq!(s.words(),&h.iter().cloned().collect());
                    assert_eq!(s.words().len(),if a==b {1} else {(k+1).min(3)});
                    assert_eq!(m.period(),if a==b {1} else {3});
                    horizons+=1;
                    for p in 0..=n {
                        let q=m.project(p).unwrap();
                        let ph=q.history(k,9).unwrap();
                        assert_eq!(ph,h.iter().map(|w|w[..p].to_vec()).collect::<Vec<_>>());
                        assert_eq!(s.project(p).unwrap(),q.support(k));
                        assert_eq!(q.period(),if a[..p]==b[..p] {1} else {3});
                        for (w,v) in h.iter().zip(&ph) {assert_eq!(encode(w)%3usize.pow(p as u32),encode(v));}
                        projections+=1;
                    }
                }
            }}
        }
        println!("pairs={pairs} horizons={horizons} projections={projections}");
    }
    #[test]
    fn boundaries() {
        assert!(AffineMovement::new(vec![3],vec![0]).is_err());
        assert!(AffineMovement::new(vec![0],vec![]).is_err());
        let m=AffineMovement::new(vec![0],vec![1]).unwrap();
        assert_eq!(m.history(usize::MAX,usize::MAX),Err(Error::Budget));
        assert_eq!(m.history(3,3),Err(Error::Budget));
        assert_eq!(m.project(2),Err(Error::InvalidWidth));
    }
}

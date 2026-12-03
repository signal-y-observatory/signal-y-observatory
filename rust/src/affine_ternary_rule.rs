//! CP-SY-AUD-004.9: finite ternary affine rule, row-major parameter bundle.
use crate::Word;
#[derive(Clone,Debug,PartialEq,Eq)]
pub struct Rule { n:usize, params:Word }
impl Rule {
    pub fn new(n:usize,params:Word)->Option<Self>{
        if params.len()!=n.checked_mul(n.checked_add(1)?)? || params.iter().any(|&v|v>2){return None}
        Some(Self{n,params})
    }
    pub fn pack(&self)->&[u8]{&self.params}
    pub fn residue(&self,k:usize)->Option<&[u8]>{self.params.get(..k)}
    fn valid(&self,x:&[u8])->bool{x.len()==self.n && x.iter().all(|&d|d<3)}
    pub fn linear(&self,x:&[u8])->Option<Word>{
        if !self.valid(x){return None}
        Some(self.params.chunks_exact(self.n+1).map(|row|
            row[..self.n].iter().zip(x).fold(0u8,|s,(&a,&b)|(s+a*b)%3)).collect())
    }
    pub fn eval(&self,x:&[u8])->Option<Word>{
        let mut y=self.linear(x)?;
        for (i,v) in y.iter_mut().enumerate(){*v=(*v+self.params[i*(self.n+1)+self.n])%3;}
        Some(y)
    }
    pub fn locked(&self,a:&[u8],r:&[u8])->Option<(Word,Word)>{
        if !self.valid(r){return None}
        let a=self.eval(a)?;
        let b=a.iter().zip(r).map(|(&x,&d)|(x+d)%3).collect();
        Some((a,b))
    }
    pub fn recover(n:usize,origin:&[u8],columns:&[Word])->Option<Self>{
        if origin.len()!=n || columns.len()!=n || origin.iter().any(|&x|x>2)
            || columns.iter().any(|c|c.len()!=n || c.iter().any(|&x|x>2)){return None}
        let mut params=Vec::with_capacity(n.checked_mul(n.checked_add(1)?)?);
        for i in 0..n {
            for c in columns {params.push((c[i]+3-origin[i])%3);}
            params.push(origin[i]);
        }
        Self::new(n,params)
    }
}
#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::BTreeSet;
    fn digits(mut i:usize,n:usize)->Word{(0..n).map(|_|{let d=(i%3)as u8;i/=3;d}).collect()}
    #[test]
    fn all_small_rules(){
        let mut checks=0;
        for n in 0usize..=2 {
            let width=n*(n+1);
            let mut signatures=BTreeSet::new();
            let mut fibers:Vec<Vec<usize>>=(0..=width).map(|k|vec![0;3usize.pow(k as u32)]).collect();
            let xs:Vec<_>=(0..3usize.pow(n as u32)).map(|i|digits(i,n)).collect();
            for i in 0..3usize.pow(width as u32){
                let rule=Rule::new(n,digits(i,width)).unwrap();
                let origin=rule.eval(&vec![0;n]).unwrap();
                let cols:Vec<_>=(0..n).map(|j|{let mut e=vec![0;n];e[j]=1;rule.eval(&e).unwrap()}).collect();
                assert_eq!(Rule::recover(n,&origin,&cols),Some(rule.clone()));
                assert!(signatures.insert(xs.iter().map(|x|rule.eval(x).unwrap()).collect::<Vec<_>>()));
                for k in 0..=width{
                    let residue=rule.residue(k).unwrap();
                    let idx=residue.iter().rev().fold(0usize,|a,&b|a*3+b as usize);
                    assert_eq!(idx,i%3usize.pow(k as u32));fibers[k][idx]+=1;
                }
                for a in &xs {for r in &xs {
                    let b:Word=a.iter().zip(r).map(|(&x,&d)|(x+d)%3).collect();
                    let fa=rule.eval(a).unwrap();let fb=rule.eval(&b).unwrap();
                    let observed:Word=fa.iter().zip(&fb).map(|(&x,&y)|(y+3-x)%3).collect();
                    let mr=rule.linear(r).unwrap();
                    assert_eq!(observed,mr);
                    assert_eq!((fa,fb)==rule.locked(a,r).unwrap(),mr==*r);
                    checks+=1;
                }}
            }
            assert_eq!(signatures.len(),3usize.pow(width as u32));
            for (k,f) in fibers.iter().enumerate(){assert!(f.iter().all(|&c|c==3usize.pow((width-k)as u32)));}
        }
        println!("affine endpoint checks: {checks}");
    }
    #[test] fn invalid(){assert!(Rule::new(1,vec![0,3]).is_none());assert!(Rule::new(usize::MAX,vec![]).is_none());}
}

// CP-SY-AUD-004.25: ordered composition and finite-field inverse.
impl Rule {
    pub fn identity(n:usize)->Option<Self>{
        let mut p=vec![0;n.checked_mul(n.checked_add(1)?)?];
        for i in 0..n {p[i*(n+1)+i]=1;}
        Self::new(n,p)
    }
    /// self after q
    pub fn compose(&self,q:&Self)->Option<Self>{
        if self.n!=q.n{return None}
        let n=self.n;
        let origin=self.eval(&q.eval(&vec![0;n])?)?;
        let mut cols=Vec::with_capacity(n);
        for j in 0..n {let mut e=vec![0;n];e[j]=1;cols.push(self.eval(&q.eval(&e)?)?);}
        Self::recover(n,&origin,&cols)
    }
    pub fn inverse(&self)->Option<Self>{
        let n=self.n;
        let width=n.checked_mul(2)?;
        let mut a=vec![vec![0u8;width];n];
        for i in 0..n {
            a[i][..n].copy_from_slice(&self.params[i*(n+1)..i*(n+1)+n]);
            a[i][n+i]=1;
        }
        for j in 0..n {
            let pivot=(j..n).find(|&i|a[i][j]!=0)?;
            a.swap(j,pivot);
            let scale=a[j][j];
            for v in &mut a[j]{*v=(*v*scale)%3;}
            for i in 0..n {
                if i==j{continue}
                let c=a[i][j];
                for k in 0..width {a[i][k]=(a[i][k]+3-(c*a[j][k])%3)%3;}
            }
        }
        let mut params=Vec::with_capacity(self.params.len());
        for i in 0..n {
            params.extend_from_slice(&a[i][n..]);
            let t=(0..n).fold(0u8,|s,j|(s+a[i][n+j]*self.params[j*(n+1)+n])%3);
            params.push((3-t)%3);
        }
        Self::new(n,params)
    }
}
#[cfg(test)]
mod reversible_tests {
    use super::*;
    fn digits(mut i:usize,n:usize)->Word{(0..n).map(|_|{let d=(i%3)as u8;i/=3;d}).collect()}
    #[test]
    fn reversible_counts_and_inverse(){
        let mut checked=0;
        for n in 0usize..=3 {
            let xs:Vec<_>=(0..3usize.pow(n as u32)).map(|i|digits(i,n)).collect();
            let identity=Rule::identity(n).unwrap();
            let mut count=0;
            for m in 0..3usize.pow((n*n) as u32) {
                let matrix=digits(m,n*n);
                let mut p=Vec::new();
                for i in 0..n {p.extend_from_slice(&matrix[i*n..(i+1)*n]);p.push(0);}
                let rule=Rule::new(n,p).unwrap();
                let injective=xs.iter().map(|x|rule.eval(x).unwrap()).collect::<std::collections::BTreeSet<_>>().len()==xs.len();
                assert_eq!(rule.inverse().is_some(),injective);
                if !injective{continue}
                for t in &xs {
                    let mut p=rule.pack().to_vec();
                    for i in 0..n {p[i*(n+1)+n]=t[i];}
                    let f=Rule::new(n,p).unwrap();
                    let g=f.inverse().unwrap();
                    assert_eq!(f.compose(&g),Some(identity.clone()));
                    assert_eq!(g.compose(&f),Some(identity.clone()));
                    assert_eq!(g.inverse(),Some(f));
                    count+=1;
                }
                checked+=1;
            }
            assert_eq!(count,[1,6,432,303264][n]);
            println!("dimension {n}: reversible affine rules {count}");
        }
        println!("independent matrices {checked}");
    }
    #[test]
    fn ordered_composition(){
        for a in 0..9 {for b in 0..9 {
            let p=Rule::new(1,digits(a,2)).unwrap();
            let q=Rule::new(1,digits(b,2)).unwrap();
            let r=p.compose(&q).unwrap();
            for x in 0..3 {assert_eq!(r.eval(&[x]),p.eval(&q.eval(&[x]).unwrap()));}
        }}
        assert!(Rule::identity(1).unwrap().compose(&Rule::identity(2).unwrap()).is_none());
    }
}
// CP-SY-AUD-004.41: canonical orbit recovery.
#[derive(Clone,Debug,PartialEq,Eq)]
pub struct OrbitRecord { pub n:usize, pub params:Word, pub origin:Word, pub transient:usize, pub period:usize }
#[derive(Clone,Debug,PartialEq,Eq)]
pub struct OrbitWitness { record:OrbitRecord, history:Vec<Word> }
impl Rule {
    pub fn orbit(&self,origin:&[u8])->Option<OrbitWitness>{
        if !self.valid(origin){return None}
        let mut seen=std::collections::BTreeMap::new();
        let mut history=Vec::new();
        let mut x=origin.to_vec();
        loop {
            if let Some(&mu)=seen.get(&x){
                let period=history.len()-mu;
                return Some(OrbitWitness{record:OrbitRecord{n:self.n,params:self.params.clone(),origin:origin.to_vec(),transient:mu,period},history})
            }
            seen.insert(x.clone(),history.len());
            history.push(x.clone());
            x=self.eval(&x)?;
        }
    }
}
impl OrbitWitness {
    pub fn record(&self)->&OrbitRecord{&self.record}
    pub fn history(&self)->&[Word]{&self.history}
    pub fn state(&self,k:usize)->&[u8]{
        let m=self.record.transient;
        let i=if k<m{k}else{m+(k-m)%self.record.period};
        &self.history[i]
    }
    pub fn admit(record:&OrbitRecord)->Option<Self>{
        if !record.shape_valid(){return None}
        let f=Rule::new(record.n,record.params.clone())?;
        let total=record.transient.checked_add(record.period)?;
        let mut history=Vec::new(); let mut seen=std::collections::BTreeSet::new();
        let mut x=record.origin.clone();
        for _ in 0..total {
            if !seen.insert(x.clone()){return None}
            history.push(x.clone()); x=f.eval(&x)?;
        }
        if x!=history[record.transient]{return None}
        Some(Self{record:record.clone(),history})
    }
}
#[cfg(test)]
mod orbit_tests {
    use super::*;
    fn digits(mut i:usize,n:usize)->Word{(0..n).map(|_|{let d=(i%3)as u8;i/=3;d}).collect()}
    #[test]
    fn all_small_orbits(){
        let mut count=0;
        for n in 0usize..=2 {
            let size=3usize.pow(n as u32);
            for i in 0..3usize.pow((n*(n+1))as u32){
                let f=Rule::new(n,digits(i,n*(n+1))).unwrap();
                for j in 0..size{
                    let a=digits(j,n);
                    let w=f.orbit(&a).unwrap();
                    let r=w.record();
                    assert!(r.transient<=n && r.period>0 && r.transient+r.period<=size);
                    assert_eq!(w.history().len(),r.transient+r.period);
                    assert_eq!(w.history().iter().collect::<std::collections::BTreeSet<_>>().len(),w.history().len());
                    assert_eq!(w.state(0),a);
                    let mut x=a;
                    for k in 0..=3*size{assert_eq!(w.state(k),x);x=f.eval(&x).unwrap();}
                    assert_eq!(OrbitWitness::admit(r),Some(w.clone()));
                    for (m,l) in [(r.transient+1,r.period),(r.transient,r.period*2),(r.transient,0)]{
                        let mut bad=r.clone();bad.transient=m;bad.period=l;
                        assert!(OrbitWitness::admit(&bad).is_none());
                    }
                    count+=1;
                }
            }
        }
        println!("canonical orbit witnesses: {count}");
    }
}
impl OrbitRecord {
    /// Validate raw fields before any orbit traversal.
    pub fn shape_valid(&self)->bool{
        let n=self.n;
        let Some(width)=n.checked_add(1).and_then(|m|n.checked_mul(m)) else{return false};
        let Some(total)=self.transient.checked_add(self.period) else{return false};
        if self.params.len()!=width || self.origin.len()!=n ||
            self.params.iter().chain(&self.origin).any(|&d|d>2) ||
            self.transient>n || self.period==0{return false}
        // If 3^n exceeds usize, every representable total is below it.
        let mut cap=1usize;
        for _ in 0..n {
            match cap.checked_mul(3){Some(c)=>cap=c,None=>return true}
        }
        total<=cap
    }
}
#[cfg(test)]
mod orbit_boundary_tests {
    use super::*;
    #[test]
    fn malformed_and_machine_boundaries(){
        let f=Rule::new(1,vec![1,1]).unwrap();
        let w=f.orbit(&[0]).unwrap();
        let r=w.record().clone();
        assert!(r.shape_valid());
        assert_eq!(w.state(usize::MAX),w.state(usize::MAX%3));
        let mut bad=Vec::new();
        let mut b=r.clone();b.n=usize::MAX;bad.push(b);
        let mut b=r.clone();b.n=usize::MAX/2;bad.push(b);
        let mut b=r.clone();b.params.push(0);bad.push(b);
        let mut b=r.clone();b.params[0]=3;bad.push(b);
        let mut b=r.clone();b.origin.clear();bad.push(b);
        let mut b=r.clone();b.origin[0]=255;bad.push(b);
        let mut b=r.clone();b.period=0;bad.push(b);
        let mut b=r.clone();b.transient=1;b.period=usize::MAX;bad.push(b);
        let mut b=r.clone();b.transient=2;bad.push(b);
        let mut b=r.clone();b.period=4;bad.push(b);
        for b in bad{assert!(!b.shape_valid());assert!(OrbitWitness::admit(&b).is_none());}
        let n=usize::BITS as usize;
        let big=OrbitRecord{n,params:vec![0;n*(n+1)],origin:vec![0;n],transient:0,period:1};
        assert!(big.shape_valid());
        assert!(OrbitWitness::admit(&big).is_some());
        // Shape-valid but noncanonical: early repeat or no return by claimed length.
        for l in [1,2] {let mut b=r.clone();b.period=l;assert!(b.shape_valid());assert!(OrbitWitness::admit(&b).is_none());}
        println!("raw boundary cases: 10 malformed, 2 noncanonical, 1 large dimension, max index");
    }
}
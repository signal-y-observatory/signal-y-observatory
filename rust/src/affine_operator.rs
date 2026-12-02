//! Anchored operator lift on fixed Gaussian integer carriers.
use crate::affine_hermitian::Gaussian;
use crate::affine_hermitian_displacement::{delta,recover};
#[derive(Clone,Debug,PartialEq,Eq)]
pub struct Locked<const N:usize>{anchor:[Gaussian;N],referent:[Gaussian;N]}
impl<const N:usize> Locked<N>{
 pub fn encode(anchor:[Gaussian;N],referent:[Gaussian;N])->Option<Self>{
   recover(&anchor,&referent)?;
   Some(Self{anchor,referent})
 }
 pub fn from_endpoints(a:[Gaussian;N],b:[Gaussian;N])->Option<Self>{
   Self::encode(a,delta(&a,&b)?)
 }
 pub fn decode(&self)->[Gaussian;N]{self.anchor}
 pub fn referent(&self)->[Gaussian;N]{self.referent}
 pub fn endpoints(&self)->Option<([Gaussian;N],[Gaussian;N])>{Some((self.anchor,recover(&self.anchor,&self.referent)?))}
 pub fn lift<F>(&self,f:F)->Option<Self> where F:FnOnce([Gaussian;N])->Option<[Gaussian;N]>{
   Self::encode(f(self.anchor)?,self.referent)
 }
}
#[cfg(test)]
mod tests{
 use super::*;
 use crate::affine_hermitian::{plus,imag};
 #[test]fn anchor_roundtrip_and_composition(){
 for a in -5..=5{for b in -5..=5{for r in -5..=5{for s in -5..=5{
 let p=Locked::encode([(a,b)],[(r,s)]).unwrap();
 let (x,y)=p.endpoints().unwrap();
 assert_eq!(Locked::from_endpoints(x,y),Some(p.clone()));
 assert_eq!(p.lift(Some),Some(p.clone()));
 let f=|x:[Gaussian;1]|Some([plus(x[0],(2,-1))?]);
 let g=|x:[Gaussian;1]|Some([imag(x[0])?]);
 let nested=p.lift(g).unwrap().lift(f).unwrap();
 assert_eq!(Some(nested.clone()),p.lift(|x|f(g(x)?)));
 let (u,v)=nested.endpoints().unwrap();
 assert_eq!(delta(&u,&v),Some(p.referent()));
 }}}}
 }
 #[test]fn boundaries(){
 assert!(Locked::encode([(i64::MAX,0)],[(1,0)]).is_none());
 let p=Locked::encode([(0,0)],[(1,0)]).unwrap();
 assert!(p.lift(|_|Some([(i64::MAX,0)])).is_none());
 assert!(Locked::from_endpoints([(i64::MIN,0)],[(i64::MAX,0)]).is_none());
 assert_eq!(Locked::encode([],[]).unwrap().lift(Some),Locked::encode([],[]));
 }
}

//! Fixed-dimensional Gaussian integer movement and displacement.
use crate::affine_hermitian::{Gaussian,plus};
use crate::affine_heap::movement;
pub fn delta<const N:usize>(a:&[Gaussian;N],b:&[Gaussian;N])->Option<[Gaussian;N]>{
 let mut r=[(0,0);N];
 for i in 0..N {r[i]=(b[i].0.checked_sub(a[i].0)?,b[i].1.checked_sub(a[i].1)?);}
 Some(r)
}
pub fn recover<const N:usize>(a:&[Gaussian;N],r:&[Gaussian;N])->Option<[Gaussian;N]>{
 let mut b=[(0,0);N];for i in 0..N{b[i]=plus(a[i],r[i])?;}Some(b)
}
pub fn move_fixed<const N:usize>(a:&[Gaussian;N],b:&[Gaussian;N],c:&[Gaussian;N])->Option<[Gaussian;N]>{
 let mut x=[(0,0);N];
 for i in 0..N{x[i]=(movement(a[i].0,b[i].0,c[i].0)?,movement(a[i].1,b[i].1,c[i].1)?);}
 Some(x)
}
#[cfg(test)]
mod tests{
 use super::*;
 #[test]fn recovery(){
 for x in -3..=3{for y in -3..=3{for u in -3..=3{for v in -3..=3{
 let a=[(x,y),(u,v)];let b=[(u,x),(v,y)];let c=[(v,u),(y,x)];
 assert_eq!(recover(&a,&delta(&a,&b).unwrap()),Some(b));
 assert_eq!(delta(&a,&move_fixed(&a,&b,&c).unwrap()),delta(&b,&c));
 }}}}
 }
 #[test]fn bounds(){
 assert_eq!(delta(&[(i64::MIN,0)],&[(i64::MAX,0)]),None);
 assert_eq!(recover(&[(i64::MAX,0)],&[(1,0)]),None);
 assert_eq!(move_fixed(&[(i64::MAX,0)],&[(i64::MIN,0)],&[(i64::MIN,0)]),Some([(i64::MAX,0)]));
 assert_eq!(delta(&[],&[]),Some([]));
 }
}

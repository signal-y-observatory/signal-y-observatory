//! Integer Euclidean metric corresponding to SignalY.AffineMetric.
pub fn dot<const N:usize>(a:&[i64;N],b:&[i64;N])->Option<i128>{
 let mut s=0i128;
 for i in 0..N{s=s.checked_add(i128::from(a[i])*i128::from(b[i]))?;}
 Some(s)
}
pub fn norm_squared<const N:usize>(a:&[i64;N])->Option<i128>{dot(a,a)}
pub fn polarization<const N:usize>(a:&[i64;N],b:&[i64;N])->Option<i128>{
 let mut ab=[0;N];
 for i in 0..N{ab[i]=a[i].checked_add(b[i])?;}
 let d=norm_squared(&ab)?.checked_sub(norm_squared(a)?)?.checked_sub(norm_squared(b)?)?;
 if d%2!=0{return None}
 Some(d/2)
}
pub fn complementary<const N:usize>(r:&[i64;N],u:&[i64;N],v:&[i64;N])->Option<bool>{
 for i in 0..N{if i128::from(u[i])+i128::from(v[i])!=i128::from(r[i]){return Some(false)}}
 if dot(u,v)?!=0{return Some(false)}
 Some(norm_squared(r)?==norm_squared(u)?.checked_add(norm_squared(v)?)?)
}
#[cfg(test)]
mod tests{
use super::*;
#[test]fn metric(){
 for a in -5..=5{for b in -5..=5{for c in -5..=5{for d in -5..=5{
 let x=[a,b];let y=[c,d];
 assert_eq!(dot(&x,&y),dot(&y,&x));
 assert_eq!(polarization(&x,&y),dot(&x,&y));
 assert_eq!(norm_squared(&x)==Some(0),x==[0,0]);
 }}}}
}
#[test]fn complementary_recovery(){
 for a in -8..=8{for b in -8..=8{
 assert_eq!(complementary(&[a,b],&[a,0],&[0,b]),Some(true));
 }}
 assert_eq!(complementary(&[2,0],&[1,0],&[1,0]),Some(false));
 assert_eq!(complementary(&[3,1],&[1,0],&[0,1]),Some(false));
}
#[test]fn checked_boundaries(){
 assert_eq!(norm_squared(&[i64::MIN,i64::MIN]),None);
 assert_eq!(polarization(&[i64::MAX],&[1]),None);
 assert_eq!(dot(&[],&[]),Some(0));
}
}

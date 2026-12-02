//! Finite Gaussian integer Hermitian carrier.
use crate::affine_hermitian::{Gaussian,inner,energy,plus,imag};
pub fn pair_inner<const N:usize>(a:&[Gaussian;N],b:&[Gaussian;N])->Option<(i128,i128)>{
 let mut s=(0i128,0i128);
 for i in 0..N{let v=inner(a[i],b[i])?;s=(s.0.checked_add(v.0)?,s.1.checked_add(v.1)?);}
 Some(s)
}
pub fn vector_energy<const N:usize>(a:&[Gaussian;N])->Option<i128>{
 let mut s=0i128;for &v in a{s=s.checked_add(energy(v)?)?;}Some(s)
}
pub fn polarization<const N:usize>(a:&[Gaussian;N],b:&[Gaussian;N])->Option<(i128,i128)>{
 let mut ab=[(0,0);N];let mut ai=[(0,0);N];
 for i in 0..N{ab[i]=plus(a[i],b[i])?;ai[i]=plus(a[i],imag(b[i])?)?;}
 let ea=vector_energy(a)?;let eb=vector_energy(b)?;
 let re=vector_energy(&ab)?.checked_sub(ea)?.checked_sub(eb)?;
 let im=vector_energy(&ai)?.checked_sub(ea)?.checked_sub(eb)?;
 if re%2!=0||im%2!=0{return None}Some((re/2,(im/2).checked_neg()?))
}
pub fn complementary<const N:usize>(r:&[Gaussian;N],u:&[Gaussian;N],v:&[Gaussian;N])->Option<bool>{
 for i in 0..N{if plus(u[i],v[i])?!=r[i]{return Some(false)}}
 if pair_inner(u,v)?!=(0,0){return Some(false)}
 Some(vector_energy(r)?==vector_energy(u)?.checked_add(vector_energy(v)?)?)
}
#[cfg(test)]
mod tests{
 use super::*;
 #[test]fn vectors(){
 for x in -4..=4{for y in -4..=4{for u in -4..=4{for v in -4..=4{
 let a=[(x,y),(u,v)];let b=[(v,u),(y,x)];
 assert_eq!(polarization(&a,&b),pair_inner(&a,&b));
 assert_eq!(pair_inner(&a,&a),Some((vector_energy(&a).unwrap(),0)));
 assert_eq!(complementary(&a,&[(x,y),(0,0)],&[(0,0),(u,v)]),Some(true));
 }}}}
 }
 #[test]fn boundaries(){
 assert_eq!(vector_energy(&[]),Some(0));
 assert_eq!(vector_energy(&[(i64::MIN,i64::MIN)]),None);
 assert_eq!(complementary(&[(2,0)],&[(1,0)],&[(1,0)]),Some(false));
 assert_eq!(complementary(&[(0,0)],&[(1,0)],&[(0,0)]),Some(false));
 }
}

//! Gaussian integer Hermitian metric; checked widened arithmetic.
pub type Gaussian = (i64,i64);
pub fn inner(a:Gaussian,b:Gaussian)->Option<(i128,i128)>{
 let (x,y)=(i128::from(a.0),i128::from(a.1));let (u,v)=(i128::from(b.0),i128::from(b.1));
 Some(((x*u).checked_add(y*v)?,(x*v).checked_sub(y*u)?))
}
pub fn energy(a:Gaussian)->Option<i128>{Some(inner(a,a)?.0)}
pub fn plus(a:Gaussian,b:Gaussian)->Option<Gaussian>{Some((a.0.checked_add(b.0)?,a.1.checked_add(b.1)?))}
pub fn imag(a:Gaussian)->Option<Gaussian>{Some((a.1.checked_neg()?,a.0))}
pub fn polarization(a:Gaussian,b:Gaussian)->Option<(i128,i128)>{
 let ea=energy(a)?;let eb=energy(b)?;
 let re=energy(plus(a,b)?)?.checked_sub(ea)?.checked_sub(eb)?;
 let im=energy(plus(a,imag(b)?)?)?.checked_sub(ea)?.checked_sub(eb)?;
 if re%2!=0||im%2!=0{return None}
 Some((re/2,(im/2).checked_neg()?))
}
#[cfg(test)]
mod tests{
 use super::*;
 #[test]fn identities(){
 for x in -5..=5{for y in -5..=5{for u in -5..=5{for v in -5..=5{
 let a=(x,y);let b=(u,v);
 let h=inner(a,b).unwrap();let rev=inner(b,a).unwrap();
 assert_eq!(h,(rev.0,-rev.1));assert_eq!(polarization(a,b),Some(h));
 assert_eq!(inner(a,a),Some((energy(a).unwrap(),0)));
 assert_eq!(energy(imag(a).unwrap()),energy(a));
 assert_eq!(energy(a)==Some(0),a==(0,0));
 }}}}
 }
 #[test]fn boundaries(){
 assert_eq!(energy((i64::MIN,i64::MIN)),None);
 assert_eq!(imag((0,i64::MIN)),None);
 assert_eq!(polarization((i64::MAX,0),(1,0)),None);
 assert_eq!(inner((1,0),(0,1)),Some((0,1)));
 }
}

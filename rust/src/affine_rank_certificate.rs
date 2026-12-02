use crate::affine_linear_carrier::observe;
pub fn certify<const N:usize,const M:usize>(f:&[[i64;N];M],g:&[[i64;M];N],d:i64)->Option<bool>{
 if d==0{return Some(false)}
 for i in 0..N{for j in 0..N{
 let mut s=0i128;
 for k in 0..M{s=s.checked_add(i128::from(g[i][k])*i128::from(f[k][j]))?;}
 if s!=if i==j{i128::from(d)}else{0}{return Some(false)}
 }}
 Some(true)
}
pub fn recover<const N:usize,const M:usize>(f:&[[i64;N];M],g:&[[i64;M];N],d:i64,t:&[i64;M],y:&[i64;M])->Option<[i64;N]>{
 if certify(f,g,d)!=Some(true){return None}
 let mut x=[0;N];
 for i in 0..N{
 let mut s=0i128;
 for k in 0..M{
 let delta=i128::from(y[k])-i128::from(t[k]);
 s=s.checked_add(i128::from(g[i][k]).checked_mul(delta)?)?;
 }
 let divisor=i128::from(d);
 if s.checked_rem(divisor)?!=0{return None}
 x[i]=i64::try_from(s.checked_div(divisor)?).ok()?;
 }
 if observe(f,t,&x)==Some(*y){Some(x)}else{None}
}
#[cfg(test)]
mod tests{
use super::*;
#[test]fn scaled_recovery(){
 let f=[[2,0],[0,2],[1,1]];let g=[[1,0,0],[0,1,0]];let t=[3,-4,5];
 assert_eq!(certify(&f,&g,2),Some(true));
 for a in -8..=8{for b in -8..=8{let x=[a,b];let y=observe(&f,&t,&x).unwrap();assert_eq!(recover(&f,&g,2,&t,&y),Some(x));}}
 assert_eq!(recover(&f,&g,2,&t,&[4,-4,5]),None);
 assert_eq!(recover(&f,&g,2,&t,&[3,-4,6]),None);
 assert_eq!(certify(&f,&g,0),Some(false));
 assert_eq!(certify(&f,&g,1),Some(false));
}
#[test]fn signed_and_bounds(){
 assert_eq!(recover(&[[2]],&[[-1]],-2,&[0],&[-8]),Some([-4]));
 assert_eq!(recover(&[[1]],&[[1]],1,&[i64::MIN],&[i64::MAX]),None);
 assert_eq!(certify(&[[i64::MAX];3],&[[i64::MAX;3]],1),None);
}
}

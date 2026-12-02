//! Certified integer affine left-inverse candidate checks.
use crate::affine_linear_carrier::observe;
pub fn left_inverse<const N:usize,const M:usize>(f:&[[i64;N];M],g:&[[i64;M];N],t:&[i64;M],u:&[i64;N])->Option<bool>{
    for i in 0..N {
        for j in 0..N {
            let mut s=0i128;
            for k in 0..M {s=s.checked_add(i128::from(g[i][k])*i128::from(f[k][j]))?;}
            if s!=i128::from(i==j){return Some(false)}
        }
        let mut s=i128::from(u[i]);
        for k in 0..M {s=s.checked_add(i128::from(g[i][k])*i128::from(t[k]))?;}
        if s!=0{return Some(false)}
    }
    Some(true)
}
pub fn recover<const N:usize,const M:usize>(f:&[[i64;N];M],g:&[[i64;M];N],t:&[i64;M],u:&[i64;N],y:&[i64;M])->Option<[i64;N]>{
    if left_inverse(f,g,t,u)!=Some(true){return None}
    let x=observe(g,u,y)?;
    if observe(f,t,&x)==Some(*y){Some(x)}else{None}
}
#[cfg(test)]
mod tests{
use super::*;
#[test]fn rectangular_recovery(){
let f=[[1,0],[0,1],[2,3]];let g=[[1,0,0],[0,1,0]];let t=[3,-4,5];let u=[-3,4];
assert_eq!(left_inverse(&f,&g,&t,&u),Some(true));
for a in -8..=8{for b in -8..=8{let x=[a,b];let y=observe(&f,&t,&x).unwrap();assert_eq!(recover(&f,&g,&t,&u,&y),Some(x));}}
assert_eq!(recover(&f,&g,&t,&u,&[3,-4,6]),None);
}
#[test]fn reject_invalid(){
assert_eq!(left_inverse(&[[1,1]],&[[1],[0]],&[0],&[0,0]),Some(false));
assert_eq!(left_inverse(&[[1]],&[[1]],&[2],&[0]),Some(false));
assert_eq!(left_inverse(&[[i64::MAX];3],&[[i64::MAX;3]],&[0;3],&[0]),None);
}
}

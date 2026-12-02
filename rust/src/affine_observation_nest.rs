//! Nested integer observations; checked outputs, exact widened displacement.
use crate::affine_observation::{observe,recover};
pub fn nested(m:i64,t:i64,n:i64,u:i64,x:i64)->Option<i64>{
    observe(n,u,observe(m,t,x)?)
}
pub fn backward(m:i64,t:i64,n:i64,u:i64,z:i64)->Option<i64>{
    recover(m,t,recover(n,u,z)?)
}
pub fn joint_recover(m:i64,t:i64,n:i64,u:i64,y:i64,z:i64)->Option<i64>{
    let x=if m!=0{recover(m,t,y)?}else{recover(n,u,z)?};
    if observe(m,t,x)==Some(y)&&observe(n,u,x)==Some(z){Some(x)}else{None}
}
pub fn displacement(m:i64,a:i64,b:i64)->i128{
    i128::from(m)*(i128::from(b)-i128::from(a))
}
#[cfg(test)]
mod tests{
use super::*;
#[test]fn nested_and_joint(){
for m in -3..=3{for n in -3..=3{for x in -8..=8{
let y=observe(m,2,x).unwrap();let z=observe(n,-3,x).unwrap();
assert_eq!(nested(m,2,n,-3,x),Some(n*y-3));
if m!=0&&n!=0{assert_eq!(backward(m,2,n,-3,n*y-3),Some(x));}
assert_eq!(joint_recover(m,2,n,-3,y,z),if m!=0||n!=0{Some(x)}else{None});
for b in -8..=8{assert_eq!(displacement(m,x,b),i128::from(observe(m,2,b).unwrap())-i128::from(y));}
}}}
}
#[test]fn boundaries(){
assert_eq!(joint_recover(0,2,1,0,3,7),None);
assert_eq!(nested(i64::MAX,0,0,1,2),None);
assert_eq!(displacement(i64::MIN,i64::MIN,i64::MAX),i128::from(i64::MIN)*(i128::from(i64::MAX)-i128::from(i64::MIN)));
}
}

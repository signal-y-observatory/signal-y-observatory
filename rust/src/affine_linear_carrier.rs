//! Finite integer carrier specialization of SignalY.AffineLinearCarrier.
use crate::affine_heap::movement;

pub fn move_carrier<const N: usize>(a: &[i64;N], b: &[i64;N], c: &[i64;N]) -> Option<[i64;N]> {
    let mut out = [0;N];
    for i in 0..N { out[i] = movement(a[i], b[i], c[i])?; }
    Some(out)
}
pub fn displacement<const N: usize>(a: &[i64;N], b: &[i64;N]) -> [i128;N] {
    std::array::from_fn(|i| i128::from(b[i])-i128::from(a[i]))
}
pub fn observe<const N: usize,const M: usize>(matrix: &[[i64;N];M], offset: &[i64;M], x: &[i64;N]) -> Option<[i64;M]> {
    let mut out=[0;M];
    for j in 0..M {
        let mut sum=i128::from(offset[j]);
        for i in 0..N { sum=sum.checked_add(i128::from(matrix[j][i])*i128::from(x[i]))?; }
        out[j]=i64::try_from(sum).ok()?;
    }
    Some(out)
}
pub fn kernel_displacement<const N:usize,const M:usize>(matrix:&[[i64;N];M], a:&[i64;N], b:&[i64;N])->Option<bool>{
    let d=displacement(a,b);
    for row in matrix {
        let mut sum=0i128;
        for i in 0..N { sum=sum.checked_add(i128::from(row[i]).checked_mul(d[i])?)?; }
        if sum!=0{return Some(false)}
    }
    Some(true)
}
#[cfg(test)]
mod tests {
 use super::*;
 #[test] fn carrier_recovery(){
    for i in -4..=4 { for j in -4..=4 { for k in -4..=4 {
      let a=[i,j,k];let b=[k,i,j];let c=[j,k,i];
      let x=move_carrier(&a,&b,&c).unwrap();
      assert_eq!(move_carrier(&x,&c,&b),Some(a));
      assert_eq!(move_carrier(&a,&x,&c),Some(b));
      assert_eq!(move_carrier(&b,&a,&x),Some(c));
    }}}
    assert_eq!(move_carrier(&[i64::MAX],&[i64::MIN],&[i64::MAX]),None);
    assert_eq!(move_carrier(&[],&[],&[]),Some([]));
 }
 #[test] fn fibers(){
    let matrices=[[[1,0],[0,1]],[[1,1],[2,2]],[[0,0],[0,0]],[[2,-3],[4,1]]];
    for matrix in matrices {for i in -3..=3{for j in -3..=3{for k in -3..=3{for l in -3..=3{
        let a=[i,j];let b=[k,l];let offset=[7,-2];
        let fa=observe(&matrix,&offset,&a).unwrap();let fb=observe(&matrix,&offset,&b).unwrap();
        assert_eq!(kernel_displacement(&matrix,&a,&b),Some(fa==fb));
    }}}}}
 }
 #[test]fn boundaries(){
   assert_eq!(observe(&[[i64::MAX,i64::MAX,i64::MAX]],&[0],&[i64::MAX;3]),None);
   assert_eq!(kernel_displacement(&[[i64::MIN,i64::MIN]],&[i64::MIN;2],&[i64::MAX;2]),None);
   assert_eq!(kernel_displacement(&[[1,1]],&[1,2],&[2,1]),Some(true));
 }
}

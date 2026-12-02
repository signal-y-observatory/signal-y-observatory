//! Checked integer affine observation, matching SignalY.AffineObservation.
pub fn observe(m:i64,t:i64,x:i64)->Option<i64>{
    i64::try_from(i128::from(m)*i128::from(x)+i128::from(t)).ok()
}
pub fn same_fiber(m:i64,x:i64,y:i64)->bool{
    m==0 || x==y
}
pub fn recover(m:i64,t:i64,z:i64)->Option<i64>{
    if m==0{return None;}
    let d=i128::from(z)-i128::from(t);
    let m=i128::from(m);
    if d%m!=0{return None;}
    i64::try_from(d/m).ok()
}
#[cfg(test)]
mod tests{
    use super::*;
    #[test]fn fibers(){
        for m in -4..=4{for t in -4..=4{for x in -8..=8{for y in -8..=8{
            assert_eq!(same_fiber(m,x,y),observe(m,t,x)==observe(m,t,y));
            if m!=0{assert_eq!(recover(m,t,observe(m,t,x).unwrap()),Some(x));}
        }}}}
    }
    #[test]fn boundaries(){
        assert_eq!(observe(i64::MIN,0,i64::MIN),None);
        assert_eq!(recover(-1,0,i64::MIN),None);
        assert_eq!(recover(2,0,3),None);
        assert_eq!(recover(0,0,0),None);
        assert_eq!(recover(1,i64::MIN,-1),Some(i64::MAX));
    }
}

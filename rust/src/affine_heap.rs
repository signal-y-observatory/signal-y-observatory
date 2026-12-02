//! Integer specialization of SignalY.AffineHeap.movement.
pub fn movement(a: i64, b: i64, c: i64) -> Option<i64> {
    i64::try_from(i128::from(a) - i128::from(b) + i128::from(c)).ok()
}
#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn recovery_and_identity() {
        for a in -8..=8 { for b in -8..=8 { for c in -8..=8 {
            let x = movement(a,b,c).unwrap();
            assert_eq!(movement(x,c,b),Some(a));
            assert_eq!(movement(a,x,c),Some(b));
            assert_eq!(movement(b,a,x),Some(c));
            assert_eq!(movement(a,b,b),Some(a));
            assert_eq!(movement(b,b,a),Some(a));
            assert_eq!(movement(a,b,a),Some(2*a-b));
        }}}
    }
    #[test]
    fn bounds() {
        assert_eq!(movement(i64::MAX,i64::MIN,i64::MIN),Some(i64::MAX));
        assert_eq!(movement(i64::MIN,i64::MAX,i64::MAX),Some(i64::MIN));
        assert_eq!(movement(i64::MAX,i64::MIN,i64::MAX),None);
        assert_eq!(movement(i64::MIN,i64::MAX,i64::MIN),None);
    }
}

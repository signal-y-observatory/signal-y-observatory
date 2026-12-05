//! Native checks for the bounded arithmetic and certificate contract in §7.320.5.

/// Dot product with each signed product and left-to-right partial sum checked.
pub fn checked_dot_i64(pairs: &[(i64, i64)]) -> Option<i64> {
    pairs
        .iter()
        .try_fold(0_i64, |acc, &(a, b)| acc.checked_add(a.checked_mul(b)?))
}

/// A numerator, positive denominator, inverse, and two exact modulus multiples.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Certificate {
    pub numerator: i64,
    pub denominator: i64,
    pub inverse: i64,
    pub residue_multiple: i64,
    pub inverse_multiple: i64,
}

/// Check exact integer equations in a wider carrier, without wrapping.
pub fn check(q: u64, a_bound: u64, d_bound: u64, r: i64, c: Certificate) -> bool {
    let a = i128::from(c.numerator);
    let b = i128::from(c.denominator);
    let qi = i128::from(q);
    q > 1
        && b > 0
        && c.denominator.unsigned_abs() <= d_bound
        && c.numerator.unsigned_abs() <= a_bound
        && a - i128::from(r) * b == qi * i128::from(c.residue_multiple)
        && b * i128::from(c.inverse) - 1 == qi * i128::from(c.inverse_multiple)
}

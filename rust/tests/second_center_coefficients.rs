//! Finite regression for §7.333's row arithmetic. This does not implement
//! arbitrary invisible endomorphism groups or constitute a Rust refinement.
#[test]
fn signed_unit_cancellation_and_return_coordinates() {
    let mut comparisons = 0usize;
    for p in [2i64, 3, 5, 7, 11] {
        for n in 0..=4 {
            let q = p.pow(n);
            for s in -q..=q {
                for t in -2..=2 {
                    let h = q * (t - 1);
                    let d = s * (1 + p * t) + h;
                    assert_eq!(d.rem_euclid(q) == 0, s.rem_euclid(q) == 0);
                    assert_eq!((p*d).rem_euclid(p*q) == 0, d.rem_euclid(q) == 0);
                    comparisons += 2;
                }
            }
        }
    }
    println!("unit and return comparisons: {comparisons}");
}

#[test]
fn order_p_generator_exact_row_threshold() {
    let mut comparisons = 0usize;
    let mut lift_comparisons = 0usize;
    for p in [2i64, 3, 5, 7, 11] {
        for ai in 1u32..=4 {
            for aj in 1u32..=4 {
                let q = p.pow(ai);
                for c in -q..=q {
                    let zero = (c * p.pow(aj-1)).rem_euclid(q) == 0;
                    let at_threshold = c.rem_euclid(p.pow((ai+1).saturating_sub(aj))) == 0;
                    assert_eq!(zero, at_threshold);
                    if zero {
                        let x = (c + 3).rem_euclid(p.pow(aj));
                        for (u,v) in [(-2,-1),(-1,2),(2,-1)] {
                            let moved = (c+q*u)*(x+p.pow(aj)*v);
                            assert_eq!(moved.rem_euclid(q), (c*x).rem_euclid(q));
                            lift_comparisons += 1;
                        }
                    }
                    comparisons += 1;
                }
            }
        }
    }
    println!("invisible coefficient comparisons: {comparisons}");
    println!("row-product lift comparisons: {lift_comparisons}");
}

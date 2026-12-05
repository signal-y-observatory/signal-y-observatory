//! Independent finite observations of skewed integer matrices for §7.320.2.
fn observe(q: i64, d0: i64, d1: i64, [x, y]: [i64; 2]) -> usize {
    let b0 = (d0 * x - (d0 + d1) * y).rem_euclid(q);
    let b1 = (d1 * y).rem_euclid(q);
    (b0 + q * b1) as usize
}

#[test]
fn observed_fibers_have_exact_uniform_precision_and_free_directions() {
    let (mut points, mut forced_collisions, mut free_collisions) = (0, 0, 0);
    for p in [2_i64, 3, 5] {
        for e in 1..=3_u32 {
            let q = p.pow(e);
            for depth in 0..=e {
                // Unimodular row and column additions turn diag(1,p^depth)
                // into this skewed matrix. Directly observe its original action.
                let d1 = p.pow(depth);
                let k = p.pow(e - depth);
                let finer = p * k;
                let mut fibers = vec![None; q.pow(2) as usize];
                for x in 0..q {
                    for y in 0..q {
                        let key = observe(q, 1, d1, [x, y]);
                        let retained = [x.rem_euclid(k), y.rem_euclid(k)];
                        if let Some(old) = fibers[key].replace(retained) {
                            assert_eq!(old, retained);
                        }
                        // Transport the second diagonal direction back to the
                        // original basis. For zero loss this aliases only as
                        // signed lifts, not as two distinct inputs modulo q.
                        let shift = [x + k, y + k];
                        assert_eq!(key, observe(q, 1, d1, shift));
                        assert_ne!(x.rem_euclid(finer), shift[0].rem_euclid(finer));
                        if depth > 0 {
                            assert_ne!(x.rem_euclid(q), shift[0].rem_euclid(q));
                            forced_collisions += 1;
                        } else {
                            assert_eq!(x.rem_euclid(q), shift[0].rem_euclid(q));
                        }
                        points += 1;
                    }
                }
            }
            // Free coordinate is visible in input precision one but does not
            // change either observed row of the rank-deficient original map.
            for x in 0..q {
                for y in 0..q {
                    assert_eq!(observe(q, 1, 0, [x, y]), observe(q, 1, 0, [x + 1, y + 1]));
                    assert_ne!(y.rem_euclid(p), (y + 1).rem_euclid(p));
                    free_collisions += 1;
                }
            }
        }
    }
    println!("{points} full-column observations; {forced_collisions} in-carrier sharp collisions; {free_collisions} free-direction collisions");
}

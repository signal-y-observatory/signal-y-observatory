use signal_y_rust::fixed_width_reconstruction::{check, checked_dot_i64, Certificate};

#[test]
fn every_native_prefix_and_width_boundary() {
    for mut code in 0..25_usize.pow(3) {
        let pairs: Vec<_> = (0..3)
            .map(|_| {
                let digit = (code % 25) as i64;
                code /= 25;
                (digit / 5 - 2, digit % 5 - 2)
            })
            .collect();
        for n in 0..=3 {
            let prefix = &pairs[..n];
            let exact: i128 = prefix
                .iter()
                .map(|&(a, b)| i128::from(a) * i128::from(b))
                .sum();
            assert!(exact.abs() <= n as i128 * 4);
            assert_eq!(checked_dot_i64(prefix), i64::try_from(exact).ok());
        }
    }
    let max = i64::MAX;
    let min = i64::MIN;
    assert_eq!(checked_dot_i64(&[(max, 1)]), Some(max));
    assert_eq!(checked_dot_i64(&[(min, 1)]), Some(min));
    assert_eq!(checked_dot_i64(&[(min, -1)]), None);
    assert_eq!(checked_dot_i64(&[(max, 1), (1, 1), (-1, 1)]), None);
    assert_eq!(checked_dot_i64(&[(min, 1), (-1, 1), (1, 1)]), None);
    eprintln!("62500 bounded prefixes plus signed endpoint and intermediate-overflow checks");
}

#[test]
fn reconstruction_and_tampered_witnesses() {
    let mut accepts = 0;
    let mut collisions = 0;
    for q in 2_u64..=50 {
        let qi = q as i64;
        for r in 0..qi {
            let mut group: Vec<Certificate> = Vec::new();
            for b in 1_i64..=5 {
                let inv = (0..qi).find(|u| (u * b).rem_euclid(qi) == 1);
                for a in -4_i64..=4 {
                    let diff = a - r * b;
                    if let Some(u) = inv.filter(|_| diff.rem_euclid(qi) == 0) {
                        let c = Certificate {
                            numerator: a,
                            denominator: b,
                            inverse: u,
                            residue_multiple: diff / qi,
                            inverse_multiple: (b * u - 1) / qi,
                        };
                        assert!(check(q, 4, 5, r, c));
                        assert!(!check(
                            q,
                            4,
                            5,
                            r,
                            Certificate {
                                residue_multiple: c.residue_multiple + 1,
                                ..c
                            }
                        ));
                        assert!(!check(
                            q,
                            4,
                            5,
                            r,
                            Certificate {
                                inverse_multiple: c.inverse_multiple + 1,
                                ..c
                            }
                        ));
                        assert!(!check(
                            q,
                            4,
                            5,
                            r,
                            Certificate {
                                denominator: 0,
                                ..c
                            }
                        ));
                        for d in &group {
                            let same = a * d.denominator == d.numerator * b;
                            if q > 2 * 4 * 5 {
                                assert!(same);
                            } else {
                                collisions += usize::from(!same);
                            }
                        }
                        group.push(c);
                        accepts += 1;
                    }
                }
            }
        }
    }
    assert!(collisions > 0);
    let edge = Certificate {
        numerator: i64::MIN,
        denominator: i64::MAX,
        inverse: i64::MIN,
        residue_multiple: i64::MIN,
        inverse_multiple: i64::MAX,
    };
    assert!(!check(u64::MAX, u64::MAX, u64::MAX, i64::MIN, edge));
    assert!(!check(1, 4, 5, 0, edge));
    eprintln!(
        "{accepts} accepted certificates, {collisions} smaller-modulus distinct-value collisions"
    );
}

#[test]
fn shared_factor_cancellation_costs_one_modulus_factor() {
    let mut checked = 0;
    for p in 2_i64..=7 {
        for q in 2_i64..=15 {
            for x in -12_i64..=12 {
                for y in -12_i64..=12 {
                    assert_eq!(
                        (p * x - p * y).rem_euclid(p * q) == 0,
                        (x - y).rem_euclid(q) == 0
                    );
                    checked += 1;
                }
                assert!((0..p * q).all(|u| (p * x * u).rem_euclid(p * q) != 1));
            }
            assert_eq!((p * q).rem_euclid(p * q), 0);
            assert_ne!(q.rem_euclid(p * q), 0);
        }
    }
    eprintln!("{checked} factor-cancellation checks plus noninvertible denominator searches");
}

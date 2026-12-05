//! Independent finite oracle for §7.319.4. Brute force reads all upper
//! representatives; the proposed formula does not determine admission.
fn egcd(q: i64, a: i64) -> (i64, i64, i64) {
    if a == 0 { return (q.abs(), q.signum(), 0); }
    let (g, s, t) = egcd(a, q.rem_euclid(a));
    (g, t, s - t * q.div_euclid(a))
}

fn capped_valuation(p: i64, mut m: i64, e: u32) -> u32 {
    let mut v = 0;
    while v < e && m % p == 0 {
        m /= p;
        v += 1;
    }
    v
}

#[test]
fn lift_threshold_recovery_and_every_fiber_match_the_finite_oracle() {
    let (mut cases, mut nonempty, mut witness_checks, mut low_only) = (0, 0, 0, 0);
    for (p, max_e) in [(2_i64, 5_u32), (3, 3), (5, 2)] {
        for e in 0..=max_e {
            let q = p.pow(e);
            for h in 0..=e {
                let lo = p.pow(h);
                let w = p.pow(e - h);
                for m in -q..=q {
                    let a = m * lo;
                    let d = p.pow(e.min(h + capped_valuation(p, m, e)));
                    let (g, s, u) = egcd(q, a);
                    assert_eq!(g, d);
                    assert_eq!(q*s + a*u, g);
                    for lower in 0..lo {
                        // Choose a signed lift of the same lower residue, not just its least digit.
                        let x0 = if lower % 2 == 0 { lower - lo } else { lower + lo };
                        let mut buckets = vec![Vec::new(); q as usize];
                        for x in 0..q {
                            if x % lo == lower {
                                buckets[(m*x).rem_euclid(q) as usize].push(x);
                            }
                        }
                        for b in 0..q {
                            // Use signed target representatives as well.
                            let target = if b % 2 == 0 { b - q } else { b };
                            let delta = target - m*x0;
                            let expected = &buckets[b as usize];
                            assert_eq!(!expected.is_empty(), delta % d == 0);
                            if delta % lo == 0 && expected.is_empty() { low_only += 1; }
                            if !expected.is_empty() {
                                nonempty += 1;
                                let t0 = (u*(delta/d)).rem_euclid(w);
                                let step = q/d;
                                assert_eq!(w % step, 0);
                                let mut predicted: Vec<_> = (0..w).filter_map(|t| {
                                    ((t-t0) % step == 0).then_some((x0+lo*t).rem_euclid(q))
                                }).collect();
                                predicted.sort_unstable();
                                assert_eq!(&predicted, expected);
                                assert!(predicted.binary_search(&(x0+lo*t0).rem_euclid(q)).is_ok());
                                for &x in expected {
                                    let recovered = ((x-x0)/lo).rem_euclid(w);
                                    assert_eq!((x0+lo*recovered).rem_euclid(q), x);
                                    assert_eq!((recovered-t0) % step, 0);
                                    witness_checks += 1;
                                }
                            }
                            cases += 1;
                        }
                    }
                }
            }
        }
    }
    assert!(low_only > 0);
    println!("{cases} lift queries; {nonempty} nonempty fibers; {witness_checks} upper witnesses; {low_only} lower solutions with no upper lift");
}

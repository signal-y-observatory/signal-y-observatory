//! Bounded regression for §7.319.2. Signed representatives and digit
//! prefixes are checked independently of the Lean definitions.

fn little_digits(mut x: i64, p: i64, width: u32) -> Vec<i64> {
    (0..width)
        .map(|_| {
            let d = x.rem_euclid(p);
            x = x.div_euclid(p);
            d
        })
        .collect()
}

fn low_raw_product(xs: &[i64], ys: &[i64], h: usize) -> Vec<i64> {
    let mut sum = vec![0; h];
    for (i, &x) in xs.iter().enumerate() {
        for (j, &y) in ys.iter().enumerate() {
            if i + j < h {
                sum[i + j] += x * y;
            }
        }
    }
    sum
}

fn normalize_low(raw: &[i64], p: i64) -> i64 {
    let (mut sum, mut carry, mut place) = (0, 0, 1);
    for &u in raw {
        let s = u + carry;
        sum += place * s.rem_euclid(p);
        carry = s.div_euclid(p);
        place *= p;
    }
    sum
}

#[test]
fn projections_compose_and_retain_only_the_admitted_prefix() {
    let (mut cases, mut chains, mut collisions) = (0, 0, 0);
    // Composite radices are intentional: the projection laws do not require primality.
    for (p, emax) in [(2_i64, 5_u32), (3, 3), (4, 2), (5, 2), (6, 2)] {
        for e in 0..=emax {
            let q = p.pow(e);
            for a in -q..q {
                for r in -q..q {
                    let b = a + r;
                    let m = a - 2 * r;
                    let n = r + 1;
                    let ax = little_digits(a.rem_euclid(q), p, e);
                    let rx = little_digits(r.rem_euclid(q), p, e);
                    for h in 0..=e {
                        let w = p.pow(h);
                        let project = |x: i64| x.rem_euclid(q).rem_euclid(w);
                        assert_eq!(project(a + r), (project(a) + project(r)).rem_euclid(w));
                        assert_eq!(project(a * r), (project(a) * project(r)).rem_euclid(w));
                        assert_eq!((project(b) - project(a)).rem_euclid(w), project(r));
                        assert_eq!((m * b).rem_euclid(q), (m * a + m * r).rem_euclid(q));
                        assert_eq!((m * (n * r).rem_euclid(q)).rem_euclid(q),
                            ((m * n).rem_euclid(q) * r).rem_euclid(q));

                        let hi = h as usize;
                        let raw = low_raw_product(&ax, &rx, hi);
                        assert_eq!(raw, low_raw_product(&ax[..hi], &rx[..hi], hi));
                        assert_eq!(normalize_low(&raw, p), project(a * r));
                        if h < e {
                            let x = a.rem_euclid(w);
                            assert_ne!(x, x + w);
                            assert_eq!(project(x), project(x + w));
                            collisions += 1;
                        }
                        for k in 0..=h {
                            assert_eq!(project(a).rem_euclid(p.pow(k)), a.rem_euclid(p.pow(k)));
                            chains += 1;
                        }
                        cases += 1;
                    }
                }
            }
        }
    }
    println!("{cases} projection cases; {chains} three-depth paths; {collisions} proper-projection collision checks");
}

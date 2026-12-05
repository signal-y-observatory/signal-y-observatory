//! Bounded independent regression for manuscript §7.319.5.
fn decode(q: i64, m: i64, b: i64) -> i64 {
    (b + m).rem_euclid(q) - m
}

#[test]
fn signed_window_and_compatible_families_keep_the_claimed_information() {
    let (mut windows, mut observations, mut paths, mut aliases) = (0, 0, 0, 0);
    for p in 2_i64..=7 {
        for e in 0..=4_u32 {
            let q = p.pow(e);
            for m in 0..=((q - 1) / 2).min(32) {
                // The finite oracle enumerates each signed witness separately.
                let mut inverse = vec![None; q as usize];
                for r in -m..=m {
                    let b = r.rem_euclid(q) as usize;
                    assert_eq!(inverse[b].replace(r), None);
                }
                for (b, expected) in inverse.into_iter().enumerate() {
                    let r = decode(q, m, b as i64);
                    if let Some(witness) = expected {
                        assert_eq!(r, witness);
                        let a = -q - m;
                        let observed = (a + witness).rem_euclid(q) - a.rem_euclid(q);
                        assert_eq!(decode(q, m, observed), witness);
                    } else {
                        assert!(r > m);
                    }
                    observations += 1;
                }
                windows += 1;
            }
            for x in -100..=100_i64 {
                assert_ne!(x + q, x);
                assert_eq!((x + q).rem_euclid(q), x.rem_euclid(q));
                aliases += 1;
                for h in 0..=e {
                    assert_eq!(x.rem_euclid(q).rem_euclid(p.pow(h)), x.rem_euclid(p.pow(h)));
                    paths += 1;
                }
            }
            if q % 2 == 0 {
                let m = q / 2;
                assert_ne!(-m, m);
                assert_eq!((-m).rem_euclid(q), m.rem_euclid(q)); // strict boundary matters
            }
        }
    }
    // All-one ternary prefixes are compatible, satisfy 2*x+1=0 at each level,
    // and are distinct from this bounded set of ordinary integers as families.
    let mut ones = 0_i64;
    for e in 0..=10_u32 {
        let q = 3_i64.pow(e);
        assert_eq!((2 * ones + 1).rem_euclid(q), 0);
        assert_eq!((ones + q).rem_euclid(q), ones);
        ones += q;
    }
    let q = 3_i64.pow(11);
    assert!((-10_000_i64..=10_000).all(|x| x.rem_euclid(q) != ones));
    println!("{windows} signed windows; {observations} finite observations; {paths} compatibility checks; {aliases} unbounded alias checks");
}

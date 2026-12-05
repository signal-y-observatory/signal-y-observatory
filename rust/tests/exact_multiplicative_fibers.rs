//! Bounded independent oracle for the scalar fibers in manuscript §7.319.3.
fn inverse(a: i64, modulus: i64) -> i64 {
    let (mut r, mut next) = (modulus, a.rem_euclid(modulus));
    let (mut t, mut next_t) = (0, 1);
    while next != 0 {
        let q = r / next;
        (r, next) = (next, r - q * next);
        (t, next_t) = (next_t, t - q * next_t);
    }
    assert_eq!(r, 1);
    t.rem_euclid(modulus)
}

#[test]
fn exact_fibers_and_image_match_direct_residue_multiplication() {
    let (mut queries, mut admitted, mut witnesses, mut stamps) = (0, 0, 0, 0);
    for (p, max_e) in [(2_i64, 6_u32), (3, 4), (5, 2), (7, 2)] {
        for e in 0..=max_e {
            let q = p.pow(e);
            for m in -2 * q..=2 * q {
                let (mut u, mut d) = (m, 1);
                while d < q && u % p == 0 {
                    (u, d) = (u / p, d * p);
                }
                let s = q / d;
                let mut oracle = vec![Vec::new(); q as usize];
                for x in 0..q {
                    oracle[(m * x).rem_euclid(q) as usize].push(x);
                }
                let image: Vec<_> = (0..q)
                    .filter(|&b| !oracle[b as usize].is_empty())
                    .collect();
                assert_eq!(image, (0..s).map(|k| d * k).collect::<Vec<_>>());
                assert_eq!(oracle[0], (0..d).map(|k| s * k).collect::<Vec<_>>());
                let inv = if s == 1 { 0 } else { inverse(u, s) };
                for b in 0..q {
                    queries += 1;
                    let actual = &oracle[b as usize];
                    if b % d != 0 {
                        assert!(actual.is_empty());
                        continue;
                    }
                    admitted += 1;
                    let r0 = (inv * (b / d)).rem_euclid(s);
                    let prediction: Vec<_> = (0..d).map(|k| r0 + s * k).collect();
                    assert_eq!(&prediction, actual);
                    assert_eq!(actual.iter().filter(|&&x| x < s).count(), 1);
                    assert!(actual.iter().all(|&x| x.rem_euclid(s) == r0));
                    witnesses += actual.len();
                }
                stamps += 1;
            }
        }
    }
    println!("{stamps} multiplier cases; {queries} target queries; {admitted} nonempty fibers; {witnesses} bounded witnesses");
}

//! Independent finite regression for manuscript §7.320.3. Lean proves the general laws.
fn sub(a: usize, b: usize, n: usize) -> usize {
    (a + n - b) % n
}

fn gcd(mut x: usize, mut y: usize) -> usize {
    while y != 0 {
        (x, y) = (y, x % y);
    }
    x
}

#[test]
fn cyclic_sections_defect_and_splitting() {
    let mut total_sections = 0;
    let mut total_cocycles = 0;
    let mut total_systems = 0;
    for m in 2_usize..=5 {
        for k in 1_usize..=5 {
            let n = m * k;
            let base: Vec<_> = (0..m).collect();
            let defect =
                |s: &[usize], b: usize, c: usize| sub((s[b] + s[c]) % n, s[(b + c) % m], n);
            let mut additive_count = 0;
            let mut cancel_count = 0;
            for mut code in 0..k.pow(m as u32) {
                let section: Vec<_> = (0..m)
                    .map(|b| {
                        let lift = b + m * (code % k);
                        code /= k;
                        lift
                    })
                    .collect();
                let h: Vec<_> = (0..m).map(|b| sub(section[b], base[b], n)).collect();
                assert!(h.iter().all(|x| x % m == 0));
                for x in 0..n {
                    let b = x % m;
                    let r = sub(x, section[b], n);
                    assert_eq!(section[b] % m, b);
                    assert_eq!(r % m, 0);
                    assert_eq!((section[b] + r) % n, x);
                }
                let mut additive = true;
                let mut cancels = true;
                for b in 0..m {
                    for c in 0..m {
                        let bc = (b + c) % m;
                        let observed = defect(&section, b, c);
                        assert_eq!(observed % m, 0);
                        let delta = sub((h[b] + h[c]) % n, h[bc], n);
                        let corrected = (defect(&base, b, c) + delta) % n;
                        assert_eq!(observed, corrected);
                        additive &= (section[b] + section[c]) % n == section[bc];
                        cancels &= corrected == 0;
                        for d in 0..m {
                            assert_eq!(
                                (observed + defect(&section, bc, d)) % n,
                                (defect(&section, c, d) + defect(&section, b, (c + d) % m)) % n
                            );
                            total_cocycles += 1;
                        }
                    }
                }
                additive_count += usize::from(additive);
                cancel_count += usize::from(cancels);
                total_sections += 1;
            }
            assert_eq!(additive_count, cancel_count);
            assert_eq!(additive_count, usize::from(gcd(m, k) == 1));
            if m == k {
                assert_eq!(additive_count, 0);
            }
            total_systems += 1;
        }
    }
    eprintln!("{total_systems} cyclic reductions, {total_sections} section choices, {total_cocycles} cocycle comparisons");
}

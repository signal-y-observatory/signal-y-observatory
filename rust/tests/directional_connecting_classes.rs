//! §7.328.4: exhaustive small cyclic directions and mixed-width diagonal checks.

fn mul(a: [usize; 4], b: [usize; 4], m: [usize; 2]) -> [usize; 4] {
    std::array::from_fn(|i| {
        let (r, c) = (i / 2, i % 2);
        (a[2 * r] * b[c] + a[2 * r + 1] * b[c + 2]) % m[r]
    })
}
fn sub(a: [usize; 4], b: [usize; 4], m: [usize; 2]) -> [usize; 4] {
    std::array::from_fn(|i| (a[i] + m[i / 2] - b[i]) % m[i / 2])
}
fn inverse(a: usize, m: usize) -> usize {
    (0..m).find(|&u| a * u % m == 1).unwrap()
}

#[test]
fn pure_boundaries_and_diagonal_unit_transport() {
    let (mut directions, mut terminal, mut depth, mut units, mut changed, mut beyond_source) =
        (0, 0, 0, 0, 0, 0);
    for p in [2usize, 3, 5] {
        for a in 1..=5 {
            let modulus = p.pow(a);
            for t in 1..=a {
                for d in 0..t {
                    let floor = p.pow(d);
                    let cut = p.pow(t);
                    let x = p.pow(t - 1);
                    assert_eq!(x % floor, 0);
                    assert_ne!(x % cut, 0);
                    let eligible = (0..cut).step_by(floor).filter(|r| p * r % cut == 0).count();
                    assert_eq!(eligible, p);
                    let can_lift = (0..modulus)
                        .step_by(cut)
                        .any(|z| (p * z) % modulus == (p * x) % modulus);
                    assert_eq!(can_lift, t == a);
                    let terminal_in_coset = (x..modulus).step_by(cut).any(|v| p * v % modulus == 0);
                    assert_eq!(terminal_in_coset, can_lift);
                    terminal += usize::from(can_lift);
                    directions += 1;
                }
            }
        }
        for w in 0..=5u32 {
            let m = p.pow(w) as isize;
            let small = p.pow(w.saturating_sub(1)) as isize;
            for s in -64..=64 {
                for t in -64..=64 {
                    assert_eq!(
                        (p as isize * (s - t)).rem_euclid(m) == 0,
                        (s - t).rem_euclid(small) == 0
                    );
                    depth += 1;
                }
            }
        }
        let id = [1, 0, 0, 1];
        for ai in 1..=4 {
            for aj in 1..=4 {
                let ms = [p.pow(ai), p.pow(aj)];
                let [mi, mj] = ms;
                for si in (0..mi).step_by(p).take(12) {
                    for sj in (0..mj).step_by(p).take(12) {
                        let u = inverse(1 + sj, mj);
                        let t = [1 + si, 0, 0, 1 + sj];
                        let ti = [inverse(1 + si, mi), 0, 0, u];
                        assert_eq!(mul(t, ti, ms), id);
                        for c in (0..mi).filter(|&c| c * p.pow(aj - 1) % mi == 0) {
                            let x = [1, c, 0, 1];
                            let xi = [1, (mi - c) % mi, 0, 1];
                            assert_eq!(mul(x, xi, ms), id);
                            let gb = sub(mul(mul(mul(t, x, ms), ti, ms), xi, ms), id, ms);
                            let ab = sub(
                                mul([si, 0, 0, sj], [0, c, 0, 0], ms),
                                mul([0, c, 0, 0], [si, 0, 0, sj], ms),
                                ms,
                            );
                            assert_eq!(gb, [0, ab[1] * u % mi, 0, 0]);
                            for h in 0..=ai {
                                assert_eq!(gb[1] % p.pow(h) == 0, ab[1] % p.pow(h) == 0);
                                beyond_source += usize::from(h > aj);
                            }
                            changed += usize::from(gb != ab);
                            units += 1;
                        }
                    }
                }
            }
        }
    }
    assert!(changed > 0 && beyond_source > 0);
    println!("{directions} cyclic thresholds ({terminal} terminal); {depth} diagonal depth checks; {units} diagonal-unit transports ({changed} changed coefficients); {beyond_source} thresholds beyond source height");
}

//! Independent enumeration for §7.320.4 on finite binary vector spaces.
type Map = Vec<usize>;

fn linear_maps(domain: usize, codomain: usize) -> Vec<Map> {
    let bits = domain.trailing_zeros();
    (0..codomain.pow(bits))
        .map(|mut code| {
            let columns: Vec<_> = (0..bits)
                .map(|_| {
                    let value = code % codomain;
                    code /= codomain;
                    value
                })
                .collect();
            (0..domain)
                .map(|x| {
                    columns
                        .iter()
                        .enumerate()
                        .filter(|(k, _)| x & (1 << k) != 0)
                        .fold(0, |acc, (_, y)| acc ^ y)
                })
                .collect()
        })
        .collect()
}

fn surjective(f: &[usize], codomain: usize) -> bool {
    (0..codomain).all(|b| f.contains(&b))
}

#[test]
fn commuting_squares_and_kernel_correction() {
    let mut squares = 0;
    let mut corrections = 0;
    let mut incompatible = 0;
    for upper_dim in [2, 4] {
        let upper_lifts = linear_maps(upper_dim, 4);
        let lower_lifts = linear_maps(2, 4);
        for f in linear_maps(4, upper_dim)
            .into_iter()
            .filter(|m| surjective(m, upper_dim))
        {
            let base = upper_lifts
                .iter()
                .find(|s| (0..upper_dim).all(|b| f[s[b]] == b))
                .expect("surjective F2 map splits");
            // When the kernel is nontrivial, use a nonadditive reference lift.
            let mut base = base.clone();
            if let Some(k) = (1..4).find(|&k| f[k] == 0) {
                base[0] ^= k;
            }
            for g in linear_maps(4, 2).into_iter().filter(|m| surjective(m, 2)) {
                for p in linear_maps(4, 4).into_iter().filter(|m| surjective(m, 4)) {
                    for q in linear_maps(upper_dim, 2)
                        .into_iter()
                        .filter(|m| surjective(m, 2))
                    {
                        if (0..4).any(|x| g[p[x]] != q[f[x]]) {
                            continue;
                        }
                        squares += 1;
                        let mut found = false;
                        for t in lower_lifts.iter().filter(|t| (0..2).all(|b| g[t[b]] == b)) {
                            // Enumerate arbitrary pointwise lifts before imposing additivity.
                            for mut code in 0..4_usize.pow(upper_dim as u32) {
                                let s: Map = (0..upper_dim)
                                    .map(|_| {
                                        let x = code % 4;
                                        code /= 4;
                                        x
                                    })
                                    .collect();
                                if (0..upper_dim).any(|b| f[s[b]] != b) {
                                    continue;
                                }
                                corrections += 1;
                                let h: Map = (0..upper_dim).map(|b| s[b] ^ base[b]).collect();
                                let compatible = (0..upper_dim).all(|b| p[s[b]] == t[q[b]]);
                                let solves = (0..upper_dim).all(|b| {
                                    let target = t[q[b]] ^ p[base[b]];
                                    assert_eq!(g[target], 0);
                                    assert_eq!(f[h[b]], 0);
                                    p[h[b]] == target
                                });
                                let additive = (0..upper_dim)
                                    .all(|b| (0..upper_dim).all(|c| s[b ^ c] == (s[b] ^ s[c])));
                                let cancels = (0..upper_dim).all(|b| {
                                    (0..upper_dim).all(|c| {
                                        let initial = base[b] ^ base[c] ^ base[b ^ c];
                                        let correction = h[b] ^ h[c] ^ h[b ^ c];
                                        initial ^ correction == 0
                                    })
                                });
                                assert_eq!(compatible, solves);
                                assert_eq!(additive, cancels);
                                found |= compatible && additive;
                            }
                        }
                        assert_eq!(found, upper_dim == 2);
                        incompatible += usize::from(!found);
                    }
                }
            }
        }
    }
    assert!(squares > incompatible && incompatible > 0);
    eprintln!("{squares} surjective commuting squares, {corrections} candidate checks, {incompatible} incompatible squares");
}

#[test]
fn finite_prefix_feasibility_is_not_level_nonemptiness() {
    let mut blocked = 0;
    for mask in 0_u16..(1 << 12) {
        // Four levels of two choices, three adjacent pairs of levels.
        let edge = |d: usize, a: usize, b: usize| mask & (1 << (4 * d + 2 * a + b)) != 0;
        let exhaustive: Vec<_> = (0..8)
            .filter_map(|bits| {
                let path = [0, bits & 1, (bits >> 1) & 1, (bits >> 2) & 1];
                (0..3)
                    .all(|d| edge(d, path[d], path[d + 1]))
                    .then_some(path)
            })
            .collect();
        let mut live = [[false; 2]; 4];
        live[3] = [true; 2];
        for d in (0..3).rev() {
            for a in 0..2 {
                live[d][a] = (0..2).any(|b| edge(d, a, b) && live[d + 1][b]);
            }
        }
        assert_eq!(live[0][0], !exhaustive.is_empty());
        if live[0][0] {
            let mut path = [0; 4];
            for d in 0..3 {
                path[d + 1] = (0..2)
                    .find(|&b| edge(d, path[d], b) && live[d + 1][b])
                    .unwrap();
            }
            assert!(exhaustive.contains(&path));
        } else {
            blocked += 1;
        }
    }
    eprintln!(
        "4096 finite trees, {blocked} blocked roots despite every level containing candidates"
    );
}

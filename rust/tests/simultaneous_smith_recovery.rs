//! Independent bounded oracle for §7.320.1 with a supplied rectangular
//! certificate, nonunit diagonals, one free column and two zero rows.
fn gcd(mut a: i64, mut b: i64) -> i64 {
    while b != 0 {
        (a, b) = (b, a.rem_euclid(b));
    }
    a
}

fn observed(q: i64, d: [i64; 2], [x, y, z]: [i64; 3]) -> [i64; 4] {
    // An original 4-by-3 matrix, evaluated directly without applying the
    // row transformation or modular diagonal solver.
    let out = (d[0] * x - (d[0] + d[1]) * y + (d[0] + d[1]) * z).rem_euclid(q);
    [out, (d[1] * y - d[1] * z).rem_euclid(q), out, (-out).rem_euclid(q)]
}

fn idx(q: i64, [a, b, c, d]: [i64; 4]) -> usize {
    (a + q * (b + q * (c + q * d))) as usize
}

#[test]
fn rectangular_original_fibers_match_certified_diagonal_counts() {
    let (mut targets, mut admitted, mut witnesses) = (0, 0, 0);
    for p in [2_i64, 3] {
        for e in 0..=2 {
            let q = p.pow(e);
            for d in [[1, p], [p, p * p], [p * p, p * p * p]] {
                let mut oracle = vec![Vec::new(); q.pow(4) as usize];
                for x in 0..q {
                    for y in 0..q {
                        for z in 0..q {
                            let input = [x, y, z];
                            oracle[idx(q, observed(q, d, input))].push(input);
                        }
                    }
                }
                let [g0, g1] = [gcd(q, d[0]), gcd(q, d[1])];
                let [s0, s1] = [q / g0, q / g1];
                for b0 in 0..q {
                    for b1 in 0..q {
                        for b2 in 0..q {
                            for b3 in 0..q {
                                targets += 1;
                                let [c0, c1, c2, c3] = [b0 + b1, b1, b2 - b0, b3 + b2]
                                    .map(|c| c.rem_euclid(q));
                                let actual = &oracle[idx(q, [b0, b1, b2, b3])];
                                let gate = c0 % g0 == 0 && c1 % g1 == 0 && c2 == 0 && c3 == 0;
                                assert_eq!(gate, !actual.is_empty());
                                if !gate {
                                    continue;
                                }
                                admitted += 1;
                                assert_eq!(actual.len() as i64, g0 * g1 * q);
                                let a0 = (0..s0).find(|&k| (d[0] * k).rem_euclid(q) == c0).unwrap();
                                let a1 = (0..s1).find(|&k| (d[1] * k).rem_euclid(q) == c1).unwrap();
                                let mut predicted = Vec::new();
                                for i in 0..g0 {
                                    for j in 0..g1 {
                                        for t in 0..q {
                                            let x0 = a0 + s0 * i;
                                            let x1 = a1 + s1 * j;
                                            predicted.push([(x0 + x1).rem_euclid(q), (x1 + t).rem_euclid(q), t]);
                                        }
                                    }
                                }
                                predicted.sort_unstable();
                                assert_eq!(&predicted, actual);
                                witnesses += predicted.len();
                            }
                        }
                    }
                }
            }
        }
    }
    println!("{targets} target systems; {admitted} admitted fibers; {witnesses} reconstructed witnesses");
}

//! §7.323.5: exact and successive correction laws for chosen sections.
use std::collections::BTreeMap;

fn tuples(moduli: &[usize]) -> Vec<Vec<usize>> {
    (0..moduli.iter().product())
        .map(|mut k| {
            moduli
                .iter()
                .map(|m| {
                    let d = k % m;
                    k /= m;
                    d
                })
                .collect()
        })
        .collect()
}

fn act(c: &[usize], x: &[usize], ms: &[usize]) -> Vec<usize> {
    ms.iter()
        .enumerate()
        .map(|(i, m)| {
            x.iter()
                .enumerate()
                .map(|(j, &xj)| c[i * ms.len() + j] * xj)
                .sum::<usize>()
                % m
        })
        .collect()
}

fn add(x: &[usize], y: &[usize], ms: &[usize]) -> Vec<usize> {
    x.iter()
        .zip(y)
        .zip(ms)
        .map(|((x, y), m)| (x + y) % m)
        .collect()
}
fn delta(x: &[usize], y: &[usize], ms: &[usize]) -> Vec<usize> {
    x.iter()
        .zip(y)
        .zip(ms)
        .map(|((x, y), m)| (x + m - y) % m)
        .collect()
}
fn near(n: &[usize], x: &[usize], ms: &[usize]) -> Vec<usize> {
    add(x, &act(n, x, ms), ms)
}
fn zero(v: &[usize]) -> bool {
    v.iter().all(|&v| v == 0)
}

#[test]
fn split_socle_corrections_replay_the_twisted_equations() {
    let (mut exact, mut layer, mut changed, mut good, mut bad, mut repairs) = (0, 0, 0, 0, 0, 0);
    for (p, a) in [(2usize, 2u32), (2, 3), (2, 4), (3, 2)] {
        let m = p.pow(a);
        let ms = [p, m];
        let id = vec![1, 0, 0, 1];
        let xs = tuples(&ms);
        let torsion: Vec<_> = (0..=a)
            .map(|k| {
                xs.iter()
                    .filter(|x| x.iter().zip(&ms).all(|(v, m)| p.pow(k) * v % m == 0))
                    .collect::<Vec<_>>()
            })
            .collect();
        let mut layers = vec![vec![]; a as usize + 1];
        for mut matrix in tuples(&[p, p, p, m]) {
            matrix[2] *= m / p; // A valid mixed-width endomorphism.
            for k in 1..=a as usize {
                if !torsion[k].iter().all(|x| zero(&act(&matrix, x, &ms))) {
                    break;
                }
                layers[k].push(matrix.clone());
            }
        }
        let mut fixture_good = 0;
        for t in (1..m).filter(|t| t % p == 1) {
            // The cyclic socle shear increments the tall terminal digit by the short digit.
            let shear = vec![1, 0, m / p, t];
            let s: Vec<_> = (0..p)
                .scan(id.clone(), |prev, _| {
                    let out = prev.clone();
                    let next: Vec<_> = (0..2)
                        .flat_map(|i| (0..2).map(move |j| (i, j)))
                        .map(|(i, j)| {
                            (0..2)
                                .map(|k| shear[2 * i + k] * prev[2 * k + j])
                                .sum::<usize>()
                                % ms[i]
                        })
                        .collect();
                    *prev = next;
                    Some(out)
                })
                .collect();
            let inv: Vec<BTreeMap<Vec<usize>, Vec<usize>>> = s
                .iter()
                .map(|f| xs.iter().map(|x| (act(f, x, &ms), x.clone())).collect())
                .collect();
            assert!(inv.iter().all(|v| v.len() == xs.len()));
            let defect = |f: usize, g: usize, h: usize, x: &[usize]| {
                delta(&act(&s[f], &act(&s[g], &inv[h][x], &ms), &ms), x, &ms)
            };
            let global = (0..p)
                .all(|f| (0..p).all(|g| xs.iter().all(|x| zero(&defect(f, g, (f + g) % p, x)))));
            if global {
                good += 1;
                fixture_good += 1;
            } else {
                bad += 1;
                let reference = |g: usize, x: &[usize]| vec![x[0], (x[1] + (m / p) * g * x[0]) % m];
                let correction = |g: usize, z: &[usize]| delta(&reference(g, &inv[g][z]), z, &ms);
                let repaired = |g: usize, x: &[usize]| {
                    let y = act(&s[g], x, &ms);
                    add(&y, &correction(g, &y), &ms)
                };
                for g in 0..p {
                    assert!(torsion[1].iter().all(|x| zero(&correction(g, x))));
                    for h in 0..p {
                        for x in &xs {
                            assert_eq!(repaired(g, &repaired(h, x)), repaired((g + h) % p, x));
                            repairs += 1;
                        }
                    }
                }
            }
            for f in 0..p {
                for g in 0..p {
                    let h = (f + g) % p;
                    assert!(torsion[1].iter().all(|x| zero(&defect(f, g, h, x))));
                    for k in 1..a as usize {
                        if !torsion[k].iter().all(|x| zero(&defect(f, g, h, x))) {
                            continue;
                        }
                        for u in &layers[k] {
                            for v in &layers[k] {
                                let transport =
                                    |z: &[usize]| act(&s[f], &act(v, &inv[f][z], &ms), &ms);
                                for x in &xs {
                                    let z = act(&s[h], x, &ms);
                                    let actual = near(
                                        u,
                                        &act(&s[f], &near(v, &act(&s[g], x, &ms), &ms), &ms),
                                        &ms,
                                    );
                                    let d = add(&z, &defect(f, g, h, &z), &ms);
                                    assert_eq!(actual, near(u, &add(&d, &transport(&d), &ms), &ms));
                                    exact += 1;
                                }
                                for x in &torsion[k + 1] {
                                    let z = act(&s[h], x, &ms);
                                    let transported = transport(&z);
                                    if transported != act(v, &z, &ms) {
                                        changed += 1;
                                    }
                                    let rhs = add(
                                        &add(&act(u, &z, &ms), &transported, &ms),
                                        &defect(f, g, h, &z),
                                        &ms,
                                    );
                                    let actual = near(
                                        u,
                                        &act(&s[f], &near(v, &act(&s[g], x, &ms), &ms), &ms),
                                        &ms,
                                    );
                                    assert_eq!(actual, add(&z, &rhs, &ms));
                                    for w in &layers[k] {
                                        assert_eq!(
                                            actual == near(w, &z, &ms),
                                            rhs == act(w, &z, &ms)
                                        );
                                        layer += 1;
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
        assert!(fixture_good > 0);
    }
    assert!(good > 0 && bad > 0 && changed > 0);
    eprintln!("{exact} exact identities; {layer} level correction decisions; {changed} sensitive to conjugation; {good} sections, {bad} defective lift families; {repairs} global repair replays");
}

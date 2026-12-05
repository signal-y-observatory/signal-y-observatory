//! §7.323.1: exhaustive restriction image, constructive lifts, and fiber cosets.
use std::collections::{BTreeMap, BTreeSet};

fn points(ms: &[usize]) -> Vec<Vec<usize>> {
    (0..ms.iter().product())
        .map(|mut code| {
            ms.iter()
                .map(|m| {
                    let d = code % m;
                    code /= m;
                    d
                })
                .collect()
        })
        .collect()
}

fn act(cols: &[Vec<usize>], x: &[usize], ms: &[usize]) -> Vec<usize> {
    ms.iter()
        .enumerate()
        .map(|(i, &m)| x.iter().zip(cols).map(|(d, c)| d * c[i]).sum::<usize>() % m)
        .collect()
}

fn bijective(img: &[usize]) -> bool {
    img.iter().copied().collect::<BTreeSet<_>>().len() == img.len()
}

fn serial(x: &[usize], ms: &[usize]) -> usize {
    x.iter().zip(ms).rev().fold(0, |a, (x, m)| a * m + x)
}

#[test]
fn socle_image_and_every_automorphism_fiber_match_enumeration() {
    let (mut digit_maps, mut lifts, mut ambient_autos) = (0, 0, 0);
    for (p, es) in [
        (2usize, &[1u32, 2][..]),
        (2, &[2, 3]),
        (2, &[1, 2, 3]),
        (3, &[1, 2]),
        (3, &[1, 1]),
    ] {
        let ms: Vec<_> = es.iter().map(|&a| p.pow(a)).collect();
        let ds = vec![p; ms.len()];
        let ambient = points(&ms);
        let digits = points(&ds);
        let term_scale: Vec<_> = ms.iter().map(|m| m / p).collect();
        let mut fibers: BTreeMap<Vec<usize>, Vec<Vec<usize>>> = BTreeMap::new();
        let options: Vec<Vec<_>> = ms
            .iter()
            .map(|&m| {
                ambient
                    .iter()
                    .filter(|v| v.iter().zip(&ms).all(|(a, n)| a * m % n == 0))
                    .collect()
            })
            .collect();
        let permutations =
            |cols: &[Vec<usize>], inputs: &[Vec<usize>], radices: &[usize]| -> Vec<_> {
                inputs
                    .iter()
                    .map(|x| serial(&act(cols, x, radices), radices))
                    .collect()
            };
        for mut code in 0..options.iter().map(Vec::len).product() {
            let columns: Vec<_> = options
                .iter()
                .map(|choices| {
                    let c = choices[code % choices.len()].clone();
                    code /= choices.len();
                    c
                })
                .collect();
            let permutation = permutations(&columns, &ambient, &ms);
            if !bijective(&permutation) {
                continue;
            }
            ambient_autos += 1;
            let restriction: Vec<_> = digits
                .iter()
                .map(|d| {
                    let x: Vec<_> = d.iter().zip(&term_scale).map(|(d, s)| d * s).collect();
                    let y = act(&columns, &x, &ms);
                    let out: Vec<_> = y
                        .iter()
                        .zip(&term_scale)
                        .map(|(y, s)| {
                            assert_eq!(y % s, 0);
                            y / s
                        })
                        .collect();
                    serial(&out, &ds)
                })
                .collect();
            fibers.entry(restriction).or_default().push(permutation);
        }
        let mut lifts_seen = BTreeSet::new();
        for mut code in 0..digits.len().pow(ms.len() as u32) {
            digit_maps += 1;
            let columns: Vec<_> = ms
                .iter()
                .map(|_| {
                    let c = digits[code % digits.len()].clone();
                    code /= digits.len();
                    c
                })
                .collect();
            let restriction = permutations(&columns, &digits, &ds);
            let flag = columns.iter().enumerate().all(|(j, col)| {
                col.iter()
                    .enumerate()
                    .all(|(i, &v)| es[i] >= es[j] || v == 0)
            });
            assert_eq!(
                fibers.contains_key(&restriction),
                flag && bijective(&restriction)
            );
            if !flag || !bijective(&restriction) {
                continue;
            }
            lifts += 1;
            lifts_seen.insert(restriction.clone());
            let lifted: Vec<Vec<_>> = columns
                .iter()
                .enumerate()
                .map(|(j, col)| {
                    col.iter()
                        .enumerate()
                        .map(|(i, &t)| {
                            if es[i] >= es[j] {
                                p.pow(es[i] - es[j]) * t
                            } else {
                                0
                            }
                        })
                        .collect()
                })
                .collect();
            let perm = permutations(&lifted, &ambient, &ms);
            assert!(fibers[&restriction].contains(&perm));
        }
        assert_eq!(lifts_seen.len(), fibers.len());
        let kernel = &fibers[&(0..digits.len()).collect::<Vec<_>>()];
        for family in fibers.values() {
            let rep = &family[0];
            let coset: BTreeSet<Vec<_>> = kernel
                .iter()
                .map(|k| k.iter().map(|&i| rep[i]).collect())
                .collect();
            assert_eq!(coset, family.iter().cloned().collect());
        }
    }
    assert!(lifts > 0 && ambient_autos > lifts);
    eprintln!("{digit_maps} digit matrices, {lifts} verified canonical lifts, {ambient_autos} ambient automorphisms");
}

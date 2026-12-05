//! §7.323.2: independent residue coefficients and additive restriction fibers.
use std::collections::{BTreeMap, BTreeSet};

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

#[test]
fn invisible_coefficients_and_additive_fibers_are_exact() {
    let (mut endos, mut invisible, mut translated) = (0, 0, 0);
    for (p, es) in [
        (2usize, &[1u32][..]),
        (2, &[1, 2]),
        (2, &[2, 3]),
        (2, &[1, 2, 3]),
        (3, &[1, 2]),
        (3, &[2, 2]),
        (5, &[1, 2]),
    ] {
        let q = es.len();
        let ms: Vec<_> = es.iter().map(|&e| p.pow(e)).collect();
        let row_ms: Vec<_> = ms.iter().flat_map(|&m| std::iter::repeat_n(m, q)).collect();
        let powers: Vec<_> = es
            .iter()
            .flat_map(|&a| es.iter().map(move |&b| a.min(b - 1)))
            .collect();
        let params: Vec<_> = powers.iter().map(|&x| p.pow(x)).collect();
        let from_digits: BTreeSet<_> = tuples(&params)
            .into_iter()
            .map(|k| {
                k.iter()
                    .zip(&params)
                    .zip(&row_ms)
                    .map(|((&d, b), m)| d * (m / b))
                    .collect::<Vec<_>>()
            })
            .collect();
        assert_eq!(from_digits.len(), p.pow(powers.iter().sum()));
        let terminal: Vec<_> = tuples(&ms)
            .into_iter()
            .filter(|x| x.iter().zip(&ms).all(|(a, m)| p * a % m == 0))
            .collect();
        let mut classified = BTreeSet::new();
        let mut fibers: BTreeMap<Vec<Vec<usize>>, BTreeSet<Vec<usize>>> = BTreeMap::new();
        let candidates: Vec<_> = es
            .iter()
            .flat_map(|&a| es.iter().map(move |&b| p.pow(a.min(b))))
            .collect();
        for digits in tuples(&candidates) {
            let c: Vec<_> = digits
                .iter()
                .zip(&candidates)
                .zip(&row_ms)
                .map(|((&d, k), m)| d * (m / k))
                .collect();
            assert!(c
                .iter()
                .enumerate()
                .all(|(k, &x)| x * ms[k % q] % ms[k / q] == 0));
            endos += 1;
            let action: Vec<_> = terminal.iter().map(|x| act(&c, x, &ms)).collect();
            let zero = action.iter().all(|v| v.iter().all(|&x| x == 0));
            assert_eq!(zero, from_digits.contains(&c));
            if zero {
                classified.insert(c.clone());
                invisible += 1;
                for (j, &e) in es.iter().enumerate() {
                    if e == 1 {
                        assert!((0..q).all(|i| c[i * q + j] == 0));
                    }
                }
            }
            fibers.entry(action).or_default().insert(c);
        }
        assert_eq!(classified, from_digits);
        let add = |a: &[usize], b: &[usize]| -> Vec<usize> {
            a.iter()
                .zip(b)
                .zip(&row_ms)
                .map(|((x, y), m)| (x + y) % m)
                .collect()
        };
        for fiber in fibers.values() {
            let anchor = fiber.first().unwrap();
            let coset: BTreeSet<_> = from_digits.iter().map(|n| add(anchor, n)).collect();
            assert_eq!(coset, *fiber);
            translated += coset.len();
        }
    }
    assert_eq!(translated, endos);
    eprintln!(
        "{endos} endomorphisms; {invisible} invisible; {translated} additive offsets replayed"
    );
}

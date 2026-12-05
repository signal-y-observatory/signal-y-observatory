//! §7.322.1: exhaustive primary detection and terminal digit witnesses.

use std::collections::HashSet;

fn points(moduli: &[usize]) -> Vec<Vec<usize>> {
    (0..moduli.iter().product())
        .map(|mut code| {
            moduli
                .iter()
                .map(|m| {
                    let residue = code % m;
                    code /= m;
                    residue
                })
                .collect()
        })
        .collect()
}

fn scale(p: usize, x: &[usize], moduli: &[usize]) -> Vec<usize> {
    x.iter().zip(moduli).map(|(x, m)| p * x % m).collect()
}

fn obs(x: &[usize], coeff: &[usize], m: usize) -> usize {
    x.iter().zip(coeff).map(|(a, b)| a * b).sum::<usize>() % m
}

fn zero(x: &[usize]) -> bool {
    x.iter().all(|&a| a == 0)
}

fn check_collapse(p: usize, x: &[usize], moduli: &[usize], unseen: impl Fn(&[usize]) -> bool) {
    let mut y = x.to_vec();
    assert!(!zero(&y) && unseen(&y));
    loop {
        let next = scale(p, &y, moduli);
        if zero(&next) {
            assert!(!zero(&y) && unseen(&y));
            break;
        }
        assert!(unseen(&next));
        // A nonzero p-step strictly lowers the maximum remaining p-power order.
        assert_ne!(y, next);
        y = next;
    }
}

#[test]
fn mixed_primary_digits_and_all_cyclic_target_observations() {
    let mut maps = 0;
    let mut collisions = 0;
    for (p, exponents) in [
        (2usize, vec![]),
        (2, vec![1]),
        (2, vec![1, 3]),
        (2, vec![2, 3, 1]),
        (3, vec![1, 2]),
        (3, vec![1, 2, 1]),
        (5, vec![1, 2]),
    ] {
        let ms: Vec<_> = exponents.iter().map(|&e| p.pow(e)).collect();
        let domain = points(&ms);
        let digits = points(&vec![p; ms.len()]);
        let socle: HashSet<_> = domain
            .iter()
            .filter(|x| zero(&scale(p, x, &ms)))
            .cloned()
            .collect();
        let encode =
            |d: &[usize]| -> Vec<_> { d.iter().zip(&ms).map(|(d, m)| d * (m / p)).collect() };
        let encoded: HashSet<_> = digits.iter().map(|d| encode(d)).collect();
        assert_eq!(encoded.len(), digits.len());
        assert_eq!(encoded, socle);
        for d in &digits {
            for e in &digits {
                let sum_digits: Vec<_> = d.iter().zip(e).map(|(a, b)| (a + b) % p).collect();
                let sum_values: Vec<_> = encode(d)
                    .iter()
                    .zip(encode(e))
                    .zip(&ms)
                    .map(|((a, b), m)| (a + b) % m)
                    .collect();
                assert_eq!(encode(&sum_digits), sum_values);
            }
        }
        for power in 1..=3 {
            let m = p.pow(power);
            // Valid images are exactly those annihilated by the source modulus.
            for c in points(&vec![m; ms.len()])
                .into_iter()
                .filter(|c| c.iter().zip(&ms).all(|(a, n)| a * n % m == 0))
            {
                maps += 1;
                let image: HashSet<_> = domain.iter().map(|x| obs(x, &c, m)).collect();
                let image_s: HashSet<_> = socle.iter().map(|x| obs(x, &c, m)).collect();
                assert_eq!(image.len() == domain.len(), image_s.len() == socle.len());
                for x in domain.iter().filter(|x| !zero(x) && obs(x, &c, m) == 0) {
                    check_collapse(p, x, &ms, |y| obs(y, &c, m) == 0);
                    collisions += 1;
                }
            }
        }
    }
    eprintln!("{maps} cyclic-target observations; {collisions} nonzero invisible witnesses");
    assert!(maps > 0 && collisions > 0);
}

#[test]
fn all_two_lane_observation_bundles_on_z4_times_z8() {
    let ms = [4, 8];
    let domain = points(&ms);
    let c: Vec<_> = points(&[8, 8])
        .into_iter()
        .filter(|c| c[0] % 2 == 0)
        .collect();
    let mut faithful = 0;
    for a in &c {
        for b in &c {
            let invisible = |x: &[usize]| obs(x, a, 8) == 0 && obs(x, b, 8) == 0;
            let misses: Vec<_> = domain.iter().filter(|x| !zero(x) && invisible(x)).collect();
            let misses_socle = misses.iter().any(|x| zero(&scale(2, x, &ms)));
            assert_eq!(misses.is_empty(), !misses_socle);
            for x in &misses {
                check_collapse(2, x, &ms, invisible);
            }
            faithful += usize::from(misses.is_empty());
        }
    }
    assert!(faithful > 0 && faithful < c.len() * c.len());
    eprintln!(
        "{} two-lane bundles; {faithful} faithful",
        c.len() * c.len()
    );
}

#[test]
fn reduction_mod_p_is_not_the_socle_restriction() {
    let x = 4;
    assert_eq!((2 * x) % 8, 0);
    assert_ne!(x, 0);
    assert_eq!(x % 2, 0);
}

//! §7.322.5: compare the two level sets and replay incompatible private tuples.
use std::collections::BTreeSet;

fn run(p: usize, heights: &[usize]) -> (usize, usize, usize) {
    let n = p.pow(heights.len() as u32);
    let univ = (1 << n) - 1;
    let add = |mut x: usize, mut y: usize| {
        let (mut r, mut t) = (0, 1);
        for _ in heights {
            r += (x % p + y % p) % p * t;
            x /= p;
            y /= p;
            t *= p;
        }
        r
    };
    let elems = |mask: u32| (0..n).filter(move |&x| mask & (1 << x) != 0);
    let extend = |s: u32, x: usize| {
        let (mut out, mut z) = (0, 0);
        for _ in 0..p {
            for y in elems(s) {
                out |= 1 << add(y, z);
            }
            z = add(z, x);
        }
        out
    };
    let mut subs = vec![1];
    let mut seen = BTreeSet::from([1]);
    let mut i = 0;
    while i < subs.len() {
        let s = subs[i];
        for x in elems(univ & !s) {
            let v = extend(s, x);
            if seen.insert(v) {
                subs.push(v);
            }
        }
        i += 1;
    }
    let levels: Vec<u32> = (0..=1 + *heights.iter().max().unwrap())
        .map(|h| {
            elems(univ)
                .filter(|&x| {
                    let mut d = x;
                    heights.iter().all(|&e| {
                        let a = d % p;
                        d /= p;
                        a == 0 || e >= h
                    })
                })
                .fold(0, |m, x| m | (1 << x))
        })
        .collect();
    // Independently construct and check a basis adapted to each local flag,
    // using a progressively extended span from the deepest level upwards.
    for &s in &subs {
        let mut span = 1;
        for &f in levels.iter().rev() {
            for x in elems(s & f) {
                if span & (1 << x) == 0 {
                    span = extend(span, x);
                }
            }
            assert_eq!(span, s & f);
        }
    }
    let (mut pairs, mut tests, mut misses) = (0, 0, 0);
    for &a in &subs {
        for &b in &subs {
            if a & b != 1 {
                continue;
            }
            pairs += 1;
            let mut sums = vec![None; n];
            for x in elems(a) {
                for y in elems(b) {
                    let z = add(x, y);
                    assert!(sums[z].replace((x, y)).is_none());
                }
            }
            for &h in &levels {
                tests += 1;
                let lhs = elems(h)
                    .filter(|&z| sums[z].is_some())
                    .fold(0, |m, z| m | (1 << z));
                let mut rhs = 0;
                for x in elems(a & h) {
                    for y in elems(b & h) {
                        rhs |= 1 << add(x, y);
                    }
                }
                assert_eq!(rhs & !lhs, 0);
                let mut found = 0;
                for z in elems(lhs) {
                    let (x, y) = sums[z].unwrap();
                    if h & (1 << x) == 0 || h & (1 << y) == 0 {
                        found |= 1 << z;
                    }
                }
                assert_eq!(found, lhs & !rhs);
                misses += usize::from(found != 0);
            }
        }
    }
    (pairs, tests, misses)
}

#[test]
fn direct_sum_compatibility_matches_every_unique_tuple() {
    let mut totals = (0, 0, 0);
    for (p, hs) in [
        (2usize, &[0, 1][..]),
        (2, &[0, 0, 1]),
        (2, &[0, 1, 2]),
        (3, &[0, 1]),
        (3, &[2, 2]),
    ] {
        let (pairs, tests, misses) = run(p, hs);
        totals.0 += pairs;
        totals.1 += tests;
        totals.2 += misses;
    }
    assert!(totals.2 > 0 && totals.2 < totals.1);
    eprintln!(
        "{} direct pairs, {} level comparisons, {} incompatible levels",
        totals.0, totals.1, totals.2
    );
}

#[test]
fn two_shallow_private_lines_can_add_to_a_deep_direction() {
    // Terminal digits for Z/2 × Z/4. Each private line is shallow at h=1.
    let a = 0b0011;
    let b = 0b1001;
    let h = 0b0101;
    assert_eq!(a & b, 1);
    assert_eq!((a & h, b & h), (1, 1));
    let u = 1;
    let v = 3;
    assert_ne!(a & (1 << u), 0);
    assert_ne!(b & (1 << v), 0);
    assert_ne!(h & (1 << (u ^ v)), 0);
    assert_ne!(u ^ v, 0);
}

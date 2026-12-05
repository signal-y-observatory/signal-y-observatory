//! §7.328.3: full finite second centers modulo sixteen and the rejected witness.
use std::collections::BTreeSet;

type Mat = [u16; 4];
const I: Mat = [1, 0, 0, 1];
const Z: Mat = [0; 4];

fn prod(a: Mat, b: Mat) -> Mat {
    std::array::from_fn(|i| {
        let (r, c) = (i / 2, i % 2);
        (a[2 * r] * b[c] + a[2 * r + 1] * b[c + 2]) % 16
    })
}
fn sub(a: Mat, b: Mat) -> Mat {
    std::array::from_fn(|i| (a[i] + 16 - b[i]) % 16)
}
fn unit(a: Mat) -> Mat {
    std::array::from_fn(|i| (a[i] + I[i]) % 16)
}
fn twice(a: Mat) -> Mat {
    a.map(|c| (2 * c) % 16)
}
fn gbr(t: Mat, s: Mat, ti: Mat, si: Mat) -> Mat {
    sub(prod(prod(prod(t, s), ti), si), I)
}
fn abr(t: Mat, s: Mat) -> Mat {
    sub(prod(t, s), prod(s, t))
}
fn index(a: Mat) -> usize {
    a.into_iter().rev().fold(0, |n, d| {
        assert_eq!(d % 2, 0);
        8 * n + usize::from(d / 2)
    })
}
fn layer(a: Mat, m: u16) -> bool {
    a[1] % m == 0 && a[2] % m == 0 && a[0] % m == a[3] % m
}
fn inv(n: Mat) -> Mat {
    let mut c = Z;
    for _ in 0..4 {
        c = sub(I, prod(n, c));
    }
    assert_eq!(prod(unit(n), c), I);
    assert_eq!(prod(c, unit(n)), I);
    c
}

#[test]
fn nonsaturation_does_not_separate_the_second_centers() {
    let ns: Vec<Mat> = (0..4096u16)
        .map(|k| std::array::from_fn(|i| 2 * ((k >> (3 * i)) & 7)))
        .collect();
    let us: Vec<_> = ns.iter().map(|&n| unit(n)).collect();
    let is: Vec<_> = ns.iter().map(|&n| inv(n)).collect();
    let a1: Vec<_> = ns
        .iter()
        .map(|&n| ns.iter().all(|&x| abr(n, x) == Z))
        .collect();
    let g1: Vec<_> = (0..ns.len())
        .map(|i| (0..ns.len()).all(|j| gbr(us[i], us[j], is[i], is[j]) == Z))
        .collect();
    let mut l2 = BTreeSet::new();
    let mut probes = 0u64;
    for (i, &n) in ns.iter().enumerate() {
        assert_eq!(a1[i], g1[i]);
        let (mut additive, mut group) = (true, true);
        for (j, &x) in ns.iter().enumerate() {
            additive &= a1[index(abr(n, x))];
            group &= g1[index(gbr(us[i], us[j], is[i], is[j]))];
            probes += 1;
            if !additive && !group {
                break;
            }
        }
        assert_eq!(additive, layer(n, 4));
        assert_eq!(group, additive);
        if additive {
            l2.insert(n);
        }
    }
    let twice_l2: BTreeSet<_> = l2.iter().copied().map(twice).collect();
    for &n in &ns {
        assert_eq!(twice_l2.contains(&n), layer(n, 8) && n[0] % 4 == 0);
    }
    let n = [0, 2, 0, 0];
    let x = [2, 0, 0, 0];
    assert!(l2.contains(&twice(n)));
    assert!(!twice_l2.contains(&twice(n)) && !l2.contains(&n));
    assert_eq!(abr(n, x), [0, 12, 0, 0]);
    assert_eq!(abr(abr(n, x), x), [0, 8, 0, 0]);
    let c = gbr(unit(n), unit(x), inv(n), inv(x));
    assert_eq!(gbr(unit(c), unit(x), inv(c), inv(x)), [0, 8, 0, 0]);
    println!("{} movements; {} second-center elements; {} doubled elements; {probes} paired second-layer probes",ns.len(),l2.len(),twice_l2.len());
}

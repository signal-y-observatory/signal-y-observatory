//! §7.322.2: check the sharp primary affine-coset bound on small carriers.
use std::collections::BTreeSet;

fn subgroups_and_cosets(moduli: &[usize]) -> (usize, Vec<u32>) {
    let n = moduli.iter().product::<usize>();
    let add = |mut x: usize, mut y: usize| {
        let (mut z, mut step) = (0, 1);
        for &m in moduli {
            z += ((x % m + y % m) % m) * step;
            x /= m;
            y /= m;
            step *= m;
        }
        z
    };
    let translate = |h: u32, y| {
        (0..n)
            .filter(|&x| h & (1 << x) != 0)
            .fold(0, |m, x| m | (1 << add(x, y)))
    };
    let mut seen = BTreeSet::from([1]);
    let mut list = vec![1];
    let mut ix = 0;
    while ix < list.len() {
        let h = list[ix];
        for g in 1..n {
            if h & (1 << g) != 0 {
                continue;
            }
            let (mut next, mut t) = (0, 0);
            loop {
                next |= translate(h, t);
                t = add(t, g);
                if t == 0 {
                    break;
                }
            }
            if seen.insert(next) {
                list.push(next);
            }
        }
        ix += 1;
    }
    let cosets: BTreeSet<_> = list
        .iter()
        .flat_map(|&h| (0..n).map(move |a| translate(h, a)))
        .collect();
    (list.len(), cosets.into_iter().collect())
}

fn enumerate(
    cs: &[u32],
    remaining: usize,
    all: u32,
    support: &mut Vec<u32>,
    counts: &mut (usize, usize),
) {
    if remaining == 0 {
        counts.0 += 1;
        if support.iter().fold(all, |r, &h| r & h) == 0
            && (0..support.len()).all(|omit| {
                support
                    .iter()
                    .enumerate()
                    .filter(|(i, _)| *i != omit)
                    .fold(all, |r, (_, &h)| r & h)
                    != 0
            })
        {
            counts.1 += 1;
        }
        return;
    }
    if remaining > cs.len() {
        return;
    }
    for i in 0..=cs.len() - remaining {
        support.push(cs[i]);
        enumerate(&cs[i + 1..], remaining - 1, all, support, counts);
        support.pop();
    }
}

#[test]
fn all_small_primary_coset_families_have_the_claimed_helly_bound() {
    let mut checked = 0;
    for ms in [&[2][..], &[4], &[4, 2], &[4, 4], &[3, 3]] {
        let n = ms.iter().product::<usize>();
        let (groups, cs) = subgroups_and_cosets(ms);
        let mut tight = 0;
        for size in 1..=ms.len() + 2 {
            let mut counts = (0, 0);
            enumerate(&cs, size, (1 << n) - 1, &mut Vec::new(), &mut counts);
            checked += counts.0;
            if size == ms.len() + 1 {
                tight = counts.1;
            }
            if size > ms.len() + 1 {
                assert_eq!(counts.1, 0);
            }
        }
        assert_ne!(tight, 0);
        eprintln!(
            "{ms:?}: {groups} subgroups, {} cosets, {tight} sharp cores",
            cs.len()
        );
    }
    assert_eq!(checked, 1_315_856);
}

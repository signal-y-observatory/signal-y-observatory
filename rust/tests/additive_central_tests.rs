//! §7.326.2: quotient kernels, exact deletion witnesses, and minimum detector sizes.

fn product(a: &[usize], b: &[usize], ms: &[usize]) -> Vec<usize> {
    let q = ms.len();
    (0..q * q)
        .map(|t| {
            (0..q)
                .map(|k| a[(t / q) * q + k] * b[k * q + t % q])
                .sum::<usize>()
                % ms[t / q]
        })
        .collect()
}
fn diff(a: &[usize], b: &[usize], ms: &[usize]) -> Vec<usize> {
    a.iter()
        .zip(b)
        .enumerate()
        .map(|(t, (a, b))| (a + ms[t / ms.len()] - b) % ms[t / ms.len()])
        .collect()
}
fn identity(ms: &[usize]) -> Vec<usize> {
    (0..ms.len() * ms.len())
        .map(|t| usize::from(t / ms.len() == t % ms.len()))
        .collect()
}
fn unit(n: &[usize], ms: &[usize]) -> Vec<usize> {
    let q = ms.len();
    n.iter()
        .zip(identity(ms))
        .enumerate()
        .map(|(t, (n, i))| (n + i) % ms[t / q])
        .collect()
}
fn bracket(a: &[usize], b: &[usize], ms: &[usize]) -> Vec<usize> {
    diff(&product(a, b, ms), &product(b, a, ms), ms)
}

fn inverse_near(n: &[usize], ms: &[usize], a: u32) -> Vec<usize> {
    let id = identity(ms);
    let mut x = vec![0; id.len()];
    for _ in 0..a {
        x = diff(&id, &product(n, &x, ms), ms);
    }
    let near = unit(n, ms);
    assert_eq!(product(&near, &x, ms), id);
    assert_eq!(product(&x, &near, ms), id);
    x
}

fn exact(n: &[usize], d: &[usize], ms: &[usize], a: u32) -> Vec<usize> {
    let a1 = unit(n, ms);
    let b1 = unit(d, ms);
    let tail = product(&inverse_near(n, ms, a), &inverse_near(d, ms, a), ms);
    diff(
        &product(&product(&a1, &b1, ms), &tail, ms),
        &identity(ms),
        ms,
    )
}

fn tuples(ds: &[usize]) -> Vec<Vec<usize>> {
    (0..ds.iter().product())
        .map(|mut n| {
            ds.iter()
                .map(|d| {
                    let k = n % d;
                    n /= d;
                    k
                })
                .collect()
        })
        .collect()
}
fn add(a: &[usize], b: &[usize], ms: &[usize]) -> Vec<usize> {
    a.iter()
        .zip(b)
        .enumerate()
        .map(|(t, (a, b))| (a + b) % ms[t / ms.len()])
        .collect()
}
fn accepted(bits: usize, mask: usize) -> bool {
    bits & mask == 0
}

#[test]
fn additive_centers_are_test_kernels_and_private_witnesses_are_exact() {
    use std::collections::BTreeSet;
    let (mut decisions, mut masks, mut deletion, mut witnesses, mut linearity) = (0, 0, 0, 0, 0);
    for (p, es) in [
        (2usize, &[2u32][..]),
        (2, &[2, 2]),
        (2, &[3, 3]),
        (2, &[1, 2, 3]),
        (2, &[2, 3]),
        (3, &[2, 2]),
    ] {
        let q = es.len();
        let a = *es.iter().max().unwrap();
        let ms: Vec<_> = es.iter().map(|&e| p.pow(e)).collect();
        let rad: Vec<_> = es
            .iter()
            .flat_map(|&i| es.iter().map(move |&j| p.pow(i.min(j - 1))))
            .collect();
        let ns: Vec<Vec<usize>> = tuples(&rad)
            .into_iter()
            .map(|d| {
                d.iter()
                    .zip(&rad)
                    .enumerate()
                    .map(|(t, (d, r))| d * (ms[t / q] / r))
                    .collect()
            })
            .collect();
        let mut probes = vec![];
        for (t, &r) in rad.iter().enumerate() {
            if r > 1 {
                let mut x = vec![0; q * q];
                x[t] = ms[t / q] / r;
                probes.push(x);
            }
        }
        let full = (1usize << probes.len()) - 1;
        let mut lie = BTreeSet::from([vec![0; q * q]]);
        let mut group = lie.clone();
        for k in 0..a {
            let mut next_l = BTreeSet::new();
            let mut next_g = BTreeSet::new();
            let mut lbits = vec![];
            let mut gbits = vec![];
            for n in &ns {
                let l = ns.iter().all(|x| lie.contains(&bracket(n, x, &ms)));
                let g = ns.iter().all(|x| group.contains(&exact(n, x, &ms, a)));
                if l {
                    next_l.insert(n.clone());
                }
                if g {
                    next_g.insert(n.clone());
                }
                let mut lb = 0;
                let mut gb = 0;
                for (j, x) in probes.iter().enumerate() {
                    if !lie.contains(&bracket(n, x, &ms)) {
                        lb |= 1 << j;
                    }
                    if !group.contains(&exact(n, x, &ms, a)) {
                        gb |= 1 << j;
                    }
                }
                assert_eq!(l, lb == 0);
                // Check this generating family as a centralizer test by direct comparison,
                // rather than identifying the group quotient with the additive quotient.
                assert_eq!(g, gb == 0);
                lbits.push(lb);
                gbits.push(gb);
                decisions += 2;
            }
            for bits in [&lbits, &gbits] {
                let mut min = usize::MAX;
                for mask in 0..=full {
                    let adequate = bits.iter().all(|&b| accepted(b, mask) == accepted(b, full));
                    if adequate {
                        min = min.min(mask.count_ones() as usize);
                    }
                    masks += 1;
                    for j in 0..probes.len() {
                        if mask & (1 << j) == 0 {
                            continue;
                        }
                        let less = mask & !(1 << j);
                        let changed = bits.iter().any(|&b| accepted(b, less) != accepted(b, mask));
                        let private = bits
                            .iter()
                            .position(|&b| accepted(b, less) && b & (1 << j) != 0);
                        assert_eq!(changed, private.is_some());
                        if private.is_some() {
                            witnesses += 1;
                        }
                        deletion += 1;
                    }
                }
                if p == 2 && es == [3, 3] && k == 0 {
                    assert_eq!(min, 2);
                    assert_eq!(probes.len(), 4);
                }
                if p == 2 && es == [2, 2] && k == 0 {
                    assert_eq!(min, 0);
                }
            }
            for n in ns.iter().step_by(5) {
                for m in ns.iter().step_by(7) {
                    for t in &probes {
                        let sum = bracket(&add(n, m, &ms), t, &ms);
                        let expected = add(&bracket(n, t, &ms), &bracket(m, t, &ms), &ms);
                        assert_eq!(sum, expected);
                        linearity += 1;
                    }
                }
            }
            lie = next_l;
            group = next_g;
        }
    }
    eprintln!("{decisions} center decisions; {masks} reduced families; {deletion} one-slot deletions; {witnesses} private witnesses; {linearity} additive observations");
}

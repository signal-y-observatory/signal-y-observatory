//! §7.326.1: exact ordered discrepancy fibers and generating-family reconstruction.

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
fn sum(a: &[usize], b: &[usize], ms: &[usize]) -> Vec<usize> {
    a.iter()
        .zip(b)
        .enumerate()
        .map(|(t, (a, b))| (a + b) % ms[t / ms.len()])
        .collect()
}
fn grow(gens: &[usize], table: &[Vec<usize>], id: usize) -> std::collections::BTreeSet<usize> {
    let mut attained = std::collections::BTreeSet::from([id]);
    let mut pending = vec![id];
    while let Some(x) = pending.pop() {
        for &s in gens {
            let r = table[x][s];
            if attained.insert(r) {
                pending.push(r);
            }
        }
    }
    attained
}

#[test]
fn ordered_fibers_reconstruct_centrality_without_merging_discrepancies() {
    use std::collections::{BTreeMap, BTreeSet};
    let (mut fibers, mut systems, mut trials, mut generators, mut quotient, mut empty) =
        (0, 0, 0, 0, 0, 0);
    for (p, es) in [
        (2usize, &[2u32][..]),
        (2, &[1, 2]),
        (2, &[2, 3]),
        (2, &[3, 3]),
        (2, &[1, 2, 3]),
        (3, &[2, 2]),
    ] {
        let a = *es.iter().max().unwrap();
        let q = es.len();
        let ms: Vec<_> = es.iter().map(|&b| p.pow(b)).collect();
        let rad: Vec<_> = es
            .iter()
            .flat_map(|&b| es.iter().map(move |&c| p.pow(b.min(c - 1))))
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
        let us: Vec<_> = ns.iter().map(|x| unit(x, &ms)).collect();
        let ii: Vec<_> = ns.iter().map(|x| inverse_near(x, &ms, a)).collect();
        let ix: BTreeMap<_, _> = us
            .iter()
            .cloned()
            .enumerate()
            .map(|(i, u)| (u, i))
            .collect();
        let id = ix[&identity(&ms)];
        let table: Vec<Vec<_>> = us
            .iter()
            .map(|t| us.iter().map(|s| ix[&product(t, s, &ms)]).collect())
            .collect();
        let inv: Vec<_> = ii.iter().map(|s| ix[s]).collect();
        let cm: Vec<Vec<_>> = (0..us.len())
            .map(|t| {
                (0..us.len())
                    .map(|s| table[table[table[t][s]][inv[t]]][inv[s]])
                    .collect()
            })
            .collect();
        let mut gs = vec![];
        let mut words = grow(&gs, &table, id);
        for i in 0..us.len() {
            if !words.contains(&i) {
                gs.push(i);
                words = grow(&gs, &table, id);
            }
        }
        assert_eq!(words.len(), us.len());
        generators += gs.len();
        let mut bundle: BTreeMap<Vec<usize>, BTreeSet<usize>> = BTreeMap::new();
        for (i, d) in cm.iter().enumerate() {
            let sig = gs.iter().map(|&j| d[j]).collect::<Vec<_>>();
            bundle.entry(sig).or_default().insert(i);
        }
        let solve = |n: &[usize], d: &[usize], neutral: bool| -> bool {
            gs.iter().zip(d).all(|(&s, &c)| {
                let lhs = diff(
                    &product(n, &us[s], &ms),
                    &product(&product(&us[c], &us[s], &ms), n, &ms),
                    &ms,
                );
                let rhs = if neutral {
                    vec![0; q * q]
                } else {
                    product(&ns[c], &us[s], &ms)
                };
                lhs == rhs
            })
        };
        for (d, actual) in &bundle {
            let m = *actual.first().unwrap();
            let kernel: BTreeSet<_> = ns
                .iter()
                .filter(|n| solve(n, d, true))
                .map(|n| ix[&unit(&sum(&ns[m], n, &ms), &ms)])
                .collect();
            assert_eq!(kernel, *actual);
            for (i, n) in ns.iter().enumerate() {
                let affine = solve(n, d, false);
                assert_eq!(affine, actual.contains(&i));
                if affine {
                    for (&s, &c) in gs.iter().zip(d) {
                        assert_eq!(table[i][s], table[table[c][s]][i]);
                    }
                }
                systems += 1;
            }
            fibers += 1;
            trials += ns.len();
        }
        // A tuple assembled from independently chosen coordinates need not be realized.
        if gs.len() >= 2 {
            let keys: Vec<_> = bundle.keys().collect();
            'outer: for x in &keys {
                for y in &keys {
                    let mut q = x.to_vec();
                    q[0] = y[0];
                    if !bundle.contains_key(&q) {
                        assert!(ns.iter().all(|n| !solve(n, &q, false)));
                        empty += 1;
                        break 'outer;
                    }
                }
            }
        }
        let mut z = BTreeSet::from([id]);
        for _ in 0..a {
            let direct: BTreeSet<_> = (0..ns.len())
                .filter(|&i| cm[i].iter().all(|c| z.contains(c)))
                .collect();
            let bundled: BTreeSet<_> = bundle
                .iter()
                .filter(|(d, _)| d.iter().all(|c| z.contains(c)))
                .flat_map(|(_, x)| x.iter().copied())
                .collect();
            assert_eq!(direct, bundled);
            quotient += ns.len();
            z = direct;
        }
    }
    assert!(empty > 0);
    eprintln!("{fibers} ordered fibers; {systems} affine decisions; {trials} kernel offsets tested; {generators} generators; {quotient} quotient decisions; {empty} unrealized tuples rejected");
}

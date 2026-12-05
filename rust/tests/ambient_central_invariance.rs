//! §7.328.5: ambient transport with actual inverses and independent center tests.
use std::collections::{HashMap, HashSet};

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

fn scale(p: usize, v: &[usize], ms: &[usize]) -> Vec<usize> {
    v.iter()
        .enumerate()
        .map(|(i, c)| p * c % ms[i / ms.len()])
        .collect()
}
fn vanishes(a: &[usize], ms: &[usize], p: usize, k: u32) -> bool {
    let q = ms.len();
    a.iter().enumerate().all(|(t, v)| {
        let source = ms[t % q];
        (v * (source / source.min(p.pow(k)))) % ms[t / q] == 0
    })
}

#[test]
fn ambient_transvections_keep_central_membership_and_boundary() {
    let (
        mut trans,
        mut outer,
        mut rels,
        mut residues,
        mut centers,
        mut terminals,
        mut orbits,
        mut blocked,
    ) = (0, 0, 0, 0, 0, 0, 0, 0);
    for (p, es) in [(2usize, [2u32, 3]), (2, [3, 3]), (3, [2, 3])] {
        let q = es.len();
        let a = es.into_iter().max().unwrap();
        let ms: Vec<_> = es.iter().map(|&e| p.pow(e)).collect();
        let rad: Vec<_> = es
            .iter()
            .flat_map(|&a| es.iter().map(move |&b| p.pow(a.min(b - 1))))
            .collect();
        let ns: Vec<Vec<usize>> = tuples(&rad)
            .into_iter()
            .map(|d| {
                d.iter()
                    .enumerate()
                    .map(|(k, v)| v * (ms[k / q] / rad[k]))
                    .collect()
            })
            .collect();
        let idx: HashMap<_, _> = ns
            .iter()
            .enumerate()
            .map(|(i, n)| (n.as_slice(), i))
            .collect();
        let id = identity(&ms);
        let zero = vec![0; q * q];
        let us: Vec<_> = ns.iter().map(|n| unit(n, &ms)).collect();
        let ins: Vec<_> = ns.iter().map(|n| inverse_near(n, &ms, a)).collect();
        let mut li = Vec::new();
        let mut gr = Vec::new();
        for (i, n) in ns.iter().enumerate() {
            let (mut lr, mut rr) = (Vec::new(), Vec::new());
            for (j, x) in ns.iter().enumerate() {
                let ab = diff(&product(n, x, &ms), &product(x, n, &ms), &ms);
                let gb = diff(
                    &product(
                        &product(&product(&us[i], &us[j], &ms), &ins[i], &ms),
                        &ins[j],
                        &ms,
                    ),
                    &id,
                    &ms,
                );
                lr.push(idx[ab.as_slice()]);
                rr.push(idx[gb.as_slice()]);
            }
            li.push(lr);
            gr.push(rr);
        }
        let base: Vec<_> = ns.iter().map(|n| *n == zero).collect();
        let (mut ls, mut gs) = (vec![base.clone()], vec![base]);
        for k in 0..=a as usize {
            ls.push(li.iter().map(|row| row.iter().all(|&i| ls[k][i])).collect());
            gs.push(gr.iter().map(|row| row.iter().all(|&i| gs[k][i])).collect());
        }
        let pl: Vec<HashSet<_>> = ls
            .iter()
            .map(|l| {
                ns.iter()
                    .zip(l)
                    .filter(|(_, b)| **b)
                    .map(|(n, _)| scale(p, n, &ms))
                    .collect()
            })
            .collect();
        for row in 0..q {
            let col = 1 - row;
            for c in (0..ms[row]).filter(|&c| (c * ms[col]) % ms[row] == 0) {
                let mut x = zero.clone();
                x[row * q + col] = c;
                let u = unit(&x, &ms);
                let ui = diff(&id, &x, &ms);
                assert_eq!(product(&u, &ui, &ms), id);
                assert_eq!(product(&ui, &u, &ms), id);
                outer += usize::from(!vanishes(&x, &ms, p, 1));
                trans += 1;
                let conj = |n: &[usize]| product(&product(&u, n, &ms), &ui, &ms);
                for (i, n) in ns.iter().enumerate() {
                    let m = conj(n);
                    let j = idx[m.as_slice()];
                    let d = diff(&m, n, &ms);
                    let di = idx[d.as_slice()];
                    let xnx = product(&product(&x, n, &ms), &x, &ms);
                    let mut quadratic = zero.clone();
                    quadratic[row * q + col] = c * c * n[col * q + row] % ms[row];
                    assert_eq!(xnx, quadratic);
                    assert_eq!(
                        d,
                        diff(
                            &diff(&product(&x, n, &ms), &product(n, &x, &ms), &ms),
                            &xnx,
                            &ms
                        )
                    );
                    let r = diff(&product(&conj(&us[i]), &ins[i], &ms), &id, &ms);
                    assert_eq!(r, product(&d, &ins[i], &ms));
                    let ri = idx[r.as_slice()];
                    rels += 1;
                    for h in 1..=a {
                        if vanishes(&d, &ms, p, h) {
                            assert!(vanishes(&diff(&r, &d, &ms), &ms, p, h + 1));
                            residues += 1;
                        }
                    }
                    let pn = scale(p, n, &ms);
                    let pm = scale(p, &m, &ms);
                    assert_eq!(pm, conj(&pn));
                    let pni = idx[pn.as_slice()];
                    let pmi = idx[pm.as_slice()];
                    for k in 0..ls.len() {
                        assert_eq!(gs[k][i], gs[k][j]);
                        assert_eq!(ls[k][i], ls[k][j]);
                        centers += 1;
                        if gs[k][i] && scale(p, &d, &ms) == zero {
                            assert!(gs[k][ri] && ls[k][di]);
                            terminals += usize::from(d != zero);
                        }
                        if ls[k][pni] {
                            assert!(ls[k][pmi]);
                            assert_eq!(pl[k].contains(&pn), pl[k].contains(&pm));
                            blocked += usize::from(!pl[k].contains(&pn));
                            orbits += 1;
                        }
                    }
                }
            }
        }
    }
    assert!(outer > 0 && terminals > 0 && blocked > 0 && residues > 0);
    println!("{trans} transvections ({outer} outside the invisible group); {rels} exact differences; {residues} leading-residue checks; {centers} center comparisons; {terminals} nonzero terminal checks; {orbits} orbit checks ({blocked} outside kernel)");
}

//! §7.327.4: exhaustive comparisons on finite carriers at every tested depth.
use std::collections::HashMap;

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

#[test]
fn terminal_upper_centers_match_ordered_words() {
    let (mut layers, mut memberships, mut formulae, mut nontrivial, mut unit_checks) =
        (0, 0, 0, 0, 0);
    let mut changes = 0;
    for (p, es) in [
        (2usize, &[1u32, 1][..]),
        (2, &[2, 3]),
        (2, &[3, 3]),
        (2, &[1, 2, 3]),
        (3, &[2, 3]),
        (5, &[1, 2]),
    ] {
        let q = es.len();
        let a = *es.iter().max().unwrap();
        let ms: Vec<_> = es.iter().map(|&e| p.pow(e)).collect();
        let rad: Vec<_> = es
            .iter()
            .flat_map(|&a| es.iter().map(move |&b| p.pow(a.min(b - 1))))
            .collect();
        let ns: Vec<Vec<usize>> = tuples(&rad)
            .into_iter()
            .map(|ds| {
                ds.iter()
                    .enumerate()
                    .map(|(k, d)| d * (ms[k / q] / rad[k]))
                    .collect()
            })
            .collect();
        let index: HashMap<_, _> = ns
            .iter()
            .enumerate()
            .map(|(i, n)| (n.as_slice(), i))
            .collect();
        let zero = vec![0; q * q];
        let id = identity(&ms);
        let z = index[zero.as_slice()];
        let is_terminal: Vec<_> = ns
            .iter()
            .map(|v| v.iter().enumerate().all(|(k, c)| (p * c) % ms[k / q] == 0))
            .collect();
        let units: Vec<_> = ns.iter().map(|v| unit(v, &ms)).collect();
        let invs: Vec<_> = ns.iter().map(|v| inverse_near(v, &ms, a)).collect();
        let mut lie: Vec<Vec<usize>> = Vec::new();
        let mut grp: Vec<Vec<usize>> = Vec::new();
        let mut right: Vec<Vec<(usize, usize)>> = Vec::new();
        for (i, v) in ns.iter().enumerate() {
            let mut li = Vec::new();
            let mut gi = Vec::new();
            let mut ri = Vec::new();
            for (j, x) in ns.iter().enumerate() {
                let vx = product(v, x, &ms);
                let xv = product(x, v, &ms);
                let c = diff(
                    &product(
                        &product(&product(&units[i], &units[j], &ms), &invs[i], &ms),
                        &invs[j],
                        &ms,
                    ),
                    &id,
                    &ms,
                );
                li.push(index[diff(&vx, &xv, &ms).as_slice()]);
                gi.push(index[c.as_slice()]);
                if is_terminal[i] {
                    assert_eq!(xv, zero);
                    assert_eq!(c, product(&vx, &invs[j], &ms));
                    assert_eq!(product(&c, &units[j], &ms), vx);
                    assert!(is_terminal[index[c.as_slice()]] && is_terminal[index[vx.as_slice()]]);
                    nontrivial += usize::from(c != vx);
                    formulae += 1;
                    ri.push((index[vx.as_slice()], index[c.as_slice()]));
                }
            }
            lie.push(li);
            grp.push(gi);
            right.push(ri);
        }
        let base: Vec<_> = (0..ns.len()).map(|i| i == z).collect();
        let (mut lc, mut gc, mut wb) = (base.clone(), base.clone(), base);
        for depth in 0..=a + 1 {
            for i in 0..ns.len() {
                if !is_terminal[i] {
                    continue;
                }
                assert_eq!(lc[i], wb[i]);
                assert_eq!(gc[i], wb[i]);
                memberships += 1;
                for &(plain, transported) in &right[i] {
                    assert_eq!(wb[plain], wb[transported]);
                    unit_checks += 1;
                }
            }
            layers += 1;
            let new_words: Vec<_> = right
                .iter()
                .enumerate()
                .map(|(i, row)| is_terminal[i] && row.iter().all(|&(a, _)| wb[a]))
                .collect();
            if depth <= a && new_words != wb {
                changes += 1;
            }
            wb = new_words;
            lc = lie.iter().map(|row| row.iter().all(|&i| lc[i])).collect();
            gc = grp.iter().map(|row| row.iter().all(|&i| gc[i])).collect();
        }
        assert!(wb.iter().zip(is_terminal).all(|(x, y)| *x == y));
    }
    assert!(changes >= 6);
    // Three consecutive summand heights admit a nonzero inverse-tail correction.
    let ms = [4, 8, 16];
    let v = [2, 0, 0, 0, 0, 0, 0, 0, 0];
    let x = [0, 1, 0, 0, 0, 1, 0, 0, 0];
    let y = [0, 0, 0, 0, 0, 1, 0, 0, 0];
    let t = unit(&v, &ms);
    let s = unit(&x, &ms);
    let si = inverse_near(&x, &ms, 4);
    let ti = inverse_near(&v, &ms, 4);
    let vx = product(&v, &x, &ms);
    let c = diff(
        &product(&product(&product(&t, &s, &ms), &ti, &ms), &si, &ms),
        &identity(&ms),
        &ms,
    );
    assert_ne!(c, vx);
    assert_eq!(c, product(&vx, &si, &ms));
    assert_eq!(product(&c, &s, &ms), vx);
    assert!(product(&vx, &y, &ms).iter().any(|&n| n != 0));
    assert_eq!(product(&c, &y, &ms), product(&vx, &y, &ms));
    formulae += 1;
    nontrivial += 1;

    println!("{layers} carrier-depth layers; {memberships} terminal membership comparisons; {formulae} exact commutator formulae ({nontrivial} nonidentity transports); {unit_checks} unit-stability checks");
}

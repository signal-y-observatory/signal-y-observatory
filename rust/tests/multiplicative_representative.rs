//! §7.328.1: exact unit transport and terminal lifts without an ideal hypothesis.
use std::collections::BTreeSet;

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

fn scale(k: usize, a: &[usize], ms: &[usize]) -> Vec<usize> {
    a.iter()
        .enumerate()
        .map(|(i, x)| k * x % ms[i / ms.len()])
        .collect()
}

#[test]
fn terminal_representative_gate_for_nonideal_cosets() {
    let (mut pairs, mut anchors, mut lifts, mut changed_order_side, mut nonideal, mut scale_checks) =
        (0, 0, 0, 0, 0, 0);
    for (p, es, upper) in [
        (2usize, [4u32, 4], false),
        (2, [4, 4], true),
        (2, [2, 3], true),
        (3, [2, 3], true),
        (3, [2, 2], false),
    ] {
        let a = es.into_iter().max().unwrap();
        let ms: Vec<_> = es.iter().map(|&b| p.pow(b)).collect();
        let q = ms.len();
        let rad: Vec<_> = es
            .iter()
            .flat_map(|&b| es.iter().map(move |&c| p.pow(b.min(c - 1))))
            .collect();
        let ns: Vec<Vec<usize>> = tuples(&rad)
            .into_iter()
            .map(|d| {
                d.iter()
                    .enumerate()
                    .map(|(i, v)| v * (ms[i / q] / rad[i]))
                    .collect()
            })
            .collect();
        let ls: BTreeSet<_> = if upper {
            ns.iter()
                .filter(|x| x[0] == 0 && x[2] == 0 && x[3] == 0)
                .cloned()
                .collect()
        } else {
            (0..ms[0]).step_by(p).map(|s| vec![s, 0, 0, s]).collect()
        };
        let pl: BTreeSet<_> = ls.iter().map(|d| scale(p, d, &ms)).collect();
        let id = identity(&ms);
        let zero = vec![0; q * q];
        let ls_with_units: Vec<_> = ls
            .iter()
            .map(|d| (d, unit(d, &ms), inverse_near(d, &ms, a)))
            .collect();
        for (d, u, di) in &ls_with_units {
            assert!(ls.contains(&diff(di, &id, &ms)));
            for (e, w, _) in &ls_with_units {
                assert!(ls.contains(&diff(&product(u, w, &ms), &id, &ms)));
                assert!(ls.contains(&diff(d, e, &ms)));
            }
        }
        if ns.iter().any(|n| {
            ls.iter()
                .any(|d| !ls.contains(&product(d, n, &ms)) || !ls.contains(&product(n, d, &ms)))
        }) {
            nonideal += 1;
        }
        for n in &ns {
            let t = unit(n, &ms);
            let mut actual = false;
            let mut coset = BTreeSet::new();
            let mut changes = BTreeSet::new();
            for (d, u, di) in &ls_with_units {
                let nd = diff(n, d, &ms);
                let change = diff(&product(&t, di, &ms), &id, &ms);
                assert_eq!(change, product(&nd, di, &ms));
                assert_eq!(nd, product(&change, u, &ms));
                assert_eq!(product(&unit(&change, &ms), u, &ms), t);
                changed_order_side += usize::from(change != product(di, &nd, &ms));
                for k in 0..=ms[q - 1] {
                    assert_eq!(scale(k, &change, &ms) == zero, scale(k, &nd, &ms) == zero);
                    scale_checks += 1;
                }
                actual |= scale(p, &change, &ms) == zero;
                coset.insert(product(&t, u, &ms));
                changes.insert(unit(&change, &ms));
                pairs += 1;
            }
            assert_eq!(coset, changes);
            assert_eq!(actual, pl.contains(&scale(p, n, &ms)));
            lifts += usize::from(actual);
            anchors += 1;
        }
    }
    assert!(lifts > 0 && lifts < anchors && changed_order_side > 0 && nonideal > 0);
    println!("{pairs} ordered changes; {anchors} coset anchors; {lifts} terminal lifts; {changed_order_side} side-order counterchecks; {nonideal} nonideal families; {scale_checks} additive order checks");
}

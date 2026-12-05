//! §7.328.2: independent finite upper centers and the saturation gate.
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

fn scale(p: usize, n: &[usize], ms: &[usize]) -> Vec<usize> {
    n.iter()
        .enumerate()
        .map(|(i, x)| (p * x) % ms[i / ms.len()])
        .collect()
}

#[test]
fn vanishing_obstruction_forces_central_lift_under_stage_gate() {
    let (mut stages, mut saturated, mut inspected, mut gates, mut closure, mut lifts) =
        (0, 0, 0, 0, 0, 0);
    let mut nonsaturated = 0;
    for (p, es) in [
        (2usize, &[2u32, 3][..]),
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
        let units: Vec<_> = ns.iter().map(|v| unit(v, &ms)).collect();
        let invs: Vec<_> = ns.iter().map(|v| inverse_near(v, &ms, a)).collect();
        let scaled: Vec<_> = ns.iter().map(|v| scale(p, v, &ms)).collect();
        let scaled_indices: Vec<_> = scaled.iter().map(|n| index[n.as_slice()]).collect();
        let inverse_indices: Vec<_> = invs
            .iter()
            .map(|n| index[diff(n, &id, &ms).as_slice()])
            .collect();
        let mut lie = Vec::new();
        let mut grp = Vec::new();
        let mut mul = Vec::new();
        for (i, v) in ns.iter().enumerate() {
            let (mut li, mut gi, mut mi) = (Vec::new(), Vec::new(), Vec::new());
            for (j, x) in ns.iter().enumerate() {
                li.push(index[diff(&product(v, x, &ms), &product(x, v, &ms), &ms).as_slice()]);
                let action = product(&units[i], &units[j], &ms);
                let c = diff(
                    &product(&product(&action, &invs[i], &ms), &invs[j], &ms),
                    &id,
                    &ms,
                );
                gi.push(index[c.as_slice()]);
                mi.push(index[diff(&action, &id, &ms).as_slice()]);
            }
            lie.push(li);
            grp.push(gi);
            mul.push(mi);
        }
        let mut lc: Vec<_> = (0..ns.len()).map(|i| i == z).collect();
        let mut gc = lc.clone();
        for _ in 0..=a + 1 {
            let ls: Vec<_> = (0..ns.len()).filter(|&i| lc[i]).collect();
            let gs: Vec<_> = (0..ns.len()).filter(|&i| gc[i]).collect();
            for &i in &gs {
                for &j in &gs {
                    assert!(gc[mul[i][j]]);
                    closure += 1;
                }
            }
            let stage_gate = ls
                .iter()
                .all(|&i| gc[i] && lc[inverse_indices[i]] && ls.iter().all(|&j| lc[mul[i][j]]));
            let pl: HashSet<_> = ls.iter().map(|&i| scaled_indices[i]).collect();
            let sat = scaled_indices.iter().all(|&pn| !lc[pn] || pl.contains(&pn));
            if sat {
                saturated += 1;
            } else {
                nonsaturated += 1;
            }
            if stage_gate {
                gates += 1;
                for &i in &gs {
                    let pn = scaled_indices[i];
                    let vanish = pl.contains(&pn);
                    assert_eq!(lc[i], vanish);
                    if sat && lc[pn] {
                        assert!(lc[i]);
                    }
                    let lift = ls.iter().copied().find(|&d| scaled_indices[d] == pn);
                    assert_eq!(lift.is_some(), vanish);
                    if let Some(d) = lift {
                        let v = mul[i][inverse_indices[d]];
                        assert_eq!(scaled_indices[v], z);
                        assert!(gc[v] && lc[v]);
                        assert_eq!(mul[v][d], i);
                        lifts += 1;
                    }
                    inspected += 1;
                }
            }
            stages += 1;
            lc = lie.iter().map(|r| r.iter().all(|&i| lc[i])).collect();
            gc = grp.iter().map(|r| r.iter().all(|&i| gc[i])).collect();
        }
    }
    assert!(gates > 0 && saturated > 0 && nonsaturated > 0 && lifts > 0);
    println!("{stages} carrier-depth stages; {gates} stage gates; {saturated} saturated and {nonsaturated} nonsaturated stages; {closure} central products; {inspected} central membership tests; {lifts} explicit terminal lifts");
}

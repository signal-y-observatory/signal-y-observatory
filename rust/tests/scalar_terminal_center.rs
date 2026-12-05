//! §7.325.2: independent center tests and canonical scalar–terminal digits.

fn tuples(moduli: &[usize]) -> Vec<Vec<usize>> {
    (0..moduli.iter().product())
        .map(|mut k| {
            moduli
                .iter()
                .map(|m| {
                    let d = k % m;
                    k /= m;
                    d
                })
                .collect()
        })
        .collect()
}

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
fn scalar(s: usize, ms: &[usize]) -> Vec<usize> {
    let q = ms.len();
    (0..q * q)
        .map(|t| if t / q == t % q { s % ms[t / q] } else { 0 })
        .collect()
}
fn shift(n: &[usize], s: usize, ms: &[usize]) -> Vec<usize> {
    n.iter()
        .zip(scalar(s, ms))
        .enumerate()
        .map(|(t, (x, y))| (x + y) % ms[t / ms.len()])
        .collect()
}
fn minus_scalar(n: &[usize], s: usize, ms: &[usize]) -> Vec<usize> {
    n.iter()
        .zip(scalar(s, ms))
        .enumerate()
        .map(|(t, (x, y))| (x + ms[t / ms.len()] - y) % ms[t / ms.len()])
        .collect()
}

#[test]
fn ordinary_group_and_ring_centers_have_the_exact_canonical_codes() {
    use std::collections::BTreeSet;
    let (mut candidates, mut pairs, mut receipts, mut anchors) = (0, 0, 0, 0);
    for (p, es) in [
        (2usize, &[1u32][..]),
        (2, &[1, 1]),
        (2, &[3]),
        (2, &[2, 3]),
        (2, &[3, 3]),
        (2, &[1, 2, 3]),
        (2, &[1, 3, 3]),
        (2, &[2, 4]),
        (3, &[2]),
        (3, &[2, 2]),
        (3, &[1, 2, 2]),
        (5, &[1, 2]),
        (5, &[2, 2]),
    ] {
        let q = es.len();
        let a = *es.iter().max().unwrap();
        let ms: Vec<_> = es.iter().map(|&e| p.pow(e)).collect();
        let m = es.iter().position(|&e| e == a).unwrap();
        let cmod = p.pow(a - 1);
        let columns: Vec<Vec<usize>> = (0..q * q)
            .map(|t| {
                let (i, j) = (t / q, t % q);
                (0..ms[i])
                    .filter(|&c| c * (ms[j] / p) % ms[i] == 0)
                    .collect()
            })
            .collect();
        let radices: Vec<_> = columns.iter().map(Vec::len).collect();
        let mut probes = vec![];
        for t in 0..q * q {
            if columns[t].len() > 1 {
                let mut n = vec![0; q * q];
                n[t] = columns[t][1];
                probes.push(n);
            }
        }
        let terminal = |n: &[usize]| {
            n.iter()
                .enumerate()
                .all(|(t, &c)| (es[t % q] == a && a >= 2 || c == 0) && p * c % ms[t / q] == 0)
        };
        let active: Vec<_> = (0..q * q).filter(|t| es[t % q] == a && a >= 2).collect();
        let mut codes = BTreeSet::new();
        for digits in tuples(&radices) {
            let n: Vec<_> = digits.iter().zip(&columns).map(|(&d, cs)| cs[d]).collect();
            let tg = shift(&n, 1, &ms);
            let mut ring = true;
            let mut group = true;
            for d in &probes {
                let xg = shift(d, 1, &ms);
                ring &= product(&n, d, &ms) == product(d, &n, &ms);
                group &= product(&tg, &xg, &ms) == product(&xg, &tg, &ms);
                pairs += 1;
            }
            let s = n[m * q + m] % cmod;
            let r = minus_scalar(&n, s, &ms);
            assert_eq!(ring, group);
            assert_eq!(ring, s % p == 0 && terminal(&r));
            if ring {
                for j in 0..q {
                    if es[j] == a {
                        assert_eq!(n[j * q + j] % cmod, s);
                        anchors += 1;
                    }
                }
                assert!(codes.insert((
                    s / p,
                    active
                        .iter()
                        .map(|&t| r[t] / (ms[t / q] / p))
                        .collect::<Vec<_>>()
                )));
                assert_eq!(shift(&r, s, &ms), n);
                receipts += 1;
            }
            candidates += 1;
        }
        assert_eq!(
            codes.len(),
            p.pow(a.saturating_sub(2) + active.len() as u32)
        );
        for s in (0..ms[m]).step_by(p) {
            assert_eq!(terminal(&scalar(s, &ms)), s % cmod == 0);
        }
    }
    // Multiplying the central scalar 2I by an invisible direction need not stay central.
    let ms = [16, 16];
    let n = [0, 2, 0, 0];
    let d = [0, 0, 0, 2];
    let multiplied = product(&scalar(2, &ms), &n, &ms);
    assert_ne!(product(&multiplied, &d, &ms), product(&d, &multiplied, &ms));
    eprintln!("{candidates} invisible candidates; {pairs} paired ring/group probes; {receipts} center codes; {anchors} maximal-anchor checks");
}

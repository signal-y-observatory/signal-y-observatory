//! §7.325.1: exhaustive candidates and independent two-sided elementary annihilation.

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
#[test]
fn terminal_maximal_column_annihilator_is_exact() {
    use std::collections::BTreeSet;
    let (mut candidates, mut tests, mut ann_count, mut receipts) = (0, 0, 0, 0);
    for (p, es) in [
        (2usize, &[1u32][..]),
        (2, &[1, 1]),
        (2, &[3]),
        (2, &[2, 3]),
        (2, &[3, 3]),
        (2, &[1, 2, 3]),
        (2, &[1, 3, 3]),
        (3, &[2]),
        (3, &[2, 2]),
        (3, &[1, 2, 2]),
        (5, &[1, 2]),
        (5, &[2, 2]),
    ] {
        let q = es.len();
        let a = *es.iter().max().unwrap();
        let ms: Vec<_> = es.iter().map(|&e| p.pow(e)).collect();
        // Build each coordinate by scanning actions on the genuine terminal basis.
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
        let active: Vec<_> = (0..q * q).filter(|t| es[t % q] == a).collect();
        let mut coded = BTreeSet::new();
        for digits in tuples(&radices) {
            let n: Vec<_> = digits.iter().zip(&columns).map(|(&d, cs)| cs[d]).collect();
            let mut empirical = true;
            for probe in &probes {
                empirical &= product(&n, probe, &ms).iter().all(|&x| x == 0);
                empirical &= product(probe, &n, &ms).iter().all(|&x| x == 0);
                tests += 2;
            }
            let described = n
                .iter()
                .enumerate()
                .all(|(t, &x)| (es[t % q] == a && a >= 2 || x == 0) && p * x % ms[t / q] == 0);
            assert_eq!(empirical, described);
            if empirical {
                ann_count += 1;
                let mut reconstructed = vec![0; q * q];
                let ds: Vec<_> = active.iter().map(|&t| n[t] / (ms[t / q] / p)).collect();
                for (&t, &d) in active.iter().zip(&ds) {
                    assert!(d < p);
                    reconstructed[t] = d * (ms[t / q] / p);
                }
                assert_eq!(reconstructed, n);
                assert!(coded.insert(ds));
                receipts += 1;
            }
            candidates += 1;
        }
        let q_m = if a == 1 { 0 } else { active.len() };
        assert_eq!(coded.len(), p.pow(q_m as u32));
    }
    eprintln!("{candidates} invisible candidates; {tests} two-sided probe products; {ann_count} annihilator members; {receipts} reversible digit codes");
}

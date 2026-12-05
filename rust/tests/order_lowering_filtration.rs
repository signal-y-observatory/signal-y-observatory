//! §7.323.3: compare level membership, quotients, and products with group actions.
use std::collections::{BTreeMap, BTreeSet};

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

fn act(c: &[usize], x: &[usize], ms: &[usize]) -> Vec<usize> {
    ms.iter()
        .enumerate()
        .map(|(i, m)| {
            x.iter()
                .enumerate()
                .map(|(j, &xj)| c[i * ms.len() + j] * xj)
                .sum::<usize>()
                % m
        })
        .collect()
}

#[test]
fn order_lowering_filtration_matches_actions() {
    let (mut endos, mut levels, mut products) = (0, 0, 0);
    for (p, es) in [
        (2usize, &[1u32][..]),
        (2, &[1, 2]),
        (2, &[2, 3]),
        (2, &[1, 2, 3]),
        (3, &[1, 2]),
        (3, &[2, 2]),
        (5, &[1, 2]),
    ] {
        let q = es.len();
        let a = *es.iter().max().unwrap() as usize;
        let ms: Vec<_> = es.iter().map(|&e| p.pow(e)).collect();
        let row_ms: Vec<_> = ms.iter().flat_map(|&m| std::iter::repeat_n(m, q)).collect();
        let depth = |k: usize| {
            es.iter()
                .flat_map(|&a| es.iter().map(move |&b| a.min(b.saturating_sub(k as u32))))
                .collect::<Vec<_>>()
        };
        let params: Vec<_> = depth(0).iter().map(|&x| p.pow(x)).collect();
        let xs = tuples(&ms);
        let torsion: Vec<_> = (0..=a + 1)
            .map(|k| {
                xs.iter()
                    .filter(|x| x.iter().zip(&ms).all(|(x, m)| p.pow(k as u32) * x % m == 0))
                    .collect::<Vec<_>>()
            })
            .collect();
        let mut nk = vec![Vec::new(); a + 2];
        for digits in tuples(&params) {
            let c: Vec<_> = digits
                .iter()
                .zip(&params)
                .zip(&row_ms)
                .map(|((&d, b), m)| d * (m / b))
                .collect();
            endos += 1;
            for k in 0..=a + 1 {
                let empirical = torsion[k]
                    .iter()
                    .all(|x| act(&c, x, &ms).iter().all(|&v| v == 0));
                let coefficient = depth(k)
                    .iter()
                    .zip(&row_ms)
                    .zip(&c)
                    .all(|((&b, m), x)| x % (m / p.pow(b)) == 0);
                assert_eq!(empirical, coefficient);
                if empirical {
                    nk[k].push(c.clone());
                    for h in 0..=a + 1 {
                        for x in &torsion[h] {
                            assert!(act(&c, x, &ms).iter().zip(&ms).all(|(v, m)| p
                                .pow(h.saturating_sub(k) as u32)
                                * v
                                % m
                                == 0));
                        }
                    }
                }
                levels += 1;
            }
        }
        for k in 0..=a {
            let b = depth(k).iter().sum::<u32>();
            let d = b - depth(k + 1).iter().sum::<u32>();
            assert_eq!(nk[k].len(), p.pow(b));
            let mut classes = BTreeMap::new();
            let lower: BTreeSet<_> = nk[k + 1].iter().collect();
            for c in &nk[k] {
                let multiplied: Vec<_> = c.iter().zip(&row_ms).map(|(x, m)| p * x % m).collect();
                assert!(lower.contains(&multiplied));
                let restricted: Vec<_> = torsion[k + 1].iter().map(|x| act(c, x, &ms)).collect();
                *classes.entry(restricted).or_insert(0) += 1;
            }
            assert_eq!(classes.len(), p.pow(d));
            assert!(classes.values().all(|&n| n == nk[k + 1].len()));
        }
        for i in 1..=a {
            for j in 1..=a {
                for f in &nk[i] {
                    for g in &nk[j] {
                        for x in &torsion[(i + j).min(a)] {
                            assert!(act(f, &act(g, x, &ms), &ms).iter().all(|&v| v == 0));
                        }
                        products += 1;
                    }
                }
            }
        }
        assert_eq!(nk[a].len(), 1);
        assert!(nk[a][0].iter().all(|&v| v == 0));
    }
    eprintln!(
        "{endos} endomorphisms; {levels} map-level decisions; {products} positive-level products"
    );
}

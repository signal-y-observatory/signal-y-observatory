//! §7.323.4: independent finite inverse, normality, and residue replay.
use std::collections::BTreeSet;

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
fn invisible_automorphisms_replay_the_geometric_inverse_and_residue() {
    let (mut inverses, mut conjugates, mut residues) = (0, 0, 0);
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
        let a = *es.iter().max().unwrap();
        let ms: Vec<_> = es.iter().map(|&e| p.pow(e)).collect();
        let targets: Vec<_> = ms.iter().flat_map(|&m| std::iter::repeat_n(m, q)).collect();
        let params: Vec<_> = targets
            .iter()
            .enumerate()
            .map(|(j, &m)| m.min(ms[j % q]))
            .collect();
        let xs = tuples(&ms);
        let levels: Vec<Vec<&Vec<usize>>> = (0..=a + 1)
            .map(|k| {
                xs.iter()
                    .filter(|x| x.iter().zip(&ms).all(|(&x, &m)| p.pow(k) * x % m == 0))
                    .collect()
            })
            .collect();
        let add = |x: &[usize], y: &[usize]| -> Vec<usize> {
            x.iter()
                .zip(y)
                .zip(&ms)
                .map(|((u, v), m)| (u + v) % m)
                .collect()
        };
        let near = |n: &[usize], x: &[usize]| add(x, &act(n, x, &ms));
        let finite_inverse = |n: &[usize], x: &[usize]| {
            let mut acc = vec![0; q];
            for _ in 0..a {
                let t = act(n, &acc, &ms);
                acc = x
                    .iter()
                    .zip(&t)
                    .zip(&ms)
                    .map(|((u, v), m)| (u + m - v) % m)
                    .collect();
            }
            acc
        };
        let mut ambient = vec![];
        let mut fixed = vec![vec![]; a as usize + 1];
        let mut translated = BTreeSet::new();
        let mut invisible = BTreeSet::new();
        for d in tuples(&params) {
            let n: Vec<_> = d
                .iter()
                .zip(&params)
                .zip(&targets)
                .map(|((&d, b), m)| d * (m / b))
                .collect();
            let image: Vec<_> = xs.iter().map(|x| act(&n, x, &ms)).collect();
            if image.iter().collect::<BTreeSet<_>>().len() == xs.len() {
                if xs.len() <= 27 {
                    ambient.push(n.clone());
                }
                if levels[1].iter().all(|x| act(&n, x, &ms) == **x) {
                    invisible.insert(image);
                }
            }
            for k in 1..=a as usize {
                if !levels[k]
                    .iter()
                    .all(|x| act(&n, x, &ms).iter().all(|&v| v == 0))
                {
                    break;
                }
                fixed[k].push(n.clone());
            }
        }
        for n in &fixed[1] {
            assert!(translated.insert(xs.iter().map(|x| near(n, x)).collect()));
            for x in &xs {
                assert_eq!(near(n, &finite_inverse(n, x)), *x);
                assert_eq!(finite_inverse(n, &near(n, x)), *x);
                inverses += 1;
            }
        }
        assert_eq!(translated, invisible);
        for k in 1..=a as usize {
            for n in &fixed[k] {
                for f in &ambient {
                    // Given x in E_k, f(x) is in E_k, and (I+N)(f(x)) equals f(x).
                    // This is the checked conjugation identity with f^{-1} cancelled on the left.
                    for x in &levels[k] {
                        assert_eq!(near(n, &act(f, x, &ms)), act(f, x, &ms));
                        conjugates += 1;
                    }
                }
                for m in &fixed[k] {
                    for x in &levels[k + 1] {
                        let composed = near(n, &near(m, x));
                        let dx = add(&act(n, x, &ms), &act(m, x, &ms));
                        assert_eq!(composed, add(x, &dx));
                        residues += 1;
                    }
                }
            }
        }
    }
    eprintln!("{inverses} two-sided inverse replays; {conjugates} conjugation checks; {residues} product residue checks");
}

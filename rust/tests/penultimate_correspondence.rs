//! §7.324.4: compare full ordinary group and Lie coordinates before and at cutoff.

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

#[test]
fn penultimate_ordinary_coordinates_agree_for_ordered_chains() {
    let mut seed = 0xafba_7789_0123_4321u64;
    let (mut penultimate, mut visible, mut standard, mut short) = (0, 0, 0, 0);
    for p in [2usize, 3, 5, 7] {
        for a in 2..=5u32 {
            let mut shapes = vec![vec![a, a], vec![a, 1, a], vec![a, a - 1, a, 1], vec![a]];
            for b in 1..a {
                shapes.extend([vec![a, b], vec![b, 1, a], vec![1, b, a, b]]);
            }
            for es in shapes {
                let q = es.len();
                let ms: Vec<_> = es.iter().map(|&e| p.pow(e)).collect();
                let mut sorted = es.clone();
                sorted.sort_unstable_by(|a, b| b.cmp(a));
                let c = if q == 1 { 1 } else { (a - 1).min(sorted[1]) };
                let unique = q > 1 && sorted[1] < a;
                let mut pick = || -> Vec<usize> {
                    (0..q * q)
                        .map(|t| {
                            seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1);
                            let (i, j) = (t / q, t % q);
                            let free = p.pow(es[i].min(es[j] - 1));
                            (seed >> 25) as usize % free * (ms[i] / free)
                        })
                        .collect()
                };
                for _ in 0..64 {
                    let mut g = pick();
                    let mut r = g.clone();
                    for k in 1..=c {
                        if k > 1 {
                            let n = pick();
                            g = exact(&g, &n, &ms, a);
                            r = bracket(&r, &n, &ms);
                        }
                        let err = diff(&g, &r, &ms);
                        for t in 0..q * q {
                            let (i, j) = (t / q, t % q);
                            let torsion_gen = p.pow(es[j].saturating_sub(k + 1));
                            assert_eq!(err[t] * torsion_gen % ms[i], 0);
                            standard += 1;
                            if unique && k >= 2 {
                                assert_eq!(err[t] * p.pow(c - k) % ms[i], 0);
                                short += 1;
                            }
                        }
                        if k == c {
                            assert_eq!(g, r);
                            if r.iter().any(|&x| x != 0) {
                                visible += 1;
                            }
                            penultimate += 1;
                        }
                    }
                }
            }
        }
    }
    assert!(visible > 0 && short > 0);
    // At a shorter length the actual coordinates can differ, even though
    // this example makes no claim about the equality of lower centers.
    let ms = [16, 16];
    let n = [0, 2, 0, 0];
    let x = [0, 0, 2, 0];
    let g = exact(&n, &x, &ms, 4);
    let l = bracket(&n, &x, &ms);
    assert_ne!(g, l);
    assert_ne!(act(&g, &[0, 1], &ms), act(&l, &[0, 1], &ms));
    assert_eq!(exact(&g, &x, &ms, 4), bracket(&l, &x, &ms));
    eprintln!("{penultimate} full cutoff comparisons; {visible} nonzero matches; {standard} filtration and {short} shorter-image checks");
}

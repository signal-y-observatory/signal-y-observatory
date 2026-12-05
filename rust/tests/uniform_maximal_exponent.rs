//! §7.324.2: one-direction witnesses and general commutator-length ceilings.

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
fn repeated_maximal_components_reach_the_sharp_length() {
    let (mut paths, mut coordinates, mut ceilings) = (0, 0, 0);
    let mut seed = 0x84bc_0123_5b92_5401u64;
    for p in [2usize, 3, 5, 7] {
        for a in 1..=5u32 {
            for es in [
                vec![a, a],
                vec![a, 1, a],
                vec![1, a, a, a.saturating_sub(1).max(1)],
            ] {
                let q = es.len();
                let ms: Vec<_> = es.iter().map(|&x| p.pow(x)).collect();
                let m = p.pow(a);
                // Independent scalar inverse found by direct finite search.
                let u = (0..m).find(|&n| (1 + p) * n % m == 1).unwrap();
                for i in 0..q {
                    for j in 0..q {
                        if i == j || es[i] != a || es[j] != a {
                            continue;
                        }
                        let mut d = vec![0; q * q];
                        d[j * q + j] = p % m;
                        let mut r = vec![0; q * q];
                        r[i * q + j] = p % m;
                        let mut g = r.clone();
                        let (mut rc, mut gc) = (p % m, p % m);
                        let mut y = vec![0; q];
                        y[j] = 1;
                        for k in 0..=a + 1 {
                            let mut re = vec![0; q * q];
                            re[i * q + j] = rc;
                            let mut ge = vec![0; q * q];
                            ge[i * q + j] = gc;
                            assert_eq!(r, re);
                            assert_eq!(g, ge);
                            assert_eq!(rc != 0, k + 1 < a);
                            assert_eq!(gc != 0, k + 1 < a);
                            assert_eq!(act(&g, &y, &ms)[i], rc);
                            paths += 1;
                            coordinates += 2 * q * q;
                            r = bracket(&r, &d, &ms);
                            g = exact(&g, &d, &ms, a);
                            rc = rc * p % m;
                            gc = gc * (p * u % m) % m;
                            y = act(&unit(&d, &ms), &y, &ms);
                        }
                    }
                }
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
                for _ in 0..32 {
                    let mut r = pick();
                    let mut g = r.clone();
                    for _ in 1..a {
                        let n = pick();
                        r = bracket(&r, &n, &ms);
                        g = exact(&g, &n, &ms, a);
                    }
                    assert_eq!(r, vec![0; q * q]);
                    assert_eq!(g, r);
                    ceilings += 1;
                }
            }
        }
    }
    eprintln!("{paths} sharp-path steps; {coordinates} exact matrix entries; {ceilings} arbitrary length-a chain checks");
}

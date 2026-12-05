//! §7.324.3: shorter-image bounds and sharp paths with a unique maximum.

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
fn unique_maximum_cutoff_and_mixed_image_bound_are_sharp() {
    let (mut paths, mut matrices, mut chains, mut single) = (0, 0, 0, 0);
    let mut seed = 0x9ee6_f8ae_2f2f_8531u64;
    for p in [2usize, 3, 5, 7] {
        for a in 1..=5u32 {
            let m = p.pow(a);
            // A cyclic invisible automorphism group and its Lie ring are abelian.
            for n in (0..m).step_by(p).take(12) {
                let d = p % m;
                assert_eq!(bracket(&[n], &[d], &[m]), vec![0]);
                assert_eq!(exact(&[n], &[d], &[m], a), vec![0]);
                assert_eq!(d != 0, a >= 2);
                single += 1;
            }
            for b in 1..a {
                for es in [
                    vec![a, b],
                    vec![b, 1, a],
                    vec![1, b, a, b.saturating_sub(1).max(1)],
                ] {
                    let q = es.len();
                    let ms: Vec<_> = es.iter().map(|&e| p.pow(e)).collect();
                    let j = es.iter().position(|&e| e == a).unwrap();
                    let i = es.iter().position(|&e| e == b).unwrap();
                    let trunc = p.pow(b);
                    let u = (0..m).find(|&u| (1 + p) * u % m == 1).unwrap();
                    let mut d = vec![0; q * q];
                    d[j * q + j] = p;
                    let mut r = vec![0; q * q];
                    r[i * q + j] = 1;
                    let mut g = r.clone();
                    let (mut rc, mut gc) = (1, 1);
                    let mut witness = vec![0; q];
                    witness[j] = 1;
                    for k in 0..=b + 1 {
                        let mut re = vec![0; q * q];
                        re[i * q + j] = rc;
                        let mut ge = vec![0; q * q];
                        ge[i * q + j] = gc;
                        assert_eq!(r, re);
                        assert_eq!(g, ge);
                        assert_eq!(rc != 0, k < b);
                        assert_eq!(gc != 0, k < b);
                        assert_eq!(act(&g, &witness, &ms)[i], rc);
                        paths += 1;
                        r = bracket(&r, &d, &ms);
                        g = exact(&g, &d, &ms, a);
                        rc = rc * p % trunc;
                        gc = gc * (p * u % trunc) % trunc;
                        witness = act(&unit(&d, &ms), &witness, &ms);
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
                    for _ in 0..48 {
                        let mut r = pick();
                        let mut g = r.clone();
                        for k in 2..=b + 1 {
                            let d = pick();
                            r = bracket(&r, &d, &ms);
                            g = exact(&g, &d, &ms, a);
                            let killed_by = p.pow(b + 1 - k);
                            let image_bound = |n: &[usize]| {
                                n.iter()
                                    .enumerate()
                                    .all(|(t, &v)| v * killed_by % ms[t / q] == 0)
                            };
                            assert!(image_bound(&r) && image_bound(&g));
                            matrices += 2;
                        }
                        assert_eq!(r, vec![0; q * q]);
                        assert_eq!(g, r);
                        chains += 1;
                    }
                }
            }
        }
    }
    eprintln!("{paths} sharp-path steps; {matrices} intermediate image bounds; {chains} mixed chain pairs; {single} cyclic checks");
}

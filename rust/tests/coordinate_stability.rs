//! §7.326.4: representative-sensitive cosets and conditional exp/log replay.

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
fn sum(a: &[usize], b: &[usize], ms: &[usize]) -> Vec<usize> {
    a.iter()
        .zip(b)
        .enumerate()
        .map(|(t, (a, b))| (a + b) % ms[t / ms.len()])
        .collect()
}

fn ratio_inverse(d: usize, m: usize) -> Option<usize> {
    (0..m).find(|&r| d * r % m == 1)
}
fn scaled(n: &[usize], c: usize, ms: &[usize]) -> Vec<usize> {
    n.iter()
        .enumerate()
        .map(|(t, x)| c * x % ms[t / ms.len()])
        .collect()
}
fn polynomial(n: &[usize], coeffs: &[usize], ms: &[usize], signed: bool) -> Vec<usize> {
    let mut r = vec![0; n.len()];
    let mut pow = n.to_vec();
    for (k, &c) in coeffs.iter().enumerate() {
        let x = scaled(&pow, c, ms);
        r = if signed && k % 2 == 1 {
            diff(&r, &x, ms)
        } else {
            sum(&r, &x, ms)
        };
        pow = product(&pow, n, ms);
    }
    assert!(pow.iter().all(|&x| x == 0));
    r
}

#[test]
fn coordinate_transport_and_conditional_logarithm_replay() {
    let (mut links, mut obstructions, mut roundtrips, mut stable, mut units) = (0, 0, 0, 0, 0);
    for es in [&[2u32, 3][..], &[3, 3], &[1, 2, 3]] {
        let p = 2usize;
        let a = *es.iter().max().unwrap();
        let q = es.len();
        let ms: Vec<_> = es.iter().map(|&b| p.pow(b)).collect();
        let rad: Vec<_> = es
            .iter()
            .flat_map(|&b| es.iter().map(move |&c| p.pow(b.min(c - 1))))
            .collect();
        let ns: Vec<Vec<usize>> = tuples(&rad)
            .into_iter()
            .map(|d| {
                d.iter()
                    .zip(&rad)
                    .enumerate()
                    .map(|(t, (d, r))| d * (ms[t / q] / r))
                    .collect()
            })
            .collect();
        let inv: Vec<_> = ns.iter().map(|x| inverse_near(x, &ms, a)).collect();
        let id = identity(&ms);
        for (j, n) in ns.iter().enumerate() {
            let t = unit(n, &ms);
            for m in &ns {
                let s = unit(m, &ms);
                let left = diff(&product(&inv[j], &s, &ms), &id, &ms);
                let right = diff(&product(&s, &inv[j], &ms), &id, &ms);
                let delta = diff(m, n, &ms);
                assert_eq!(product(&t, &left, &ms), delta);
                assert_eq!(product(&right, &t, &ms), delta);
                links += 2;
            }
        }
    }
    // I+L is the center in adjoint coordinates, yet this left coset is not
    // an ordinary additive L-coset at the chosen anchor.
    let ms = [16, 16];
    let n = [0, 2, 0, 0];
    let c = [2, 0, 0, 2];
    let d = [0, 0, 0, 2];
    let t = unit(&n, &ms);
    let s = product(&t, &unit(&c, &ms), &ms);
    let rel = diff(
        &product(&inverse_near(&n, &ms, 4), &s, &ms),
        &identity(&ms),
        &ms,
    );
    assert_eq!(rel, c);
    let delta = diff(&s, &t, &ms);
    assert_eq!(delta, [2, 4, 0, 2]);
    assert_ne!(product(&delta, &d, &ms), product(&d, &delta, &ms));
    obstructions += 1;
    for a in 1..=8 {
        assert!(ratio_inverse(2, 2usize.pow(a)).is_none());
    }
    let mut seed = 0xbfc3_3f5a_820f_1234u64;
    for p in [3usize, 5, 7] {
        for a in 2..p.min(6) as u32 {
            let m = p.pow(a);
            let mut logarithm = vec![];
            let mut exponential = vec![];
            let mut fact = 1;
            for k in 1..a as usize {
                fact *= k;
                logarithm.push(ratio_inverse(k, m).unwrap());
                exponential.push(ratio_inverse(fact, m).unwrap());
                units += 2;
            }
            for es in [vec![a, a], vec![1, a], vec![a, 1, a - 1]] {
                let q = es.len();
                let ms: Vec<_> = es.iter().map(|&b| p.pow(b)).collect();
                for h in 0..=a {
                    for _ in 0..32 {
                        let n: Vec<_> = (0..q * q)
                            .map(|v| {
                                let (i, j) = (v / q, v % q);
                                let e = (es[i].saturating_sub(es[j] - 1)).max(h.min(es[i]));
                                let f = p.pow(e);
                                seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1);
                                (seed as usize % (ms[i] / f)) * f
                            })
                            .collect();
                        let x = polynomial(&n, &exponential, &ms, false);
                        let y = polynomial(&n, &logarithm, &ms, true);
                        assert_eq!(polynomial(&x, &logarithm, &ms, true), n);
                        assert_eq!(polynomial(&y, &exponential, &ms, false), n);
                        roundtrips += 2;
                        for r in [x, y] {
                            assert!(r
                                .iter()
                                .enumerate()
                                .all(|(t, &c)| c % p.pow(h.min(es[t / q])) == 0));
                            stable += 1;
                        }
                    }
                }
            }
        }
    }
    eprintln!("{links} exact side transports; {obstructions} nonstable coset witness; {roundtrips} exp/log round trips; {stable} power-closed checks; {units} modular denominator inverses");
}

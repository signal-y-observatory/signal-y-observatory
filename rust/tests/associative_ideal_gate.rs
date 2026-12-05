//! §7.326.3: exact group commutators, quotient products, and ideal stability.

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

#[test]
fn ideal_quotients_share_the_center_and_transport_exact_commutators() {
    let (mut pairs, mut classes, mut normal, mut shifted) = (0, 0, 0, 0);
    for (p, es) in [
        (2usize, &[2u32][..]),
        (2, &[1, 2]),
        (2, &[2, 3]),
        (2, &[3, 3]),
        (2, &[1, 2, 3]),
        (3, &[2, 2]),
    ] {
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
        let us: Vec<_> = ns.iter().map(|x| unit(x, &ms)).collect();
        let inv: Vec<_> = ns.iter().map(|x| inverse_near(x, &ms, a)).collect();
        let id = identity(&ms);
        for k in 0..=a {
            // Ideal of invisible maps whose image lies in p^k O.
            let in_j = |x: &[usize]| {
                x.iter()
                    .enumerate()
                    .all(|(t, &r)| r % p.pow(k.min(es[t / q])) == 0)
            };
            let j: Vec<_> = ns
                .iter()
                .enumerate()
                .filter(|(_, x)| in_j(x))
                .map(|(i, _)| i)
                .collect();
            let ar: Vec<_> = j.iter().copied().filter(|&i| i != 0).take(3).collect();
            for (i, n) in ns.iter().enumerate() {
                let (mut ring_center, mut group_center) = (true, true);
                for (h, x) in ns.iter().enumerate() {
                    let nx = product(n, x, &ms);
                    let xn = product(x, n, &ms);
                    let t = product(&us[i], &us[h], &ms);
                    let s = product(&us[h], &us[i], &ms);
                    let c = diff(&product(&product(&t, &inv[i], &ms), &inv[h], &ms), &id, &ms);
                    let ring = in_j(&diff(&nx, &xn, &ms));
                    let group = in_j(&c);
                    assert_eq!(ring, group);
                    assert_eq!(group, in_j(&diff(&t, &s, &ms)));
                    ring_center &= ring;
                    group_center &= group;
                    pairs += 1;
                    if in_j(x) {
                        assert!(in_j(&nx) && in_j(&xn));
                        assert!(in_j(&diff(
                            &product(&product(&us[i], &us[h], &ms), &inv[i], &ms),
                            &id,
                            &ms
                        )));
                        normal += 1;
                    }
                    if i % 13 == 0 && h % 7 == 0 {
                        for &s in &ar {
                            let u = sum(n, &ns[s], &ms);
                            let v = sum(x, &ns[s], &ms);
                            assert!(in_j(&diff(&product(&u, &v, &ms), &nx, &ms)));
                            let lift = product(&unit(&u, &ms), &unit(&v, &ms), &ms);
                            assert!(in_j(&diff(&lift, &t, &ms)));
                            shifted += 2;
                        }
                    }
                }
                assert_eq!(ring_center, group_center);
                classes += 1;
            }
        }
    }
    // A central element times an invisible map can leave the center.
    let ms = [16, 16];
    let center = [2, 0, 0, 2];
    let x = [0, 2, 0, 0];
    let d = [0, 0, 0, 2];
    assert_eq!(product(&center, &d, &ms), product(&d, &center, &ms));
    let c = product(&center, &x, &ms);
    let br = diff(&product(&c, &d, &ms), &product(&d, &c, &ms), &ms);
    assert_eq!(br, vec![0, 8, 0, 0]);
    eprintln!("{pairs} ideal tests of exact brackets; {classes} center decisions; {normal} normal-kernel conjugations; {shifted} representative shifts");
}

//! §7.327.1: ordered replay and elementary reverse-coefficient checks.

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

fn conjugate(t: &[usize], x: &[usize], ti: &[usize], ms: &[usize]) -> Vec<usize> {
    product(&product(t, x, ms), ti, ms)
}

#[test]
fn ordered_replay_and_reverse_entry() {
    let (mut replays, mut products, mut elementary, mut nonzero) = (0, 0, 0, 0);
    let (mut mixed_nonzero, mut wrong_order) = (0, 0);
    for (p, es) in [
        (2usize, &[2u32, 3][..]),
        (2, &[3, 3]),
        (2, &[4, 4]),
        (2, &[3, 4]),
        (2, &[1, 2, 3]),
        (3, &[2, 2]),
    ] {
        let q = es.len();
        let a = *es.iter().max().unwrap();
        let ms: Vec<_> = es.iter().map(|&b| p.pow(b)).collect();
        let rad: Vec<_> = es
            .iter()
            .flat_map(|&b| es.iter().map(move |&c| p.pow(b.min(c - 1))))
            .collect();
        let ns: Vec<Vec<usize>> = tuples(&rad)
            .into_iter()
            .map(|d| {
                d.iter()
                    .enumerate()
                    .map(|(t, d)| d * (ms[t / q] / rad[t]))
                    .collect()
            })
            .collect();
        let anchors: Vec<_> = ns
            .iter()
            .map(|n| (unit(n, &ms), inverse_near(n, &ms, a)))
            .collect();
        let id = identity(&ms);
        let zero = vec![0; q * q];
        // Deterministic stratified subset of unit pairs for the larger carriers.
        for (k, (n, (t, ti))) in ns.iter().zip(&anchors).enumerate() {
            let stride = ns.len().div_ceil(48);
            for (l, (x, (s, si))) in ns.iter().zip(&anchors).enumerate().step_by(stride) {
                let ring = diff(&product(n, x, &ms), &product(x, n, &ms), &ms);
                let group = product(&product(&product(t, s, &ms), ti, &ms), si, &ms);
                let c = diff(&group, &id, &ms);
                assert_eq!(product(&product(&c, s, &ms), t, &ms), ring);
                wrong_order += usize::from(product(&product(&c, t, &ms), s, &ms) != ring);
                let gx = conjugate(t, x, ti, &ms);
                assert_eq!(diff(&gx, x, &ms), product(&ring, ti, &ms));
                let y = &ns[(17 * k + 13 * l + 1) % ns.len()];
                assert_eq!(
                    conjugate(t, &product(x, y, &ms), ti, &ms),
                    product(&gx, &conjugate(t, y, ti, &ms), &ms)
                );
                replays += 1;
                products += 1;
            }
            for i in 0..q {
                for j in 0..q {
                    if i == j {
                        continue;
                    }
                    for c in 0..ms[i] {
                        if (c * ms[j]) % ms[i] != 0 {
                            continue;
                        }
                        let mut x = zero.clone();
                        x[i * q + j] = c;
                        let s = unit(&x, &ms);
                        let si = diff(&id, &x, &ms);
                        assert_eq!(product(&s, &si, &ms), id);
                        assert_eq!(product(&si, &s, &ms), id);
                        let xnx = product(&product(&x, n, &ms), &x, &ms);
                        let mut expected = zero.clone();
                        expected[i * q + j] = c * c * n[j * q + i] % ms[i];
                        assert_eq!(xnx, expected);
                        let ring = diff(&product(&x, n, &ms), &product(n, &x, &ms), &ms);
                        assert_eq!(
                            diff(&conjugate(&s, n, &si, &ms), n, &ms),
                            diff(&ring, &xnx, &ms)
                        );
                        elementary += 1;
                        nonzero += usize::from(xnx != zero);
                        mixed_nonzero += usize::from(ms[i] != ms[j] && xnx != zero);
                    }
                }
            }
        }
    }
    // The additive cyclic subgroup generated by the discrepancy need not
    // contain its ordered replay. The additive membership alone is insufficient.
    let c = [4, 8, 8, 12];
    let ms = [16, 16];
    let t = [1, 2, 0, 1];
    let s = [1, 0, 2, 1];
    let ti = [1, 14, 0, 1];
    let si = [1, 0, 14, 1];
    let id = identity(&ms);
    assert_eq!(
        diff(
            &product(&product(&product(&t, &s, &ms), &ti, &ms), &si, &ms),
            &id,
            &ms
        ),
        c
    );
    let ring = product(&product(&c, &s, &ms), &t, &ms);
    assert_eq!(ring, vec![4, 0, 0, 12]);
    assert!((0..16).all(|k| c.iter().map(|&x| (k * x) % 16).collect::<Vec<_>>() != ring));
    let ms = [32, 32];
    let ti = [1, 30, 0, 1];
    let si = [1, 0, 30, 1];
    let id = identity(&ms);
    let c = diff(
        &product(&product(&product(&t, &s, &ms), &ti, &ms), &si, &ms),
        &id,
        &ms,
    );
    let replay = product(&product(&c, &s, &ms), &t, &ms);
    assert_eq!(replay, vec![4, 0, 0, 28]);
    assert_ne!(replay, product(&product(&c, &t, &ms), &s, &ms));
    wrong_order += 1;
    assert!(mixed_nonzero > 0 && wrong_order > 0);
    println!("{replays} ordered replays; {products} conjugated products; {elementary} elementary corrections; {nonzero} nonzero ({mixed_nonzero} mixed-width); {wrong_order} wrong-order controls");
}

//! §7.327.3: exhaustive terminal ideal and adjoint group checks on small carriers.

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
        .map(|(k, (x, y))| (x + y) % ms[k / ms.len()])
        .collect()
}

fn scale(v: &[usize], k: usize, ms: &[usize]) -> Vec<usize> {
    v.iter()
        .enumerate()
        .map(|(i, x)| k * x % ms[i / ms.len()])
        .collect()
}

#[test]
fn terminal_ideal_has_square_zero_but_nontrivial_right_action() {
    let (mut candidates, mut terminal, mut ordered, mut right_nonzero, mut adjoints) =
        (0, 0, 0, 0, 0);
    for (p, es) in [
        (2usize, &[1u32, 1][..]),
        (2, &[2, 3]),
        (2, &[3, 3]),
        (2, &[1, 2, 3]),
        (3, &[2, 3]),
        (5, &[1, 2]),
    ] {
        let q = es.len();
        let ms: Vec<_> = es.iter().map(|&e| p.pow(e)).collect();
        let rad: Vec<_> = es
            .iter()
            .flat_map(|&a| es.iter().map(move |&b| p.pow(a.min(b - 1))))
            .collect();
        let ns: Vec<Vec<usize>> = tuples(&rad)
            .into_iter()
            .map(|ds| {
                ds.iter()
                    .enumerate()
                    .map(|(k, d)| d * (ms[k / q] / rad[k]))
                    .collect()
            })
            .collect();
        let zero = vec![0; q * q];
        let id = identity(&ms);
        let ts: Vec<_> = ns.iter().filter(|v| scale(v, p, &ms) == zero).collect();
        for v in &ns {
            let image_in_socle = v.iter().enumerate().all(|(k, x)| x % (ms[k / q] / p) == 0);
            let left_vanishes = ns.iter().all(|n| product(n, v, &ms) == zero);
            assert_eq!(image_in_socle, scale(v, p, &ms) == zero);
            assert_eq!(image_in_socle, left_vanishes);
            candidates += 1;
        }
        for &v in &ts {
            let uv = unit(v, &ms);
            let invert = diff(&id, v, &ms);
            assert_eq!(product(&uv, &invert, &ms), id);
            assert_eq!(product(&invert, &uv, &ms), id);
            let mut power = id.clone();
            for k in 1..=p {
                power = product(&power, &uv, &ms);
                assert_eq!(power, unit(&scale(v, k, &ms), &ms));
                if k < p && *v != zero {
                    assert_ne!(power, id);
                }
            }
            assert_eq!(power, id);
            for n in &ns {
                assert_eq!(product(n, v, &ms), zero);
                let vn = product(v, n, &ms);
                assert_eq!(scale(&vn, p, &ms), zero);
                right_nonzero += usize::from(vn != zero);
                ordered += 1;
            }
            for &w in &ts {
                assert_eq!(product(v, w, &ms), zero);
                assert_eq!(product(&uv, &unit(w, &ms), &ms), unit(&sum(v, w, &ms), &ms));
                adjoints += 1;
            }
            terminal += 1;
        }
    }
    let ms = [4, 8];
    let v = [2, 0, 0, 0];
    let n = [0, 1, 0, 0];
    assert_eq!(product(&n, &v, &ms), [0, 0, 0, 0]);
    assert_eq!(product(&v, &n, &ms), [0, 2, 0, 0]);
    assert!(right_nonzero > 0);
    println!("{candidates} invisible candidates; {terminal} terminal maps; {ordered} ordered terminal/ring pairs; {right_nonzero} nonzero right products; {adjoints} terminal adjoint products");
}

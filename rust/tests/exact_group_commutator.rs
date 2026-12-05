//! §7.324.1: replay exact commutators with independently inverted permutations.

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
fn inverse(u: &[usize], ms: &[usize], xs: &[Vec<usize>]) -> Vec<usize> {
    // Recover each inverse column from the unique pre-image of that coordinate generator.
    let q = ms.len();
    let cols: Vec<_> = (0..q)
        .map(|j| {
            let mut e = vec![0; q];
            e[j] = 1;
            let mut found = xs.iter().filter(|x| act(u, x, ms) == e);
            let col = found.next().unwrap();
            assert!(found.next().is_none());
            col
        })
        .collect();
    let v: Vec<_> = (0..q * q).map(|t| cols[t % q][t / q]).collect();
    let id = identity(ms);
    assert_eq!(product(u, &v, ms), id);
    assert_eq!(product(&v, u, ms), id);
    v
}
fn killed(x: &[usize], ms: &[usize], p: usize, k: u32) -> bool {
    x.iter().zip(ms).all(|(x, m)| p.pow(k) * x % m == 0)
}
fn zero(x: &[usize]) -> bool {
    x.iter().all(|&v| v == 0)
}

#[test]
fn group_bracket_replays_the_inverse_tail_and_leading_residue() {
    let (mut brackets, mut residue, mut stable, mut tail_diff) = (0, 0, 0, 0);
    for (p, es) in [
        (2usize, &[1u32, 2][..]),
        (2, &[2, 3]),
        (2, &[1, 2, 3]),
        (2, &[3, 3]),
        (2, &[4, 4]),
        (3, &[1, 2]),
        (3, &[2, 2]),
    ] {
        let a = *es.iter().max().unwrap();
        let q = es.len();
        let ms: Vec<_> = es.iter().map(|&e| p.pow(e)).collect();
        let xs = tuples(&ms);
        let id = identity(&ms);
        let free: Vec<_> = es
            .iter()
            .flat_map(|&e| es.iter().map(move |&f| p.pow(e.min(f - 1))))
            .collect();
        let states: Vec<_> = tuples(&free)
            .into_iter()
            .filter(|digits| a < 4 || digits.iter().all(|&d| d <= 1))
            .map(|digits| {
                let n: Vec<_> = digits
                    .iter()
                    .zip(&free)
                    .enumerate()
                    .map(|(t, (x, f))| x * (ms[t / q] / f))
                    .collect();
                let u = unit(&n, &ms);
                let v = inverse(&u, &ms, &xs);
                let level = (1..=a)
                    .take_while(|&k| {
                        xs.iter()
                            .filter(|x| killed(x, &ms, p, k))
                            .all(|x| zero(&act(&n, x, &ms)))
                    })
                    .last()
                    .expect("invisible");
                (n, u, v, level)
            })
            .collect();
        for (n, t, ti, i) in &states {
            for (m, s, si, j) in &states {
                let tail = product(ti, si, &ms);
                let d = diff(&product(n, m, &ms), &product(m, n, &ms), &ms);
                let exact = diff(&product(&product(t, s, &ms), &tail, &ms), &id, &ms);
                assert_eq!(exact, product(&d, &tail, &ms));
                assert_eq!(d, product(&exact, &product(s, t, &ms), &ms));
                brackets += 1;
                if exact != d {
                    tail_diff += 1;
                }
                let test = diff(&exact, &d, &ms);
                for x in &xs {
                    if killed(x, &ms, p, (i + j).min(a)) {
                        assert!(zero(&act(&exact, x, &ms)));
                    }
                    if killed(x, &ms, p, (i + j + 1).min(a)) {
                        assert!(zero(&act(&test, x, &ms)));
                        residue += 1;
                    }
                }
                // Membership in the right-stable maps with image in p^h O.
                for k in 0..=a {
                    let in_image_bound = |m: &[usize]| {
                        m.iter()
                            .enumerate()
                            .all(|(t, x)| x % p.pow(k.min(es[t / q])) == 0)
                    };
                    assert_eq!(in_image_bound(&exact), in_image_bound(&d));
                    stable += 1;
                }
            }
        }
    }
    assert!(tail_diff > 0);
    eprintln!("{brackets} bracket pairs; {residue} leading-residue witnesses; {stable} right-stable membership checks; {tail_diff} exact brackets differ from the ring bracket");
}

#[test]
fn additive_subgroup_alone_does_not_preserve_membership() {
    let ms = [16, 16];
    let xs = tuples(&ms);
    let n = [0, 2, 0, 0];
    let m = [0, 0, 2, 0];
    let t = unit(&n, &ms);
    let s = unit(&m, &ms);
    let tail = product(&inverse(&t, &ms, &xs), &inverse(&s, &ms, &xs), &ms);
    let d = diff(&product(&n, &m, &ms), &product(&m, &n, &ms), &ms);
    let exact = diff(
        &product(&product(&t, &s, &ms), &tail, &ms),
        &identity(&ms),
        &ms,
    );
    assert_eq!(d, vec![4, 0, 0, 12]);
    assert_eq!(exact, vec![4, 8, 8, 12]);
    for k in 0..16 {
        let multiple: Vec<_> = d.iter().map(|x| k * x % 16).collect();
        assert_ne!(exact, multiple);
    }
}

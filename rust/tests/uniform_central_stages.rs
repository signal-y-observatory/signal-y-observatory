//! §7.325.3: build the finite group and Lie center series independently.
type Mat = [usize; 9];

fn product(x: Mat, y: Mat, q: usize, m: usize) -> Mat {
    let mut r = [0; 9];
    for i in 0..q {
        for j in 0..q {
            r[i * q + j] = (0..q).map(|k| x[i * q + k] * y[k * q + j]).sum::<usize>() % m;
        }
    }
    r
}
fn delta(x: Mat, y: Mat, q: usize, m: usize) -> Mat {
    let mut r = [0; 9];
    for t in 0..q * q {
        r[t] = (x[t] + m - y[t]) % m;
    }
    r
}
fn id(q: usize) -> Mat {
    let mut r = [0; 9];
    for i in 0..q {
        r[i * q + i] = 1;
    }
    r
}
fn near(x: Mat, q: usize, m: usize) -> Mat {
    let mut r = x;
    for i in 0..q {
        r[i * q + i] = (r[i * q + i] + 1) % m;
    }
    r
}
fn undo(x: Mat, q: usize, m: usize, a: u32) -> Mat {
    let mut inv = [0; 9];
    for _ in 0..a {
        inv = delta(id(q), product(x, inv, q, m), q, m);
    }
    assert_eq!(product(near(x, q, m), inv, q, m), id(q));
    assert_eq!(product(inv, near(x, q, m), q, m), id(q));
    inv
}
fn index(x: Mat, q: usize, p: usize, radix: usize) -> usize {
    x[..q * q].iter().rev().fold(0, |i, c| i * radix + c / p)
}

#[test]
fn every_uniform_stage_matches_recursive_centers_and_its_codec() {
    let (mut probes, mut stages, mut receipts, mut nonzero) = (0, 0, 0, 0);
    for (p, q, a) in [
        (2usize, 1, 1u32),
        (2, 1, 5),
        (3, 1, 4),
        (2, 2, 2),
        (3, 2, 2),
        (2, 2, 3),
        (2, 2, 4),
        (2, 3, 2),
    ] {
        let m = p.pow(a);
        let base = m / p;
        let count = base.pow((q * q) as u32);
        let id = id(q);
        let states: Vec<_> = (0..count)
            .map(|mut i| {
                let mut x = [0; 9];
                for c in &mut x[..q * q] {
                    *c = (i % base) * p;
                    i /= base;
                }
                (x, near(x, q, m), undo(x, q, m, a))
            })
            .collect();
        let mut lie = vec![false; count];
        lie[0] = true;
        let mut group = lie.clone();
        assert_eq!(count == 1, a == 1);
        for k in 1..a {
            let width = p.pow(a - k);
            let mut lc = vec![false; count];
            let mut gc = vec![false; count];
            let mut coded = std::collections::BTreeSet::new();
            for (i, &(n, t, it)) in states.iter().enumerate() {
                let mut l = true;
                let mut g = true;
                for &(x, s, is) in &states {
                    probes += 1;
                    if l {
                        let bracket = delta(product(n, x, q, m), product(x, n, q, m), q, m);
                        l = lie[index(bracket, q, p, base)];
                    }
                    if g {
                        let comm = product(product(product(t, s, q, m), it, q, m), is, q, m);
                        let offset = delta(comm, id, q, m);
                        g = group[index(offset, q, p, base)];
                    }
                    if !l && !g {
                        break;
                    }
                }
                lc[i] = l;
                gc[i] = g;
                let s = n[0] % width;
                let shape = (0..q * q).all(|v| n[v] % width == if v / q == v % q { s } else { 0 });
                assert_eq!(l, g);
                assert_eq!(g, shape);
                if l {
                    assert_eq!(s % p, 0);
                    let mut reconstructed = [0; 9];
                    let mut hs = vec![];
                    for v in 0..q * q {
                        let t = n[v] / width;
                        hs.push(t);
                        reconstructed[v] = t * width + if v / q == v % q { s } else { 0 };
                    }
                    assert_eq!(reconstructed, n);
                    assert!(coded.insert((s / p, hs)));
                    receipts += 1;
                    if i != 0 {
                        nonzero += 1;
                    }
                }
            }
            assert_eq!(coded.len(), p.pow(a - 1 + k * ((q * q - 1) as u32)));
            lie = lc;
            group = gc;
            stages += 1;
        }
        assert!(lie.iter().all(|&v| v) && group.iter().all(|&v| v));
    }
    eprintln!("{stages} stages; {probes} paired commutator tests; {receipts} reversible codes; {nonzero} nonzero admissions");
}

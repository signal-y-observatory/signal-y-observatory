//! §7.327.2: arbitrary-depth filtration checks through finite replays.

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

fn add(a: &[usize], b: &[usize], ms: &[usize]) -> Vec<usize> {
    a.iter()
        .zip(b)
        .enumerate()
        .map(|(i, (x, y))| (x + y) % ms[i / ms.len()])
        .collect()
}

fn ring_bracket(a: &[usize], b: &[usize], ms: &[usize]) -> Vec<usize> {
    diff(&product(a, b, ms), &product(b, a, ms), ms)
}

// Check on each basis generator of the p^k-torsion subgroup, not merely
// on ambient coordinates reduced to a common modulus.
fn vanishes(a: &[usize], ms: &[usize], p: usize, k: u32, height: u32) -> bool {
    let q = ms.len();
    let pk = p.pow(k.min(height));
    a.iter().enumerate().all(|(t, v)| {
        let torsion_step = ms[t % q] / ms[t % q].min(pk);
        (v * torsion_step) % ms[t / q] == 0
    })
}

fn draw(state: &mut u64) -> usize {
    *state ^= *state << 13;
    *state ^= *state >> 7;
    *state ^= *state << 17;
    (*state >> 32) as usize
}

#[test]
fn nested_commutators_keep_the_weighted_leading_residue() {
    let (mut prefixes, mut updates, mut weighted, mut nonzero) = (0, 0, 0, 0);
    let mut sharp_at = [0; 8];
    let mut state = 0x659b_16fa_6448_d23cu64;
    for (p, es) in [
        (2usize, &[7u32, 7][..]),
        (2, &[4, 6, 7]),
        (3, &[5, 6]),
        (5, &[2, 4]),
    ] {
        let q = es.len();
        let a = *es.iter().max().unwrap();
        let ms: Vec<_> = es.iter().map(|&b| p.pow(b)).collect();
        let rad: Vec<_> = es
            .iter()
            .flat_map(|&b| es.iter().map(move |&c| p.pow(b.min(c - 1))))
            .collect();
        let inv_map = |state: &mut u64| {
            rad.iter()
                .enumerate()
                .map(|(t, r)| (draw(state) % r) * (ms[t / q] / r))
                .collect::<Vec<_>>()
        };
        let id = identity(&ms);
        for run in 0..512 {
            let factor = |state: &mut u64, k: u32| {
                let mut f = inv_map(state);
                for _ in 1..k {
                    f = product(&f, &inv_map(state), &ms);
                }
                assert!(vanishes(&f, &ms, p, k, a));
                f
            };
            let mut grade = if run % 2 == 0 {
                1
            } else {
                1 + (draw(&mut state) % 3) as u32
            };
            let mut lead = factor(&mut state, grade);
            let mut group = unit(&lead, &ms);
            let mut group_i = inverse_near(&lead, &ms, a);
            assert_eq!(diff(&group, &id, &ms), lead);
            prefixes += 1;
            for length in 2..=7 {
                let k = if run % 2 == 0 {
                    1
                } else {
                    1 + (draw(&mut state) % 3) as u32
                };
                let x = factor(&mut state, k);
                let s = unit(&x, &ms);
                let si = inverse_near(&x, &ms, a);
                let tail = product(&group_i, &si, &ms);
                let d = diff(&group, &id, &ms);
                let b = ring_bracket(&d, &x, &ms);
                let prior = diff(&d, &lead, &ms);
                let predicted = add(
                    &product(&b, &diff(&tail, &id, &ms), &ms),
                    &ring_bracket(&prior, &x, &ms),
                    &ms,
                );
                let next = product(&product(&group, &s, &ms), &tail, &ms);
                let next_i = product(&product(&s, &group, &ms), &product(&si, &group_i, &ms), &ms);
                assert_eq!(product(&next, &next_i, &ms), id);
                assert_eq!(product(&next_i, &next, &ms), id);
                lead = ring_bracket(&lead, &x, &ms);
                group = next;
                group_i = next_i;
                grade += k;
                let d = diff(&group, &id, &ms);
                let e = diff(&d, &lead, &ms);
                assert_eq!(e, predicted);
                assert!(vanishes(&d, &ms, p, grade, a));
                assert!(vanishes(&lead, &ms, p, grade, a));
                assert!(vanishes(&e, &ms, p, grade + 1, a));
                if e.iter().any(|&v| v != 0) {
                    nonzero += 1;
                }
                if !vanishes(&e, &ms, p, grade + 2, a) {
                    sharp_at[length] += 1;
                }
                if grade > length as u32 {
                    weighted += 1;
                }
                prefixes += 1;
                updates += 1;
            }
        }
    }
    assert!(sharp_at[2..=5].iter().all(|&n| n > 0));
    println!("{prefixes} prefixes through length 7; {updates} exact recurrence checks; {weighted} non-unit-weight cases; {nonzero} nonzero corrections; sharp counts by length 2..7: {:?}", &sharp_at[2..]);
}

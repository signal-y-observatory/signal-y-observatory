//! §7.329.1: exact row reduction, terminal kernel, and central image tests.
use std::collections::{HashMap, HashSet};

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
        .map(|t| usize::from(t / ms.len() == t % ms.len()) % ms[t / ms.len()])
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

fn invisible(p: usize, es: &[u32]) -> Vec<Vec<usize>> {
    let q = es.len();
    let ms: Vec<_> = es.iter().map(|&h| p.pow(h)).collect();
    let steps: Vec<_> = es
        .iter()
        .flat_map(|&a| es.iter().map(move |&b| p.pow((a + 1).saturating_sub(b))))
        .collect();
    let digits: Vec<_> = steps
        .iter()
        .enumerate()
        .map(|(i, d)| 1.max(ms[i / q] / d))
        .collect();
    tuples(&digits)
        .into_iter()
        .map(|xs| xs.iter().zip(&steps).map(|(x, s)| x * s).collect())
        .collect()
}

fn reduce(x: &[usize], ms: &[usize]) -> Vec<usize> {
    x.iter()
        .enumerate()
        .map(|(k, c)| c % ms[k / ms.len()])
        .collect()
}
fn add(x: &[usize], y: &[usize], ms: &[usize]) -> Vec<usize> {
    x.iter()
        .zip(y)
        .enumerate()
        .map(|(k, (a, b))| (a + b) % ms[k / ms.len()])
        .collect()
}
fn act(n: &[usize], x: &[usize], ms: &[usize]) -> Vec<usize> {
    let q = ms.len();
    (0..q)
        .map(|i| (0..q).map(|j| n[i * q + j] * x[j]).sum::<usize>() % ms[i])
        .collect()
}
type CenterPair = (Vec<Vec<bool>>, Vec<Vec<bool>>);
fn centers(ns: &[Vec<usize>], ms: &[usize], height: u32) -> CenterPair {
    let idx: HashMap<_, _> = ns
        .iter()
        .enumerate()
        .map(|(i, n)| (n.as_slice(), i))
        .collect();
    let id = identity(ms);
    let us: Vec<_> = ns.iter().map(|n| unit(n, ms)).collect();
    let ins: Vec<_> = ns.iter().map(|n| inverse_near(n, ms, height)).collect();
    let (mut lt, mut gt) = (Vec::new(), Vec::new());
    for (i, n) in ns.iter().enumerate() {
        let (mut la, mut ga) = (Vec::new(), Vec::new());
        for (j, x) in ns.iter().enumerate() {
            la.push(idx[diff(&product(n, x, ms), &product(x, n, ms), ms).as_slice()]);
            let c = diff(
                &product(
                    &product(&product(&us[i], &us[j], ms), &ins[i], ms),
                    &ins[j],
                    ms,
                ),
                &id,
                ms,
            );
            ga.push(idx[c.as_slice()]);
        }
        lt.push(la);
        gt.push(ga);
    }
    let z: Vec<_> = ns.iter().map(|n| n.iter().all(|&x| x == 0)).collect();
    let (mut l, mut g) = (vec![z.clone()], vec![z]);
    for k in 0..=height as usize {
        l.push(lt.iter().map(|r| r.iter().all(|&i| l[k][i])).collect());
        g.push(gt.iter().map(|r| r.iter().all(|&i| g[k][i])).collect());
    }
    (l, g)
}

#[test]
fn exact_reduction_has_terminal_kernel_but_not_always_full_central_image() {
    let (mut pairs, mut maps, mut kernels, mut actions, mut checks, mut proper) =
        (0, 0, 0, 0, 0, 0);
    for (p, es) in [
        (2usize, &[1u32, 1][..]),
        (2, &[2, 3]),
        (2, &[3, 3]),
        (2, &[1, 2, 3]),
        (3, &[2, 3]),
        (5, &[1, 2]),
    ] {
        let a = *es.iter().max().unwrap();
        let ls: Vec<_> = es.iter().map(|&e| e - 1).collect();
        let ms: Vec<_> = es.iter().map(|&e| p.pow(e)).collect();
        let rs: Vec<_> = ls.iter().map(|&e| p.pow(e)).collect();
        let ns = invisible(p, es);
        let low = invisible(p, &ls);
        let li: HashMap<_, _> = low
            .iter()
            .enumerate()
            .map(|(i, x)| (x.as_slice(), i))
            .collect();
        let red: Vec<_> = ns.iter().map(|n| reduce(n, &rs)).collect();
        assert_eq!(red.iter().collect::<HashSet<_>>(), low.iter().collect());
        let inputs = tuples(&ms);
        for (i, n) in ns.iter().enumerate() {
            let r = &red[i];
            let zero = r.iter().all(|&c| c == 0);
            assert_eq!(
                zero,
                n.iter()
                    .enumerate()
                    .all(|(j, c)| (p * c) % ms[j / ms.len()] == 0)
            );
            assert_eq!(
                reduce(&inverse_near(n, &ms, a), &rs),
                inverse_near(r, &rs, a)
            );
            for x in &inputs {
                let y: Vec<_> = x.iter().zip(&rs).map(|(x, m)| x % m).collect();
                let orig = act(n, x, &ms);
                let small: Vec<_> = orig.iter().zip(&rs).map(|(x, m)| x % m).collect();
                assert_eq!(small, act(r, &y, &rs));
                if zero {
                    assert!(orig.iter().zip(&ms).all(|(c, m)| (p * c) % m == 0));
                }
                actions += 1;
            }
            for (j, w) in ns.iter().enumerate() {
                let v = &red[j];
                assert_eq!(reduce(&add(n, w, &ms), &rs), add(r, v, &rs));
                assert_eq!(reduce(&product(n, w, &ms), &rs), product(r, v, &rs));
                assert_eq!(
                    reduce(&product(&unit(n, &ms), &unit(w, &ms), &ms), &rs),
                    product(&unit(r, &rs), &unit(v, &rs), &rs)
                );
                pairs += 1;
            }
            maps += 1;
            kernels += usize::from(zero);
        }
        let (l, g) = centers(&ns, &ms, a);
        let (rl, rg) = centers(&low, &rs, a);
        for k in 0..l.len() {
            for (old, new) in [(&l[k], &rl[k]), (&g[k], &rg[k])] {
                let im: HashSet<_> = red
                    .iter()
                    .zip(old)
                    .filter(|(_, in_layer)| **in_layer)
                    .map(|(r, _)| li[r.as_slice()])
                    .collect();
                assert!(im.iter().all(|&j| new[j]));
                checks += im.len();
                proper += usize::from(im.len() < new.iter().filter(|&&b| b).count());
            }
        }
    }
    assert!(proper > 0 && kernels > 0);
    println!("{maps} maps ({kernels} kernel); {pairs} operation pairs; {actions} point actions; {checks} central-image checks; {proper} proper-image layers");
}

#[test]
fn terminal_reduction_loses_one_digit_per_row_and_active_source() {
    let (mut profiles, mut maps, mut cells, mut sums) = (0usize, 0, 0, 0);
    for p in [2usize, 3, 5] {
        for q in 0..=3 {
            let max_height = if q == 3 { 2 } else { 3 };
            for heights in tuples(&vec![max_height; q]) {
                let es: Vec<_> = heights.iter().map(|h| (*h + 1) as u32).collect();
                // Keep the regression bounded: this uniform case alone has 5^9 maps.
                if p == 5 && q == 3 && es.iter().all(|&h| h == 2) {
                    continue;
                }
                let ls: Vec<_> = es.iter().map(|e| e - 1).collect();
                let original: Vec<_> = es.iter().map(|&h| p.pow(h)).collect();
                let reduced: Vec<_> = ls.iter().map(|&h| p.pow(h)).collect();
                let active: Vec<_> = es.iter().map(|&h| usize::from(h >= 2)).collect();
                let loss = q * active.iter().sum::<usize>();
                let kernel_size = p.pow(loss as u32);
                let ns = invisible(p, &es);
                let low = invisible(p, &ls);
                assert_eq!(ns.len(), low.len() * kernel_size);
                let mut fibers = HashMap::new();
                for n in &ns {
                    let r = reduce(n, &reduced);
                    let mut reconstructed = r.clone();
                    for i in 0..q {
                        for (j, &a) in active.iter().enumerate() {
                            let t = q * i + j;
                            let step = p.pow((es[i] + 1).saturating_sub(es[j]));
                            let k = n[t] / step;
                            assert_eq!(n[t], k * step);
                            let retained = (reduced[i] / step).max(1);
                            let high = k / retained;
                            assert!(high < p.pow(a as u32));
                            assert_eq!(r[t], step * (k % retained));
                            reconstructed[t] += reduced[i] * high;
                            cells += 1;
                        }
                    }
                    assert_eq!(*n, reconstructed);
                    *fibers.entry(r).or_insert(0usize) += 1;
                    maps += 1;
                }
                assert_eq!(fibers.len(), low.len());
                for r in &low {
                    assert_eq!(fibers[r], kernel_size);
                }
                let ds: Vec<_> = (0..q)
                    .flat_map(|_| active.iter().map(|&a| p.pow(a as u32)))
                    .collect();
                let digits = tuples(&ds);
                let kernel: HashSet<_> = ns
                    .iter()
                    .filter(|n| reduce(n, &reduced).iter().all(|&c| c == 0))
                    .cloned()
                    .collect();
                let packed: HashSet<_> = digits
                    .iter()
                    .map(|d| {
                        d.iter()
                            .enumerate()
                            .map(|(t, k)| reduced[t / q] * k)
                            .collect::<Vec<_>>()
                    })
                    .collect();
                assert_eq!(kernel, packed);
                for d in &digits {
                    let opposite: Vec<_> = d
                        .iter()
                        .enumerate()
                        .map(|(t, k)| (ds[t] - k) % ds[t])
                        .collect();
                    for other in [&digits[digits.len() - 1], &opposite] {
                        for t in 0..d.len() {
                            assert_eq!(
                                (reduced[t / q] * d[t] + reduced[t / q] * other[t])
                                    % original[t / q],
                                reduced[t / q] * ((d[t] + other[t]) % ds[t])
                            );
                            sums += 1;
                        }
                    }
                }
                profiles += 1;
            }
        }
    }
    println!("{profiles} height/base profiles; {maps} matrix round trips; {cells} coefficients; {sums} additive digit comparisons");
}

fn group_delta(n: &[usize], x: &[usize], ni: &[usize], xi: &[usize], ms: &[usize]) -> Vec<usize> {
    diff(
        &product(
            &product(&product(&unit(n, ms), &unit(x, ms), ms), ni, ms),
            xi,
            ms,
        ),
        &identity(ms),
        ms,
    )
}

#[test]
fn complete_lift_fiber_and_exact_commutator_variation() {
    let (mut fibers, mut lifts, mut tests, mut moving) = (0usize, 0, 0, 0);
    for (p, es) in [
        (2usize, &[1u32, 2, 3][..]),
        (2, &[2, 4]),
        (2, &[3, 3]),
        (3, &[1, 2]),
    ] {
        let ms: Vec<_> = es.iter().map(|&h| p.pow(h)).collect();
        let rs: Vec<_> = es.iter().map(|&h| p.pow(h - 1)).collect();
        let ns = invisible(p, es);
        let ds = invisible(p, &es.iter().map(|e| e - 1).collect::<Vec<_>>());
        let a = *es.iter().max().unwrap();
        let idx: HashMap<_, _> = ns.iter().enumerate().map(|(i, n)| (n.clone(), i)).collect();
        let zero = vec![0; ms.len() * ms.len()];
        let ks: Vec<_> = ns.iter().filter(|v| reduce(v, &rs) == zero).collect();
        let inverses: Vec<_> = ns.iter().map(|n| inverse_near(n, &ms, a)).collect();
        let (l, g) = centers(&ns, &ms, a);
        let mut classes: HashMap<Vec<_>, HashSet<_>> = HashMap::new();
        for n in &ns {
            classes.entry(reduce(n, &rs)).or_default().insert(n);
        }
        assert_eq!(classes.len(), ds.len());
        for r in ds {
            let actual = &classes[&r];
            // Ordered choice of section gives one shared origin for every correction.
            let n0 = *actual.iter().min().unwrap();
            let ni = &inverses[idx[n0]];
            let mut replayed = HashSet::new();
            for v in &ks {
                let n = add(n0, v, &ms);
                assert_eq!(v.as_slice(), diff(&n, n0, &ms));
                assert!(replayed.insert(&ns[idx[&n]]));
                assert_eq!(product(n0, v, &ms), zero);
                assert_eq!(unit(&n, &ms), product(&unit(n0, &ms), &unit(v, &ms), &ms));
                let iv = &inverses[idx[&n]];
                assert_eq!(*iv, product(&diff(&identity(&ms), v, &ms), ni, &ms));
                let (mut a_ok, mut g_ok, mut a_hom, mut g_hom) = (true, true, true, true);
                for (j, x) in ns.iter().enumerate() {
                    let xi = &inverses[j];
                    let vx = product(v, x, &ms);
                    let transported = product(&product(&vx, ni, &ms), xi, &ms);
                    let bracket0 = diff(&product(n0, x, &ms), &product(x, n0, &ms), &ms);
                    let group0 = group_delta(n0, x, ni, xi, &ms);
                    let lie_eq = add(&bracket0, &vx, &ms);
                    let group_eq = add(&group0, &transported, &ms);
                    assert_eq!(
                        lie_eq,
                        diff(&product(&n, x, &ms), &product(x, &n, &ms), &ms)
                    );
                    assert_eq!(group_eq, group_delta(&n, x, iv, xi, &ms));
                    a_ok &= l[1][idx[&lie_eq]];
                    g_ok &= l[1][idx[&group_eq]];
                    a_hom &= l[1][idx[&vx]];
                    g_hom &= l[1][idx[&transported]];
                    moving += usize::from(transported != zero);
                    tests += 1;
                }
                assert_eq!(a_ok, l[2][idx[&n]]);
                assert_eq!(g_ok, g[2][idx[&n]]);
                assert_eq!(a_hom, l[2][idx[*v]]);
                assert_eq!(g_hom, a_hom);
                lifts += 1;
            }
            assert_eq!(replayed, *actual);
            fibers += 1;
        }
    }
    assert!(moving > 0);
    println!("{fibers} reduced fibers; {lifts} unique lifts; {tests} commutator comparisons; {moving} nonzero group corrections");
}

#[test]
fn nonempty_central_fibers_translate_the_same_kernel() {
    let (mut classes, mut shared, mut blocked, mut one_sided, mut choices) = (0usize, 0, 0, 0, 0);
    for (p, es) in [
        (2usize, &[1u32, 1][..]),
        (2, &[2, 3]),
        (2, &[3, 3]),
        (2, &[1, 2, 3]),
        (2, &[2, 4]),
        (3, &[2, 3]),
        (5, &[1, 2]),
    ] {
        let ms: Vec<_> = es.iter().map(|&h| p.pow(h)).collect();
        let ls: Vec<_> = es.iter().map(|&h| h - 1).collect();
        let rs: Vec<_> = ls.iter().map(|&h| p.pow(h)).collect();
        let zero = vec![0; ms.len() * ms.len()];
        let ns = invisible(p, es);
        let low = invisible(p, &ls);
        let height = *es.iter().max().unwrap();
        let (l, g) = centers(&ns, &ms, height);
        let (ll, lg) = centers(&low, &rs, height);
        let rs_of: Vec<_> = ns.iter().map(|n| reduce(n, &rs)).collect();
        let kernel: HashSet<_> = ns
            .iter()
            .enumerate()
            .filter(|(j, _)| l[2][*j] && rs_of[*j] == zero)
            .map(|(_, n)| n.clone())
            .collect();
        let group_kernel: HashSet<_> = ns
            .iter()
            .enumerate()
            .filter(|(j, _)| g[2][*j] && rs_of[*j] == zero)
            .map(|(_, n)| n.clone())
            .collect();
        assert_eq!(kernel, group_kernel);
        let forward = l[2].iter().zip(&g[2]).all(|(a, g)| !a || *g);
        for (i, r) in low.iter().enumerate() {
            let pick = |side: &[bool]| -> HashSet<Vec<usize>> {
                ns.iter()
                    .enumerate()
                    .filter(|(j, _)| side[*j] && rs_of[*j] == *r)
                    .map(|(_, n)| n.clone())
                    .collect()
            };
            let additive = pick(&l[2]);
            let group = pick(&g[2]);
            for (fiber, lower_central) in [(&additive, ll[2][i]), (&group, lg[2][i])] {
                assert!(fiber.is_empty() || lower_central);
                for origin in fiber {
                    let translated: HashSet<_> =
                        kernel.iter().map(|k| add(origin, k, &ms)).collect();
                    assert_eq!(*fiber, translated);
                    let shifts: HashSet<_> = fiber.iter().map(|n| diff(n, origin, &ms)).collect();
                    assert_eq!(kernel, shifts);
                    choices += 1;
                }
            }
            if forward {
                assert!(additive.is_subset(&group));
                assert_eq!(group != additive, !group.is_empty() && additive.is_empty());
            }
            classes += 1;
            shared += usize::from(!additive.is_empty() && !group.is_empty());
            blocked += usize::from(ll[2][i] && lg[2][i] && additive.is_empty() && group.is_empty());
            one_sided += usize::from(additive.is_empty() != group.is_empty());
        }
    }
    // A separate uniform-height-four witness avoids all 4096^2 upper pairs.
    // All 16 lifts have the same nonzero double bracket against this fixed test.
    let ms = [16, 16];
    let rs = [8, 8];
    let base = [0, 2, 0, 0];
    let x = [2, 0, 0, 0];
    let low = invisible(2, &[3, 3]);
    let (ll, lg) = centers(&low, &rs, 3);
    let i = low.iter().position(|r| *r == base).unwrap();
    assert!(ll[2][i] && lg[2][i]);
    let xi = inverse_near(&x, &ms, 4);
    let mut all_lifts = 0;
    let bracket = |n: &[usize]| diff(&product(n, &x, &ms), &product(&x, n, &ms), &ms);
    for n in invisible(2, &[4, 4])
        .iter()
        .filter(|n| reduce(n, &rs) == base)
    {
        let c = group_delta(n, &x, &inverse_near(n, &ms, 4), &xi, &ms);
        assert_eq!(bracket(&bracket(n)), [0, 8, 0, 0]);
        let nested = group_delta(&c, &x, &inverse_near(&c, &ms, 4), &xi, &ms);
        assert_eq!(nested, [0, 8, 0, 0]);
        all_lifts += 1;
    }
    assert_eq!(all_lifts, 16);
    classes += 1;
    blocked += 1;
    assert!(shared > 0);
    println!("{classes} reduced classes; {shared} jointly liftable; {blocked} central below with neither lift; {one_sided} one-sided; {choices} section choices");
}

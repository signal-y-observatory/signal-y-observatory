//! §7.327.5: enumerate the exact torsion sequence on finite abelian carriers.
use std::collections::{BTreeMap, BTreeSet};

type Point = Vec<usize>;
type Set = BTreeSet<Point>;

fn sum(a: &[usize], b: &[usize], ms: &[usize]) -> Point {
    a.iter()
        .zip(b)
        .zip(ms)
        .map(|((x, y), m)| (x + y) % m)
        .collect()
}

fn scale(p: usize, a: &[usize], ms: &[usize]) -> Point {
    a.iter().zip(ms).map(|(x, m)| (p * x) % m).collect()
}

fn points(ms: &[usize]) -> impl Iterator<Item = Point> + '_ {
    (0..ms.iter().product()).map(|mut x| {
        ms.iter()
            .map(|m| {
                let q = x % m;
                x /= m;
                q
            })
            .collect()
    })
}

fn subgroup(ms: &[usize], gs: &[Point]) -> Set {
    let mut h: Set = [vec![0; ms.len()]].into();
    for g in gs {
        let mut x = g.clone();
        let cycle = h.clone();
        while x.iter().any(|&a| a != 0) {
            h.extend(cycle.iter().map(|h| sum(h, &x, ms)));
            x = sum(&x, g, ms);
        }
    }
    h
}

fn representative(x: &[usize], h: &Set, ms: &[usize]) -> Point {
    h.iter().map(|t| sum(x, t, ms)).min().unwrap()
}

#[test]
fn quotient_torsion_exact_sequence_and_obstructions() {
    let (mut eligible, mut quotients, mut blocked, mut addition, mut representatives) =
        (0, 0, 0, 0, 0);
    for (p, ms, gens) in [
        (2, vec![4], vec![vec![2]]),
        (2, vec![4, 8], vec![vec![2, 4]]),
        (2, vec![8, 16], vec![vec![2, 4], vec![4, 0]]),
        (2, vec![4, 8, 16], vec![vec![0, 2, 4], vec![2, 4, 0]]),
        (3, vec![9, 27], vec![vec![3, 3], vec![0, 9]]),
        (5, vec![5, 25], vec![vec![1, 5]]),
        (3, vec![3, 9], vec![]),
        (3, vec![3, 9], vec![vec![1, 0], vec![0, 1]]),
    ] {
        let a: Vec<_> = points(&ms).collect();
        let zero = vec![0; ms.len()];
        let l = subgroup(&ms, &gens);
        let pl: Set = l.iter().map(|x| scale(p, x, &ms)).collect();
        let pa: Set = a.iter().map(|x| scale(p, x, &ms)).collect();
        let codomain: Set = l
            .intersection(&pa)
            .map(|x| representative(x, &pl, &ms))
            .collect();
        let v: Vec<_> = a.iter().filter(|x| scale(p, x, &ms) == zero).collect();
        let image: Set = v.iter().map(|x| representative(x, &l, &ms)).collect();
        let vl: Set = v
            .iter()
            .copied()
            .filter(|x| l.contains(*x))
            .cloned()
            .collect();
        let left: Set = v.iter().map(|x| representative(x, &vl, &ms)).collect();
        assert_eq!(left.len(), image.len());
        let mut boundary = BTreeMap::new();
        for x in &a {
            let px = scale(p, x, &ms);
            if !l.contains(&px) {
                continue;
            }
            eligible += 1;
            let q = representative(x, &l, &ms);
            let d = representative(&px, &pl, &ms);
            if let Some(old) = boundary.insert(q.clone(), d.clone()) {
                assert_eq!(d, old);
                representatives += 1;
            }
            assert_eq!(d == zero, image.contains(&q));
            assert_eq!(d == zero, pl.contains(&px));
        }
        assert_eq!(boundary.values().cloned().collect::<Set>(), codomain);
        for (x, dx) in &boundary {
            for (y, dy) in &boundary {
                let xy = representative(&sum(x, y, &ms), &l, &ms);
                assert_eq!(boundary[&xy], representative(&sum(dx, dy, &ms), &pl, &ms));
                addition += 1;
            }
        }
        quotients += boundary.len();
        blocked += boundary.values().filter(|d| **d != zero).count();
        if ms == [4] {
            assert_eq!(boundary[&vec![1]], vec![2]);
            assert!(!image.contains(&vec![1]));
        }
    }
    assert!(blocked > 0);
    println!("{eligible} eligible representatives; {quotients} quotient classes; {blocked} blocked classes; {representatives} representative changes; {addition} boundary addition checks");
}

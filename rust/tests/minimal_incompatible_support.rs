//! §7.321.6: deletion witnesses, affine bounds, and supported scalar separators.

fn common(sets: &[u16], initial: u16, mask: usize) -> u16 {
    sets.iter()
        .enumerate()
        .filter(|(i, _)| mask & (1 << i) != 0)
        .fold(initial, |remaining, (_, &set)| remaining & set)
}

fn core(sets: &[u16], initial: u16) -> Option<usize> {
    let mut kept = (1 << sets.len()) - 1;
    if common(sets, initial, kept) != 0 {
        return None;
    }
    for i in 0..sets.len() {
        let trial = kept & !(1 << i);
        if common(sets, initial, trial) == 0 {
            kept = trial;
        }
    }
    Some(kept)
}

fn check_deletions(sets: &[u16], initial: u16, kept: usize) {
    assert_eq!(common(sets, initial, kept), 0);
    for removed in 0..sets.len() {
        if kept & (1 << removed) == 0 {
            continue;
        }
        let feasible = common(sets, initial, kept & !(1 << removed));
        assert_ne!(feasible, 0);
        let witness = 1 << feasible.trailing_zeros();
        assert_eq!(witness & sets[removed], 0);
        assert!(sets
            .iter()
            .enumerate()
            .all(|(i, &s)| { i == removed || kept & (1 << i) == 0 || s & witness != 0 }));
    }
}

#[test]
fn all_four_constraint_affine_lists_in_the_binary_plane() {
    // Every pair of distinct points in this plane is an affine line.
    let affine: Vec<u16> = (0..16)
        .filter(|mask: &u16| matches!(mask.count_ones(), 0 | 1 | 2 | 4))
        .collect();
    assert_eq!(affine.len(), 12);
    let (mut fails, mut tight) = (0, 0);
    for mut code in 0..affine.len().pow(4) {
        let sets: Vec<_> = (0..4)
            .map(|_| {
                let set = affine[code % affine.len()];
                code /= affine.len();
                set
            })
            .collect();
        if let Some(kept) = core(&sets, 15) {
            fails += 1;
            check_deletions(&sets, 15, kept);
            assert!(kept.count_ones() <= 3);
            tight += usize::from(kept.count_ones() == 3);
        }
    }
    assert!(tight > 0);
    eprintln!("20736 affine lists, {fails} inconsistent, {tight} tight deletion cores");
}

fn decode(p: usize, n: usize, mut code: usize) -> Vec<usize> {
    (0..n)
        .map(|_| {
            let digit = code % p;
            code /= p;
            digit
        })
        .collect()
}

#[test]
fn scalar_cores_admit_a_separator_with_exactly_their_support() {
    for (p, n, count) in [(2usize, 3, 4usize), (3, 2, 3)] {
        let (values, equations) = (p.pow(n as u32), p.pow((n + 1) as u32));
        let initial = (1 << values) - 1;
        let sources: Vec<_> = (0..values).map(|j| decode(p, n, j)).collect();
        let scalar: Vec<_> = (0..equations).map(|j| decode(p, n + 1, j)).collect();
        let exact_sets: Vec<u16> = scalar
            .iter()
            .map(|row| {
                sources
                    .iter()
                    .enumerate()
                    .filter(|(_, x)| {
                        row.iter().zip(*x).map(|(a, b)| a * b).sum::<usize>() % p == row[n]
                    })
                    .fold(0, |m, (i, _)| m | (1 << i))
            })
            .collect();
        let lambdas: Vec<_> = (0..p.pow(count as u32))
            .map(|j| decode(p, count, j))
            .collect();
        let total = equations.pow(count as u32);
        let mut rejected = 0;
        for mut code in 0..total {
            let ids: Vec<_> = (0..count)
                .map(|_| {
                    let id = code % equations;
                    code /= equations;
                    id
                })
                .collect();
            let sets: Vec<_> = ids.iter().map(|&id| exact_sets[id]).collect();
            if let Some(kept) = core(&sets, initial) {
                rejected += 1;
                check_deletions(&sets, initial, kept);
                assert!(kept.count_ones() as usize <= n + 1);
                let mut separators = 0;
                for lambda in &lambdas {
                    let support = lambda
                        .iter()
                        .enumerate()
                        .filter(|(_, v)| **v != 0)
                        .fold(0, |m, (i, _)| m | (1 << i));
                    if support & !kept != 0 {
                        continue;
                    }
                    let sum = |col: usize| {
                        lambda
                            .iter()
                            .zip(&ids)
                            .map(|(a, &id)| a * scalar[id][col])
                            .sum::<usize>()
                            % p
                    };
                    if (0..n).all(|j| sum(j) == 0) && sum(n) != 0 {
                        assert_eq!(support, kept);
                        separators += 1;
                    }
                }
                assert!(separators > 0);
            }
        }
        eprintln!("F{p}^{n}: {total} scalar lists, {rejected} inconsistent cores certified");
    }
}

#[test]
fn deletion_core_can_be_larger_than_another_conflict() {
    let sets = [0b0101, 0b1010, 0b0011, 0b0101, 0b0110];
    let chosen = core(&sets, 15).unwrap();
    assert_eq!(chosen, 0b11100);
    check_deletions(&sets, 15, chosen);
    check_deletions(&sets, 15, 0b00011);
}

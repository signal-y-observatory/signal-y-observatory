//! §7.321.3: exhaustive finite regressions for exact nested cosets and path lifts.

fn check_nested(
    n: usize,
    add: impl Fn(usize, usize) -> usize,
    diff: impl Fn(usize, usize) -> usize,
    subgroups: &[Vec<usize>],
    lower_labels: usize,
    upper_labels: usize,
    upper: impl Fn(usize) -> usize,
    project: impl Fn(usize) -> usize,
) -> (usize, usize, usize, usize) {
    let mut totals = (0, 0, 0, 0);
    for fine in subgroups {
        for coarse in subgroups {
            if !fine.iter().all(|k| coarse.contains(k)) {
                continue;
            }
            for a in 0..n {
                let old: Vec<_> = coarse.iter().map(|&k| add(a, k)).collect();
                for b in 0..n {
                    let new: Vec<_> = fine.iter().map(|&k| add(b, k)).collect();
                    let r = diff(b, a);
                    let compatible = coarse.contains(&r);
                    assert_eq!(add(a, r), b);
                    assert_eq!(new.iter().all(|x| old.contains(x)), compatible);
                    assert_eq!(new.iter().any(|x| old.contains(x)), compatible);
                    let discrepancy_class: Vec<_> = coarse.iter().map(|&k| add(r, k)).collect();
                    assert_eq!(discrepancy_class.contains(&0), compatible);
                    totals.0 += 1;
                    totals.1 += usize::from(!compatible);

                    for low in 0..lower_labels {
                        for high in 0..upper_labels {
                            let direct: Vec<_> = (0..n)
                                .filter(|&x| {
                                    fine.contains(&diff(x, b))
                                        && coarse.contains(&diff(x, a))
                                        && upper(x) == high
                                        && project(upper(x)) == low
                                })
                                .collect();
                            let mut exact: Vec<_> = new
                                .iter()
                                .copied()
                                .filter(|x| old.contains(x))
                                .filter(|&x| project(upper(x)) == low)
                                .filter(|&x| upper(x) == high)
                                .collect();
                            exact.sort_unstable();
                            assert_eq!(direct, exact);
                            if compatible {
                                let mut just_fine: Vec<_> = new
                                    .iter()
                                    .copied()
                                    .filter(|&x| upper(x) == high && project(upper(x)) == low)
                                    .collect();
                                just_fine.sort_unstable();
                                assert_eq!(exact, just_fine);
                            } else {
                                assert!(exact.is_empty());
                            }
                            let separate = new.iter().any(|&x| upper(x) == high)
                                && old.iter().any(|&x| project(upper(x)) == low);
                            totals.2 += 1;
                            totals.3 += usize::from(separate && exact.is_empty());
                        }
                    }
                }
            }
        }
    }
    totals
}

#[test]
fn all_nested_binary_3_space_cosets_and_projection_conditions() {
    let subgroups: Vec<Vec<usize>> = (1..256)
        .filter(|m| m & 1 == 1)
        .map(|m| (0..8).filter(|x| m & (1 << x) != 0).collect::<Vec<_>>())
        .filter(|s| s.iter().all(|a| s.iter().all(|b| s.contains(&(a ^ b)))))
        .collect();
    assert_eq!(subgroups.len(), 16);
    let (pairs, rejected, paths, false_joins) = check_nested(
        8,
        |a, b| a ^ b,
        |b, a| b ^ a,
        &subgroups,
        2,
        4,
        |x| x & 3,
        |y| y & 1,
    );
    assert!(rejected > 0 && false_joins > 0);
    eprintln!("F2^3: {pairs} coset pairs, {rejected} nonzero residues, {paths} paths, {false_joins} false independent joins");
}

#[test]
fn prime_power_cosets_and_projection_conditions() {
    let mut totals = (0, 0, 0, 0);
    for (p, e) in [(2usize, 2), (2, 3), (2, 4), (3, 2), (3, 3), (5, 2)] {
        let n = p.pow(e);
        let subgroups: Vec<_> = (0..=e)
            .map(|i| (0..n).step_by(p.pow(i)).collect())
            .collect();
        let upper = p.pow(2);
        let (pairs, rejected, paths, false_joins) = check_nested(
            n,
            |a, b| (a + b) % n,
            |b, a| (b + n - a) % n,
            &subgroups,
            p,
            upper,
            |x| x % upper,
            |y| y % p,
        );
        totals.0 += pairs;
        totals.1 += rejected;
        totals.2 += paths;
        totals.3 += false_joins;
    }
    let (pairs, rejected, paths, false_joins) = totals;
    assert!(rejected > 0 && false_joins > 0);
    eprintln!("Prime powers: {pairs} coset pairs, {rejected} nonzero residues, {paths} paths, {false_joins} false independent joins");
}

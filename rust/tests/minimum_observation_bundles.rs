//! §7.321.4: independent enumeration of faithful subsets and deletion witnesses.

fn agrees(rows: &[u8], displacement: u8) -> bool {
    rows.iter()
        .all(|r| (r & displacement).count_ones() % 2 == 0)
}

fn kernel(channels: &[&[u8]], mask: usize) -> u8 {
    (0..8).fold(0, |out, d| {
        let invisible = channels
            .iter()
            .enumerate()
            .all(|(i, rows)| mask & (1 << i) == 0 || agrees(rows, d));
        out | (u8::from(invisible) << d)
    })
}

fn subsets(mask: usize) -> impl Iterator<Item = usize> {
    std::iter::successors(Some(mask), move |&m| (m != 0).then(|| (m - 1) & mask))
}

#[test]
fn enumeration_matches_private_witness_criterion() {
    let channels: &[&[u8]] = &[&[0], &[1], &[2], &[3], &[4], &[5], &[6], &[7]];
    let kernels: Vec<_> = (0..256).map(|m| kernel(channels, m)).collect();
    let (mut checked, mut retaining, mut minimal) = (0, 0, 0);
    for full in 0..256 {
        for kept in subsets(full) {
            checked += 1;
            assert_eq!(kernels[full] & !kernels[kept], 0);
            for a in 0..8 {
                for b in 0..8 {
                    let same = channels.iter().enumerate().all(|(i, rows)| {
                        kept & (1 << i) == 0
                            || rows
                                .iter()
                                .all(|&r| ((r & a).count_ones() % 2) == ((r & b).count_ones() % 2))
                    });
                    assert_eq!(same, kernels[kept] & (1 << (a ^ b)) != 0);
                }
            }
            if kernels[kept] != kernels[full] {
                continue;
            }
            retaining += 1;
            let exhaustive = subsets(kept).all(|m| m == kept || kernels[m] != kernels[full]);
            let by_private = (0..channels.len())
                .filter(|&i| kept & (1 << i) != 0)
                .all(|i| {
                    let dropped = kept & !(1 << i);
                    let candidates = kernels[dropped] & !kernels[kept];
                    if candidates == 0 {
                        return false;
                    }
                    let d = candidates.trailing_zeros() as u8;
                    assert!(!agrees(channels[i], d));
                    assert!(channels
                        .iter()
                        .enumerate()
                        .all(|(j, rows)| { dropped & (1 << j) == 0 || agrees(rows, d) }));
                    true
                });
            assert_eq!(exhaustive, by_private);
            minimal += usize::from(exhaustive);
        }
    }
    assert_eq!(checked, 6561);
    assert!(retaining > minimal && minimal > 0);
    eprintln!("{checked} subset comparisons, {retaining} retaining, {minimal} inclusion-minimal");
}

#[test]
fn one_channel_bundle_is_smaller_but_the_split_bundle_is_cheaper() {
    let channels: &[&[u8]] = &[&[1, 2], &[1], &[2]];
    let target = kernel(channels, 0b111);
    let minimal: Vec<_> = subsets(0b111)
        .filter(|&j| {
            kernel(channels, j) == target
                && subsets(j).all(|k| k == j || kernel(channels, k) != target)
        })
        .collect();
    assert_eq!(minimal, vec![0b110, 0b001]);
    let cost = |j: usize| -> u32 {
        [5, 1, 1]
            .iter()
            .enumerate()
            .filter(|(i, _)| j & (1 << i) != 0)
            .map(|(_, &c)| c)
            .sum()
    };
    assert_eq!(
        minimal.iter().min_by_key(|&&j| j.count_ones()),
        Some(&0b001)
    );
    assert_eq!(minimal.iter().min_by_key(|&&j| cost(j)), Some(&0b110));
}

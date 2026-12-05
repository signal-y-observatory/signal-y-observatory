//! §7.321.5: compare labelled elimination against exhaustive scalar allocation.

#[derive(Debug)]
struct Pivot {
    coordinate: usize,
    row: Vec<usize>,
    coefficients: Vec<usize>,
}

fn reduce(p: usize, pivots: &[Pivot], row: &[usize], count: usize) -> (Vec<usize>, Vec<usize>) {
    let mut residual = row.to_vec();
    let mut coefficients = vec![0; count];
    for pivot in pivots {
        let factor = residual[pivot.coordinate];
        for (v, &a) in residual.iter_mut().zip(&pivot.row) {
            *v = (*v + p - factor * a % p) % p;
        }
        for (v, &a) in coefficients.iter_mut().zip(&pivot.coefficients) {
            *v = (*v + factor * a) % p;
        }
    }
    (residual, coefficients)
}

fn allocate(p: usize, rows: &[Vec<usize>]) -> (Vec<usize>, Vec<Pivot>) {
    let mut pivots = Vec::new();
    let mut selected = Vec::new();
    for (occurrence, original) in rows.iter().enumerate() {
        let (mut row, mut coefficients) = reduce(p, &pivots, original, rows.len());
        let Some(coordinate) = row.iter().position(|&v| v != 0) else {
            continue;
        };
        let inverse = (1..p).find(|&s| row[coordinate] * s % p == 1).unwrap();
        for v in &mut row {
            *v = *v * inverse % p;
        }
        for v in &mut coefficients {
            *v = (p - *v) * inverse % p;
        }
        coefficients[occurrence] = inverse;
        selected.push(occurrence);
        pivots.push(Pivot {
            coordinate,
            row,
            coefficients,
        });
    }
    (selected, pivots)
}

fn digit_vectors(p: usize, n: usize) -> Vec<Vec<usize>> {
    (0..p.pow(n as u32))
        .map(|mut code| {
            (0..n)
                .map(|_| {
                    let d = code % p;
                    code /= p;
                    d
                })
                .collect()
        })
        .collect()
}

fn common_kernel(p: usize, rows: &[Vec<usize>], mask: usize, values: &[Vec<usize>]) -> u16 {
    values
        .iter()
        .enumerate()
        .filter(|(_, x)| {
            rows.iter().enumerate().all(|(i, r)| {
                mask & (1 << i) == 0 || r.iter().zip(*x).map(|(a, b)| a * b).sum::<usize>() % p == 0
            })
        })
        .fold(0, |k, (i, _)| k | (1 << i))
}

#[test]
fn exhaustive_small_field_allocation_replays_labelled_combinations() {
    for (p, n, count) in [(2usize, 3, 4usize), (3, 2, 3)] {
        let vectors = digit_vectors(p, n);
        let sequences = vectors.len().pow(count as u32);
        for mut code in 0..sequences {
            let rows: Vec<_> = (0..count)
                .map(|_| {
                    let row = vectors[code % vectors.len()].clone();
                    code /= vectors.len();
                    row
                })
                .collect();
            let (selected, pivots) = allocate(p, &rows);
            let kept = selected.iter().fold(0, |m, i| m | (1 << i));
            let all = (1 << count) - 1;
            let kernel = common_kernel(p, &rows, all, &vectors);
            assert_eq!(common_kernel(p, &rows, kept, &vectors), kernel);
            let min = (0..=all)
                .filter(|&s| common_kernel(p, &rows, s, &vectors) == kernel)
                .map(|s| s.count_ones() as usize)
                .min()
                .unwrap();
            assert_eq!(selected.len(), min);
            for (original, row) in rows.iter().enumerate() {
                let (residual, coefficients) = reduce(p, &pivots, row, count);
                assert!(residual.iter().all(|&v| v == 0));
                for (i, &c) in coefficients.iter().enumerate() {
                    if kept & (1 << i) == 0 {
                        assert_eq!(c, 0, "unselected label in combination for row {original}");
                    }
                }
                for (j, &entry) in row.iter().enumerate() {
                    let replay = coefficients
                        .iter()
                        .zip(&rows)
                        .map(|(c, r)| c * r[j])
                        .sum::<usize>()
                        % p;
                    assert_eq!(replay, entry);
                }
            }
        }
        eprintln!("F{p}^{n}: {sequences} ordered row pools");
    }
}

#[test]
fn whole_blocks_keep_a_redundant_scalar_slot() {
    let rows = vec![vec![1, 0, 0], vec![0, 1, 0], vec![0, 1, 0], vec![0, 0, 1]];
    let values = digit_vectors(2, 3);
    let (selected, _) = allocate(2, &rows);
    assert_eq!(selected, vec![0, 1, 3]);
    assert_eq!(common_kernel(2, &rows, 0b1111, &values), 1);
    assert_ne!(common_kernel(2, &rows, 0b0011, &values), 1);
    assert_ne!(common_kernel(2, &rows, 0b1100, &values), 1);
}

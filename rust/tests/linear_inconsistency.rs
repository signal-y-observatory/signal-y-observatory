//! Compare maintained row certificates with exhaustive source enumeration.
fn digits(mut code: usize, p: usize, n: usize) -> Vec<usize> {
    (0..n)
        .map(|_| {
            let d = code % p;
            code /= p;
            d
        })
        .collect()
}

fn dot(a: &[usize], b: &[usize], p: usize) -> usize {
    a.iter().zip(b).map(|(x, y)| x * y).sum::<usize>() % p
}

// Small-field elimination on [M | b | I]. The identity block retains the row witness.
fn rejection_row(a: &[Vec<usize>], b: &[usize], p: usize) -> Option<Vec<usize>> {
    let m = a.len();
    let n = a[0].len();
    let mut rows: Vec<_> = a
        .iter()
        .zip(b)
        .enumerate()
        .map(|(i, (r, y))| {
            let mut result = r.clone();
            result.push(*y);
            result.extend((0..m).map(|j| usize::from(i == j)));
            result
        })
        .collect();
    let mut pivot = 0;
    for j in 0..n {
        let Some(r) = (pivot..m).find(|&r| rows[r][j] != 0) else {
            continue;
        };
        rows.swap(r, pivot);
        let inv = (1..p).find(|u| u * rows[pivot][j] % p == 1).unwrap();
        rows[pivot].iter_mut().for_each(|z| *z = *z * inv % p);
        for r in 0..m {
            if r == pivot {
                continue;
            }
            let factor = rows[r][j];
            for k in j..(n + 1 + m) {
                rows[r][k] = (rows[r][k] + p - factor * rows[pivot][k] % p) % p;
            }
        }
        pivot += 1;
    }
    rows.into_iter()
        .find(|r| r[..n].iter().all(|&v| v == 0) && r[n] != 0)
        .map(|r| r[n + 1..].to_vec())
}

#[test]
fn row_certificate_agrees_with_every_small_system() {
    let mut systems = 0;
    let mut rejected = 0;
    for (p, m, n) in [(2_usize, 3_usize, 3_usize), (3, 3, 2)] {
        let sources: Vec<_> = (0..p.pow(n as u32)).map(|x| digits(x, p, n)).collect();
        for code in 0..p.pow((m * n) as u32) {
            let matrix: Vec<_> = digits(code, p, m * n)
                .chunks(n)
                .map(|row| row.to_vec())
                .collect();
            let image: Vec<Vec<_>> = sources
                .iter()
                .map(|x| matrix.iter().map(|row| dot(row, x, p)).collect())
                .collect();
            for y in 0..p.pow(m as u32) {
                let b = digits(y, p, m);
                let certificate = rejection_row(&matrix, &b, p);
                assert_eq!(certificate.is_some(), !image.contains(&b));
                if let Some(ell) = certificate {
                    for j in 0..n {
                        let col: Vec<_> = matrix.iter().map(|r| r[j]).collect();
                        assert_eq!(dot(&ell, &col, p), 0);
                    }
                    assert_ne!(dot(&ell, &b, p), 0);
                    rejected += 1;
                }
                systems += 1;
            }
        }
    }
    let system = vec![vec![1, 0], vec![0, 1], vec![1, 1]];
    let target = [0, 0, 1];
    for i in 0..3 {
        for j in 0..3 {
            assert!(rejection_row(
                &[system[i].clone(), system[j].clone()],
                &[target[i], target[j]],
                2
            )
            .is_none());
        }
    }
    assert_eq!(rejection_row(&system, &target, 2), Some(vec![1, 1, 1]));
    eprintln!("{systems} field-linear systems, {rejected} verified separating rows");
}

#[test]
fn smith_failed_rows_match_enumerated_diagonal_images() {
    let mut targets = 0;
    for p in [2_usize, 3] {
        for depth in 1..=2 {
            let q = p.pow(depth);
            for v in 0..=depth {
                let divisor = p.pow(v);
                for a in 0..q {
                    for zero_row in 0..q {
                        let reachable = (0..q).any(|x| (divisor * x) % q == a && zero_row == 0);
                        assert_eq!(!reachable, a % divisor != 0 || zero_row != 0);
                        targets += 1;
                    }
                }
            }
        }
    }
    eprintln!("{targets} prime-power diagonal target checks");
}

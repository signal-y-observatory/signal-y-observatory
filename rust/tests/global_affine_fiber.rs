//! Finite oracle for the exact fibers and image-coset obstruction of §7.321.1.

fn digit(x: usize, j: u32, p: usize) -> usize {
    (x / p.pow(j)) % p
}

fn combine(x: usize, y: usize, p: usize, dim: u32, subtract: bool) -> usize {
    (0..dim)
        .map(|j| {
            let a = digit(x, j, p);
            let b = digit(y, j, p);
            let out = if subtract {
                (a + p - b) % p
            } else {
                (a + b) % p
            };
            out * p.pow(j)
        })
        .sum()
}

fn observe_row(row: usize, x: usize, p: usize, dim: u32) -> usize {
    (0..dim)
        .map(|j| digit(row, j, p) * digit(x, j, p))
        .sum::<usize>()
        % p
}

#[test]
fn exact_common_fibers_and_image_cosets() {
    let mut bundles = 0;
    let mut targets = 0;
    let mut impossible = 0;
    let mut anchored_checks = 0;
    let mut class_comparisons = 0;
    for (p, dim, m) in [(2_usize, 3_u32, 3_u32), (3, 2, 2)] {
        let sources = p.pow(dim);
        let observations = p.pow(m);
        for mut code in 0..sources.pow(m) {
            let rows: Vec<_> = (0..m)
                .map(|_| {
                    let r = code % sources;
                    code /= sources;
                    r
                })
                .collect();
            let mut fibers = vec![Vec::new(); observations];
            for x in 0..sources {
                let y = rows
                    .iter()
                    .enumerate()
                    .map(|(i, &row)| observe_row(row, x, p, dim) * p.pow(i as u32))
                    .sum::<usize>();
                fibers[y].push(x);
            }
            let kernel: Vec<_> = (0..sources)
                .filter(|&x| rows.iter().all(|&row| observe_row(row, x, p, dim) == 0))
                .collect();
            assert_eq!(fibers[0], kernel);
            let image: Vec<_> = (0..observations)
                .filter(|&y| !fibers[y].is_empty())
                .collect();
            let class = |y| {
                image
                    .iter()
                    .map(|&v| combine(y, v, p, m, false))
                    .min()
                    .unwrap()
            };
            for y in 0..observations {
                let fiber = &fibers[y];
                assert_eq!(fiber.is_empty(), class(y) != class(0));
                if fiber.is_empty() {
                    impossible += 1;
                } else {
                    assert_eq!(fiber.len() == 1, kernel == [0]);
                }
                for &anchor in fiber {
                    let mut restored: Vec<_> = kernel
                        .iter()
                        .map(|&k| combine(anchor, k, p, dim, false))
                        .collect();
                    restored.sort_unstable();
                    assert_eq!(restored, *fiber);
                    let mut corrections: Vec<_> = fiber
                        .iter()
                        .map(|&x| combine(x, anchor, p, dim, true))
                        .collect();
                    corrections.sort_unstable();
                    assert_eq!(corrections, kernel);
                    anchored_checks += 1;
                }
                for z in 0..observations {
                    let difference = combine(y, z, p, m, true);
                    assert_eq!(class(y) == class(z), image.contains(&difference));
                    class_comparisons += 1;
                }
                targets += 1;
            }
            bundles += 1;
        }
    }
    assert!(impossible > 0 && targets > impossible);
    eprintln!("{bundles} bundles, {targets} targets ({impossible} impossible), {anchored_checks} anchor checks, {class_comparisons} coset comparisons");
}

//! §7.322.4: coordinate height against direct enumeration of images.
use std::collections::BTreeSet;

fn points(ms: &[usize]) -> Vec<Vec<usize>> {
    (0..ms.iter().product())
        .map(|mut code| {
            ms.iter()
                .map(|m| {
                    let d = code % m;
                    code /= m;
                    d
                })
                .collect()
        })
        .collect()
}

fn image(x: &[usize], amt: usize, ms: &[usize]) -> Vec<usize> {
    x.iter().zip(ms).map(|(a, m)| a * amt % m).collect()
}

#[test]
fn height_equals_the_coordinate_support_rule() {
    let mut memberships = 0;
    for (p, ms, es) in [
        (2usize, &[2, 4, 8][..], &[0, 1, 2][..]),
        (3, &[3, 9], &[0, 1]),
        (5, &[5, 25], &[0, 1]),
    ] {
        let vals = points(ms);
        let terminal = points(&vec![p; ms.len()]);
        let mut prev: BTreeSet<_> = vals.iter().cloned().collect();
        for h in 0..=ms.len() + 1 {
            let power = p.pow(h as u32);
            let img: BTreeSet<_> = vals.iter().map(|x| image(x, power, ms)).collect();
            let flag: BTreeSet<_> = img
                .iter()
                .filter(|x| image(x, p, ms).iter().all(|&v| v == 0))
                .cloned()
                .collect();
            let from_digits: BTreeSet<Vec<_>> = terminal
                .iter()
                .filter(|d| d.iter().zip(es).all(|(&x, &e)| e >= h || x == 0))
                .map(|d| d.iter().zip(ms).map(|(v, m)| v * (m / p)).collect())
                .collect();
            assert_eq!(flag, from_digits);
            assert!(flag.is_subset(&prev));
            memberships += vals.len();
            for x in &vals {
                assert_eq!(
                    flag.contains(x),
                    img.contains(x) && image(x, p, ms).iter().all(|&v| v == 0)
                );
            }
            prev = flag;
        }
    }
    eprintln!("{memberships} height-membership comparisons");
}

#[test]
fn every_endomorphism_preserves_height_and_automorphisms_reflect_it() {
    let (mut maps, mut autos) = (0, 0);
    for (p, ms) in [
        (2usize, &[2, 4][..]),
        (2, &[4, 8]),
        (2, &[2, 4, 8]),
        (3, &[3, 9]),
    ] {
        let vals = points(ms);
        let candidates: Vec<Vec<_>> = ms
            .iter()
            .map(|&m| {
                vals.iter()
                    .filter(|x| image(x, m, ms).iter().all(|&a| a == 0))
                    .collect()
            })
            .collect();
        let levels: Vec<BTreeSet<_>> = (0..=ms.len() + 1)
            .map(|h| {
                vals.iter()
                    .map(|x| image(x, p.pow(h as u32), ms))
                    .filter(|x| image(x, p, ms).iter().all(|&v| v == 0))
                    .collect()
            })
            .collect();
        for mut code in 0..candidates.iter().map(Vec::len).product() {
            maps += 1;
            let cols: Vec<_> = candidates
                .iter()
                .map(|cs| {
                    let col = cs[code % cs.len()];
                    code /= cs.len();
                    col
                })
                .collect();
            let f = |x: &[usize]| -> Vec<_> {
                (0..ms.len())
                    .map(|j| x.iter().zip(&cols).map(|(v, c)| v * c[j]).sum::<usize>() % ms[j])
                    .collect()
            };
            let inv = vals.iter().map(|x| f(x)).collect::<BTreeSet<_>>().len() == vals.len();
            autos += usize::from(inv);
            for level in &levels {
                let z: BTreeSet<_> = level.iter().map(|x| f(x)).collect();
                assert!(z.is_subset(level));
                if inv {
                    assert_eq!(z, *level);
                }
            }
        }
    }
    eprintln!("{maps} endomorphisms, {autos} automorphisms");
}

#[test]
fn swapping_terminal_generators_of_unequal_depth_fails() {
    let (shallow, deep) = (vec![1, 0], vec![0, 2]);
    let ms = [2, 4];
    let double: BTreeSet<_> = points(&ms).iter().map(|x| image(x, 2, &ms)).collect();
    assert!(double.contains(&deep));
    assert!(!double.contains(&shallow));
}

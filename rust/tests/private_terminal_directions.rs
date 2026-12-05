//! §7.322.3: exhaustive faithful families of subgroup kernels on small carriers.
use std::collections::BTreeSet;

struct Group {
    moduli: Vec<usize>,
    size: usize,
}

impl Group {
    fn new(moduli: &[usize]) -> Self {
        Self {
            moduli: moduli.to_vec(),
            size: moduli.iter().product(),
        }
    }

    fn add(&self, mut x: usize, mut y: usize) -> usize {
        let (mut z, mut step) = (0, 1);
        for &m in &self.moduli {
            z += ((x % m + y % m) % m) * step;
            x /= m;
            y /= m;
            step *= m;
        }
        z
    }

    fn all(&self) -> u32 {
        (1 << self.size) - 1
    }

    fn elements(&self, set: u32) -> impl Iterator<Item = usize> {
        (0..self.size).filter(move |&x| set & (1 << x) != 0)
    }

    fn scale(&self, p: usize, x: usize) -> usize {
        (0..p).fold(0, |r, _| self.add(r, x))
    }

    fn subgroups(&self) -> Vec<u32> {
        let mut all = vec![1];
        let mut seen = BTreeSet::from([1]);
        let mut i = 0;
        while i < all.len() {
            let group = all[i];
            for g in 1..self.size {
                if group & (1 << g) != 0 {
                    continue;
                }
                let (mut next, mut h) = (0, 0);
                loop {
                    for x in self.elements(group) {
                        next |= 1 << self.add(x, h);
                    }
                    h = self.add(h, g);
                    if h == 0 {
                        break;
                    }
                }
                if seen.insert(next) {
                    all.push(next);
                }
            }
            i += 1;
        }
        all
    }
}

#[test]
fn private_terminal_spaces_have_an_injective_sum() {
    let (mut examined, mut faithful, mut minimal, mut all_witnesses) = (0, 0, 0, 0);
    for (p, ms, lanes) in [
        (2usize, &[4, 2][..], 4usize),
        (2, &[4, 4], 4),
        (2, &[2, 2, 2], 4),
        (2, &[2, 2, 2], 3),
        (2, &[4, 4], 2),
        (3, &[3, 3], 4),
        (3, &[9, 3], 3),
    ] {
        let g = Group::new(ms);
        let sub = g.subgroups();
        let socle: u32 = g
            .elements(g.all())
            .filter(|&x| g.scale(p, x) == 0)
            .fold(0, |m, x| m | (1 << x));
        assert_eq!(socle.count_ones() as usize, p.pow(ms.len() as u32));
        for mut code in 0..sub.len().pow(lanes as u32) {
            examined += 1;
            let hs: Vec<_> = (0..lanes)
                .map(|_| {
                    let h = sub[code % sub.len()];
                    code /= sub.len();
                    h
                })
                .collect();
            if hs.iter().fold(g.all(), |m, h| m & h) != 1 {
                continue;
            }
            faithful += 1;
            let (mut sum, mut count, mut necessary) = (1, 1, 0);
            for (i, &h) in hs.iter().enumerate() {
                let private = hs
                    .iter()
                    .enumerate()
                    .filter(|(j, _)| *j != i)
                    .fold(g.all(), |m, (_, h)| m & h);
                let w = private & socle;
                assert_eq!(private == 1, w == 1);
                assert_eq!(w & h, 1);
                necessary += usize::from(w != 1);
                for x in g.elements(private & !1) {
                    all_witnesses += 1;
                    let mut y = x;
                    loop {
                        let next = g.scale(p, y);
                        if next == 0 {
                            break;
                        }
                        y = next;
                    }
                    assert_ne!(w & (1 << y), 0);
                    assert_eq!(h & (1 << y), 0);
                }
                let mut next = 0;
                for x in g.elements(sum) {
                    for y in g.elements(w) {
                        let z = 1 << g.add(x, y);
                        assert_eq!(next & z, 0);
                        next |= z;
                    }
                }
                count *= w.count_ones();
                sum = next;
                assert_eq!(sum.count_ones(), count);
                assert_eq!(sum & !socle, 0);
            }
            assert!(necessary <= ms.len());
            minimal += usize::from(necessary == lanes);
        }
    }
    assert!(faithful > 0 && all_witnesses > 0 && minimal > 0);
    eprintln!("{examined} ordered bundles; {faithful} faithful, {minimal} minimal in these sizes; {all_witnesses} nonzero private witnesses");
}

#[test]
fn quotient_first_when_the_common_kernel_is_nontrivial() {
    let g = Group::new(&[4]);
    let even = 0b0101;
    let all = g.all();
    let terminal = even;
    assert_eq!(even & all, even);
    assert_ne!(all & !even, 0);
    assert_eq!(terminal & !even, 0);
    // In the quotient Z/4 / {0,2}, the odd class is nonzero and killed by 2.
    assert_ne!(1 % 2, 0);
    assert_eq!(g.scale(2, 1) % 2, 0);
}

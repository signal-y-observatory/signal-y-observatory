use std::collections::{BTreeMap, BTreeSet};

/// Exact subset residue codec. The dictionary retains the originating carrier.
/// u128 is sufficient for 3^41, the first ternary power exceeding u64::MAX.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ResidueCodec {
    width: u32,
    modulus: u128,
    dictionary: BTreeMap<u64, u64>,
}

pub fn bounded_minimum(n: u64) -> u32 {
    let mut k = 0;
    let mut m = 1u128;
    while m <= u128::from(n) {
        m *= 3;
        k += 1;
    }
    k
}

fn residue(a: u64, m: u128) -> u64 {
    (u128::from(a) % m) as u64
}

impl ResidueCodec {
    pub fn new(carrier: impl IntoIterator<Item = u64>) -> Self {
        let exact: BTreeSet<_> = carrier.into_iter().collect();
        let mut modulus = 1u128;
        let mut width = 0;
        loop {
            let dictionary: BTreeMap<_, _> =
                exact.iter().map(|&a| (residue(a, modulus), a)).collect();
            if dictionary.len() == exact.len() {
                return Self { width, modulus, dictionary };
            }
            modulus *= 3;
            width += 1;
        }
    }

    pub fn width(&self) -> u32 { self.width }
    pub fn modulus(&self) -> u128 { self.modulus }

    pub fn encode(&self, origin: u64) -> Option<u64> {
        let r = residue(origin, self.modulus);
        (self.dictionary.get(&r) == Some(&origin)).then_some(r)
    }

    pub fn decode(&self, r: u64) -> Option<u64> {
        self.dictionary.get(&r).copied()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn separates(s: &[u64], k: u32) -> bool {
        let m = 3u128.pow(k);
        s.iter().map(|&a| residue(a, m)).collect::<BTreeSet<_>>().len()
            == s.iter().copied().collect::<BTreeSet<_>>().len()
    }

    #[test]
    fn exhaustive_subsets_minimal_and_roundtrip() {
        for mask in 0u32..(1 << 12) {
            let s: Vec<u64> = (0..12).filter(|i| mask & (1 << i) != 0).collect();
            let c = ResidueCodec::new(s.iter().copied());
            assert!(separates(&s, c.width()));
            for k in 0..c.width() { assert!(!separates(&s, k)); }
            for a in 0..12 {
                let expected = s.contains(&a);
                assert_eq!(c.encode(a).is_some(), expected);
                if expected {
                    assert_eq!(c.decode(c.encode(a).unwrap()), Some(a));
                }
            }
            for r in 0..c.modulus() as u64 {
                let expected = s.iter().copied().find(|&a| residue(a,c.modulus()) == r);
                assert_eq!(c.decode(r), expected);
            }
            assert_eq!(c.decode(c.modulus() as u64), None);
        }
    }

    #[test]
    fn bounded_threshold_and_nested_projection() {
        for n in 0..1000 {
            let k = bounded_minimum(n);
            assert!(3u128.pow(k) > u128::from(n));
            if k > 0 { assert!(3u128.pow(k-1) <= u128::from(n)); }
            for j in 0..=k {
                assert_eq!(residue(residue(n,3u128.pow(k)),3u128.pow(j)),residue(n,3u128.pow(j)));
            }
        }
        assert_eq!(bounded_minimum(u64::MAX),41);
    }

    #[test]
    fn edge_cases_and_membership_guard() {
        let c = ResidueCodec::new([1,11,11]);
        assert_eq!(c.width(),1);
        assert_eq!(c.decode(2),Some(11));
        assert_eq!(c.encode(2),None);
        assert_eq!(c.decode(0),None);
        let c = ResidueCodec::new([0,3u64.pow(40),u64::MAX]);
        assert_eq!(c.width(),41);
        for a in [0,3u64.pow(40),u64::MAX] {
            assert_eq!(c.decode(c.encode(a).unwrap()),Some(a));
        }
        assert_eq!(ResidueCodec::new([]).decode(0),None);
        assert_eq!(ResidueCodec::new([0]).decode(0),Some(0));
        assert_eq!(ResidueCodec::new([u64::MAX]).decode(0),Some(u64::MAX));
    }
}
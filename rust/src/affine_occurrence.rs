pub type Occurrence = Vec<i64>;
pub type Carrier = Vec<Occurrence>;
pub type Replacement = (Carrier, Carrier);

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Shape {
    Empty,
    Anchored(i64, Vec<i128>),
}

pub fn encode(o: &[i64]) -> Shape {
    match o.first() {
        None => Shape::Empty,
        Some(&a) => Shape::Anchored(a, o.windows(2)
            .map(|p| i128::from(p[1])-i128::from(p[0])).collect()),
    }
}

pub fn decode(s: &Shape) -> Option<Occurrence> {
    match s {
        Shape::Empty => Some(vec![]),
        Shape::Anchored(a, ds) => {
            let mut x = *a;
            let mut o = vec![x];
            for &d in ds {
                x = i64::try_from(i128::from(x).checked_add(d)?).ok()?;
                o.push(x);
            }
            Some(o)
        }
    }
}

pub fn multiplicity(h: &Carrier, o: &Occurrence) -> usize {
    h.iter().filter(|x| *x == o).count()
}

pub fn arity_count(h: &Carrier, k: usize) -> usize {
    h.iter().filter(|x| x.len() == k).count()
}

pub fn consume(h: &Carrier, p: &Carrier) -> Option<Carrier> {
    let mut r = h.clone();
    for o in p {
        let i = r.iter().position(|x| x == o)?;
        r.remove(i);
    }
    Some(r)
}

pub fn replace(h: &Carrier, p: &Carrier, q: &Carrier) -> Option<Carrier> {
    let mut r = consume(h,p)?;
    r.extend(q.iter().cloned());
    Some(r)
}

pub fn replay(h: &Carrier, ds: &[Replacement]) -> Option<Carrier> {
    let mut r = h.clone();
    for (p,q) in ds { r = replace(&r,p,q)?; }
    Some(r)
}

pub fn project(h: &Carrier) -> Carrier {
    h.iter().map(|o| o.iter().map(|a| a.rem_euclid(3)).collect()).collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    fn carriers(alphabet: &[Occurrence], max: usize) -> Vec<Carrier> {
        let mut all = vec![vec![]];
        let mut layer: Vec<Carrier> = vec![vec![]];
        for _ in 0..max {
            layer = layer.iter().flat_map(|h| alphabet.iter().map(move |o| {
                let mut x=h.clone(); x.push(o.clone()); x
            })).collect();
            all.extend(layer.iter().cloned());
        }
        all
    }
    #[test]
    fn exhaustive_admission_and_balance() {
        let alphabet=vec![vec![],vec![0],vec![0,1],vec![3,4],vec![0,1,2]];
        let hs=carriers(&alphabet,3);
        let ps=carriers(&alphabet,2);
        for h in &hs {
            assert_eq!(h.iter().map(|o| decode(&encode(o)).unwrap()).collect::<Carrier>(),*h);
            let ph=project(h);
            for k in 0..=3 { assert_eq!(arity_count(h,k),arity_count(&ph,k)); }
            for p in &ps {
                let admitted=alphabet.iter().all(|o| multiplicity(p,o)<=multiplicity(h,o));
                assert_eq!(consume(h,p).is_some(),admitted);
                for q in &ps {
                    let z=replace(h,p,q);
                    assert_eq!(z.is_some(),admitted);
                    if let Some(z)=z {
                        for o in &alphabet {
                            assert_eq!(multiplicity(&z,o)+multiplicity(p,o),multiplicity(h,o)+multiplicity(q,o));
                        }
                        for k in 0..=3 {
                            assert_eq!(arity_count(&z,k)+arity_count(p,k),arity_count(h,k)+arity_count(q,k));
                        }
                    }
                }
            }
        }
    }
    #[test]
    fn ordered_replay_and_machine_boundary() {
        let o=vec![0,1]; let b=vec![3,4];
        assert_eq!(consume(&vec![o.clone(),b.clone(),o.clone()],&vec![o.clone()]),Some(vec![b,o.clone()]));
        assert_eq!(replay(&vec![],&[(vec![o.clone()],vec![]),(vec![],vec![o])]),None);
        for a in [i64::MIN,-1,0,1,i64::MAX] {
            for b in [i64::MIN,-1,0,1,i64::MAX] {
                for c in [i64::MIN,-1,0,1,i64::MAX] {
                    let o=vec![a,b,c];
                    assert_eq!(decode(&encode(&o)),Some(o));
                }
            }
        }
        assert_eq!(decode(&Shape::Anchored(i64::MAX,vec![1])),None);
        assert_eq!(decode(&Shape::Anchored(i64::MIN,vec![-1])),None);
        assert_eq!(decode(&Shape::Anchored(1,vec![i128::MAX])),None);
        for r in -3..=3 {
            let mut h=vec![vec![0,r]];
            for j in 0..20 {
                let a=j*r;
                h=replace(&h,&vec![vec![a,a+r]],&vec![vec![a,a+r],vec![a+r,a+2*r]]).unwrap();
                assert_eq!(arity_count(&h,2),(j+2) as usize);
            }
        }
    }
}
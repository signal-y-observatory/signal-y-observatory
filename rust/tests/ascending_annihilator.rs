//! Bounded finite reference checker for the Signal Y invisible-endomorphism carrier.
//! Row i is reduced modulo p^a_i. Column j annihilates the order-p generator.
type Mat = [u32; 9];
const ZERO: Mat = [0; 9];
#[derive(Clone)]
struct Space { n: usize, p: u32, exp: Vec<u32>, modulus: Vec<u32>, step: Mat, count: usize }
impl Space {
    fn new(p: u32, exp: &[u32]) -> Option<Self> {
        Self::with_cap(p, exp, 4096)
    }
    fn with_cap(p: u32, exp: &[u32], cap: usize) -> Option<Self> {
        if ![2,3,5].contains(&p) || exp.is_empty() || exp.len()>3 ||
            exp.iter().any(|a| !(1..=7).contains(a)) { return None; }
        let n=exp.len();
        let modulus:Vec<_>=exp.iter().map(|a| p.pow(*a)).collect();
        let mut step=[1;9];
        let mut count=1usize;
        for i in 0..n { for j in 0..n {
            step[i*n+j]=p.pow((exp[i]+1).saturating_sub(exp[j]));
            count=count.checked_mul((modulus[i]/step[i*n+j]) as usize)?;
        }}
        (count<=cap).then_some(Self{n,p,exp:exp.to_vec(),modulus,step,count})
    }
    fn matrix(&self, mut index:usize)->Mat {
        let mut a=ZERO;
        for k in 0..self.n*self.n {
            let radix=(self.modulus[k/self.n]/self.step[k]) as usize;
            a[k]=(index%radix) as u32*self.step[k]; index/=radix;
        }
        a
    }
    fn index(&self,a:Mat)->usize {
        let mut id=0;
        for k in (0..self.n*self.n).rev() {
            let modulus=self.modulus[k/self.n];
            assert!(a[k]<modulus && a[k]%self.step[k]==0);
            id=id*(modulus/self.step[k]) as usize+(a[k]/self.step[k]) as usize;
        }
        id
    }
    fn unit(&self)->Mat {
        let mut a=ZERO; for i in 0..self.n {a[i*self.n+i]=1;} a
    }
    fn add(&self,a:Mat,b:Mat)->Mat {
        let mut out=ZERO;
        for k in 0..self.n*self.n {out[k]=(a[k]+b[k])%self.modulus[k/self.n];} out
    }
    fn sub(&self,a:Mat,b:Mat)->Mat {
        let mut out=ZERO;
        for k in 0..self.n*self.n {let m=self.modulus[k/self.n];out[k]=(a[k]+m-b[k])%m;} out
    }
    fn mul(&self,a:Mat,b:Mat)->Mat {
        let mut out=ZERO;
        for i in 0..self.n {for j in 0..self.n {
            let mut sum=0_u64;
            for k in 0..self.n {sum+=u64::from(a[i*self.n+k])*u64::from(b[k*self.n+j]);}
            out[i*self.n+j]=(sum%u64::from(self.modulus[i])) as u32;
        }} out
    }
    fn inverse_one_plus(&self,x:Mat)->Mat {
        let one=self.unit();
        let mut out=one;
        let mut pow=one;
        let neg=self.sub(ZERO,x);
        // Each invisible map lowers order. Verify termination and both inverse identities.
        for _ in 0..*self.exp.iter().max().unwrap() {
            pow=self.mul(pow,neg);
            out=self.add(out,pow);
        }
        assert_eq!(pow,ZERO);
        assert_eq!(self.mul(self.add(one,x),out),one);
        assert_eq!(self.mul(out,self.add(one,x)),one);
        out
    }
    fn generators(&self)->Vec<Mat> {
        (0..self.n*self.n).filter_map(|k| {
            if self.step[k]==self.modulus[k/self.n] {return None;}
            let mut a=ZERO; a[k]=self.step[k]; Some(a)
        }).collect()
    }
    fn ann_next(&self, xs:&[Mat], gens:&[Mat], prev:&[bool])->Vec<bool> {
        xs.iter().map(|&x| gens.iter().all(|&y|
            prev[self.index(self.mul(x,y))] && prev[self.index(self.mul(y,x))])).collect()
    }
    fn lie_next(&self,xs:&[Mat],gens:&[Mat],prev:&[bool])->Vec<bool> {
        xs.iter().map(|&x| gens.iter().all(|&y|
            prev[self.index(self.sub(self.mul(x,y),self.mul(y,x)))])).collect()
    }
    fn group_next(&self,xs:&[Mat],invs:&[Mat],prev:&[bool])->Vec<bool> {
        xs.iter().enumerate().map(|(i,&x)| {
            if prev[i] {return true;} // upper central sequence is increasing
            xs.iter().enumerate().all(|(j,&y)|{
                let d=self.sub(self.mul(x,y),self.mul(y,x));
                let c=self.mul(self.mul(d,invs[i]),invs[j]);
                prev[self.index(c)]
            })
        }).collect()
    }
    fn scalar_sum(&self,xs:&[Mat],ideal:&[bool])->Vec<bool> {
        let modulus=*self.modulus.iter().max().unwrap();
        let scalars:Vec<_>=(0..modulus).step_by(self.p as usize).map(|s|{
            let mut out=ZERO;
            for i in 0..self.n {out[i*self.n+i]=s%self.modulus[i];}
            out
        }).collect();
        xs.iter().map(|&x|scalars.iter().any(|&s|ideal[self.index(self.sub(x,s))])).collect()
    }
    fn check_offdiag_at(&self,xs:&[Mat],gens:&[Mat],prev:&[bool],next:&[bool]) {
        for (i,&x) in xs.iter().enumerate() {
            if (0..self.n).any(|j|x[j*self.n+j]!=0) {continue;}
            let c=gens.iter().all(|&y|prev[self.index(self.sub(self.mul(x,y),self.mul(y,x)))]);
            assert_eq!(c,next[i],"off-diagonal gate failed");
        }
    }
}
fn count(v:&[bool])->usize {v.iter().filter(|&&x| x).count()}

#[test]
fn reproduce_all_twelve_r11_carriers_and_probe_third_center() {
    let cases:&[(u32,&[u32],[usize;4])]=&[
        (2,&[1,1],[1,1,1,1]),(2,&[2,1],[4,4,4,4]),
        (2,&[3,2],[64,8,4,64]),(2,&[4,2],[128,16,4,128]),
        (2,&[4,3],[1024,16,4,128]),(2,&[3,3],[256,32,16,256]),
        (2,&[4,4],[4096,64,16,512]),(2,&[3,2,1],[256,16,8,256]),
        (2,&[4,2,1],[512,32,8,512]),(2,&[3,3,1],[1024,128,64,1024]),
        (3,&[2,2],[81,81,81,81]),(3,&[3,2],[729,27,9,729]),
    ];
    for &(p,e,want) in cases {
        let s=Space::new(p,e).unwrap();
        let xs:Vec<_>=(0..s.count).map(|i|s.matrix(i)).collect();
        for (i,&x) in xs.iter().enumerate(){assert_eq!(s.index(x),i);}
        let gens=s.generators();
        let invs:Vec<_>=xs.iter().map(|&x|s.inverse_one_plus(x)).collect();
        let mut zero=vec![false;s.count];zero[0]=true;
        let j1=s.ann_next(&xs,&gens,&zero);
        let l1=s.lie_next(&xs,&gens,&zero);
        let g1=s.group_next(&xs,&invs,&zero);
        assert_eq!(l1,g1);
        assert_eq!(l1,s.scalar_sum(&xs,&j1));
        let j2=s.ann_next(&xs,&gens,&j1);
        let j3=s.ann_next(&xs,&gens,&j2);
        let l2=s.lie_next(&xs,&gens,&l1);
        let g2=s.group_next(&xs,&invs,&g1);
        assert_eq!(l2,s.lie_next(&xs,&gens,&j1));
        assert_eq!(l2,g2);
        assert_eq!([s.count,count(&l1),count(&j1),count(&g2)],want);
        for (a,b) in [(&zero,&j1),(&j1,&j2),(&j2,&j3)] {s.check_offdiag_at(&xs,&gens,a,b);}
        let l3=s.lie_next(&xs,&gens,&l2);
        let g3=s.group_next(&xs,&invs,&g2);
        assert_eq!(l2,s.scalar_sum(&xs,&j2), "second scalar gate at p={p}, exponents={e:?}");
        assert_eq!(l3,s.scalar_sum(&xs,&j3), "third scalar gate at p={p}, exponents={e:?}");
        assert_eq!(l3,s.lie_next(&xs,&gens,&j2), "common third-center return at p={p}, exponents={e:?}");
        assert_eq!(l3,g3, "third center mismatch at p={p}, exponents={e:?}");
        println!("p={p}, exponents={e:?}, N={}, L1={}, K={}, G2={}, L3={}, G3={}, S+J2=L2:{}, S+J3=L3:{}, L3=G3:{}",
            s.count,count(&l1),count(&j1),count(&g2),count(&l3),count(&g3),
            l2==s.scalar_sum(&xs,&j2),l3==s.scalar_sum(&xs,&j3),l3==g3);
    }
}
#[test]
fn diagonal_counterexample_and_admission_bounds() {
    let s=Space::new(2,&[3]).unwrap();
    let x=s.matrix(1); assert_eq!(x[0],2);
    for i in 0..s.count {let y=s.matrix(i);assert_eq!(s.mul(x,y),s.mul(y,x));}
    assert_eq!(s.mul(x,x)[0],4);
    for (p,e) in [(1,&[3][..]),(2,&[][..]),(3,&[0][..]),(2,&[8][..]),(3,&[4,4][..])] {
        assert!(Space::new(p,e).is_none());
    }
}

#[test]
fn mixed_exponent_ordered_returns_and_diagonal_multiplier() {
    let mut comparisons = 0;
    for (p, exps) in [(2,&[3,2][..]), (2,&[4,3][..]), (2,&[3,2,1][..]),
                      (3,&[3,2][..]), (3,&[2,1,1][..])] {
        let space = Space::new(p,exps).unwrap();
        let one = space.unit();
        let n = space.n;
        for idx in 0..space.count {
            let a = space.matrix(idx);
            for i in 0..n {
                for j in 0..n {
                    let c = space.step[i*n+j];
                    if c == space.modulus[i] { continue; }
                    let mut x = ZERO;
                    x[i*n+j] = c;
                    let left = space.mul(a,x);
                    let right = space.mul(x,a);
                    let d = space.sub(left,right);
                    let q = space.mul(space.add(one,x),space.add(one,a));
                    for r in 0..n {
                        let m = space.modulus[r];
                        assert_eq!(left[r*n+r], if r == j {a[j*n+i]*c % m} else {0});
                        assert_eq!(right[r*n+r], if r == i {c*a[j*n+i] % m} else {0});
                        assert_eq!(q[r*n+r] % p, 1);
                        comparisons += 3;
                        if i == j {
                            assert_eq!(d[r*n+r], 0);
                            if r != i {
                                assert_eq!(d[r*n+i], p*a[r*n+i] % m);
                                comparisons += 1;
                            }
                            comparisons += 1;
                        }
                    }
                }
            }
        }
    }
    println!("mixed-exponent matrix comparisons: {comparisons}");
}

#[test]
fn concrete_group_discrepancy_retains_factor_order_and_row_moduli() {
    let cases: &[(u32, &[u32])] = &[
        (2,&[3,2]),(2,&[4,3]),(2,&[3,2,1]),(2,&[4,4]),(3,&[3,2]),
    ];
    let mut pair_checks=0usize;
    let mut inverse_checks=0usize;
    let mut noncommuting=0usize;
    for &(p, exp) in cases {
        let s=Space::new(p,exp).unwrap();
        let one=s.unit();
        let xs:Vec<_>=(0..s.count).map(|i|s.matrix(i)).collect();
        let invs:Vec<_>=xs.iter().map(|&x|{
            let inv=s.inverse_one_plus(x); // verifies both inverse identities and nilpotence
            let _=s.index(s.sub(inv,one)); // correction is invisible
            inverse_checks+=1;
            inv
        }).collect();
        let step=(s.count/64).max(1);
        for (i,&x) in xs.iter().enumerate() {
            for (j,&y) in xs.iter().enumerate().step_by(step) {
                let g=s.add(one,x);
                let h=s.add(one,y);
                let gh=s.mul(g,h);
                let hg=s.mul(h,g);
                let c=s.sub(s.mul(s.mul(gh,invs[i]),invs[j]),one);
                let _=s.index(c);
                let d=s.sub(s.mul(x,y),s.mul(y,x));
                assert_eq!(s.mul(c,hg),d,"p={p}, exp={exp:?}, pair=({i},{j})");
                pair_checks+=1;
                if d!=ZERO {noncommuting+=1;}
            }
        }
    }
    assert!(noncommuting>0);
    println!("inverse witnesses: {inverse_checks}; ordered discrepancy pairs: {pair_checks}; noncommuting: {noncommuting}");
}

#[test]
fn center_recovery_uses_the_locked_maximal_coefficient() {
    let cases: &[(u32, &[u32])] = &[
        (2, &[1]), (2, &[4]), (2, &[3, 3]), (2, &[4, 3]), (2, &[2, 4]),
        (2, &[3, 2, 1]), (2, &[1, 2, 2]), (3, &[3, 2]), (3, &[1, 2, 1]),
    ];
    let (mut checked, mut central, mut maximum_witnesses) = (0, 0, 0);
    for &(p, exp) in cases {
        let s = Space::new(p, exp).unwrap();
        let xs: Vec<_> = (0..s.count).map(|i| s.matrix(i)).collect();
        let gens = s.generators();
        let zero: Vec<_> = xs.iter().map(|&x| x == ZERO).collect();
        let ann = s.ann_next(&xs, &gens, &zero);
        let lie = s.lie_next(&xs, &gens, &zero);
        let max = *exp.iter().max().unwrap();
        let precision = p.pow(max - 1);
        for (ix, &x) in xs.iter().enumerate() {
            let mut first = None;
            for (i, &a) in exp.iter().enumerate() {
                if a != max { continue; }
                let scalar = x[i * s.n + i];
                assert_eq!(scalar % p, 0);
                let mut diag = ZERO;
                for j in 0..s.n {
                    diag[j * s.n + j] = scalar % s.modulus[j];
                }
                let h = s.sub(x, diag);
                assert_eq!(s.add(diag, h), x);
                assert_eq!(ann[s.index(h)], lie[ix], "p={p}, exp={exp:?}, index={ix}");
                if lie[ix] {
                    if let Some(previous) = first {
                        assert_eq!(scalar % precision, previous);
                    }
                    first = Some(scalar % precision);
                    maximum_witnesses += 1;
                }
            }
            checked += 1;
            central += usize::from(lie[ix]);
        }
    }
    assert!(checked > central);
    assert!(maximum_witnesses > central);
    println!("matrices: {checked}; central matrices: {central}; maximal witnesses: {maximum_witnesses}");
}

#[test]
fn second_center_correspondence_matches_actual_group_commutators() {
    let cases: &[(u32, &[u32])] = &[
        (2, &[1]), (2, &[4]), (2, &[2, 3]), (2, &[3, 3]), (2, &[4, 3]),
        (2, &[3, 2, 1]), (2, &[1, 2, 2]), (3, &[2, 2]), (3, &[3, 2]),
    ];
    let (mut pairs, mut second_members, mut equal_returns) = (0, 0, 0);
    for &(p, exp) in cases {
        let s = Space::new(p, exp).unwrap();
        let xs: Vec<_> = (0..s.count).map(|i| s.matrix(i)).collect();
        let zero: Vec<_> = xs.iter().map(|&x| x == ZERO).collect();
        let gens = s.generators();
        let ann = s.ann_next(&xs, &gens, &zero);
        let center = s.lie_next(&xs, &gens, &zero);
        let invs: Vec<_> = xs.iter().map(|&x| s.inverse_one_plus(x)).collect();
        let one = s.unit();
        for (ix, &x) in xs.iter().enumerate() {
            let g = s.add(one, x);
            let (mut is_g2, mut is_l2, mut is_k2) = (true, true, true);
            for (iy, &y) in xs.iter().enumerate() {
                let h = s.add(one, y);
                let d = s.sub(s.mul(x, y), s.mul(y, x));
                let c = s.sub(s.mul(s.mul(s.mul(g, h), invs[ix]), invs[iy]), one);
                is_g2 &= center[s.index(c)];
                is_l2 &= center[s.index(d)];
                let in_k = ann[s.index(d)];
                is_k2 &= in_k;
                if in_k {
                    assert_eq!(c, d, "p={p}, exp={exp:?}, pair=({ix},{iy})");
                    equal_returns += 1;
                }
                pairs += 1;
            }
            assert_eq!((is_g2, is_l2), (is_k2, is_k2), "p={p}, exp={exp:?}, index={ix}");
            second_members += usize::from(is_g2);
        }
    }
    assert!(pairs > equal_returns && equal_returns > 0 && second_members > 0);
    println!("ordered pairs: {pairs}; annihilating equal returns: {equal_returns}; second-center members: {second_members}");
}

#[test]
fn second_lie_center_recovers_scalar_from_maximal_residue_and_leaves_j2() {
    let cases: &[(u32, &[u32])] = &[
        (2, &[1]), (2, &[4]), (2, &[4, 3]), (2, &[3, 4]), (2, &[3, 3]),
        (2, &[3, 2, 1]), (2, &[2, 3, 1]), (2, &[1, 2, 2]),
        (3, &[3, 2]), (3, &[1, 2, 1]),
    ];
    let (mut matrices, mut second_members, mut anchored_witnesses) = (0, 0, 0);
    for &(p, exp) in cases {
        let s = Space::new(p, exp).unwrap();
        let xs: Vec<_> = (0..s.count).map(|i| s.matrix(i)).collect();
        let gens = s.generators();
        let zero: Vec<_> = xs.iter().map(|&x| x == ZERO).collect();
        let ann = s.ann_next(&xs, &gens, &zero);
        let j2 = s.ann_next(&xs, &gens, &ann);
        let l1 = s.lie_next(&xs, &gens, &zero);
        let l2 = s.lie_next(&xs, &gens, &l1);
        let scalar_j2 = s.scalar_sum(&xs, &j2);
        let max = *exp.iter().max().unwrap();
        for (ix, &x) in xs.iter().enumerate() {
            let support_test = (0..s.n).all(|i| (0..s.n).all(|j| {
                let k = if exp[j] < max { exp[i] } else { exp[i] - 1 };
                x[i*s.n+j] % p.pow(k) == 0
            }));
            assert_eq!(ann[ix], support_test, "K support: p={p}, exp={exp:?}, ix={ix}");
            assert_eq!(l2[ix], scalar_j2[ix], "L2 and S+J2: p={p}, exp={exp:?}, ix={ix}");
            if l2[ix] {
                second_members += 1;
                for (m, &e) in exp.iter().enumerate() {
                    if e != max { continue; }
                    let u = x[m*s.n+m];
                    assert_eq!(u % p, 0);
                    let mut sc = ZERO;
                    for i in 0..s.n { sc[i*s.n+i] = u % s.modulus[i]; }
                    let h = s.sub(x, sc);
                    assert!(j2[s.index(h)], "p={p}, exp={exp:?}, index={ix}, max={m}");
                    anchored_witnesses += 1;
                }
            }
            matrices += 1;
        }
    }
    assert!(matrices > second_members && anchored_witnesses > second_members);
    println!("higher-center matrices: {matrices}; second-center members: {second_members}; anchored witnesses: {anchored_witnesses}");
}

#[test]
fn third_center_transport_retains_the_ordered_scalar_factor() {
    let mut matrices = 0;
    let mut paired_returns = 0;
    for (p, exp) in [(2, &[3,2][..]), (2, &[5,2][..]), (2, &[5,3][..]),
                     (2, &[6,2][..]), (2, &[6,3][..]), (2, &[7,2][..]),
                     (3, &[3,2][..]), (3, &[4,2][..])] {
        let s = Space::new(p, exp).unwrap();
        let xs: Vec<_> = (0..s.count).map(|i| s.matrix(i)).collect();
        let invs: Vec<_> = xs.iter().map(|&x| s.inverse_one_plus(x)).collect();
        let gens = s.generators();
        let zero: Vec<_> = xs.iter().map(|&x| x == ZERO).collect();
        let j1 = s.ann_next(&xs, &gens, &zero);
        let j2 = s.ann_next(&xs, &gens, &j1);
        let l1 = s.lie_next(&xs, &gens, &zero);
        let l2 = s.lie_next(&xs, &gens, &l1);
        let z1 = s.group_next(&xs, &invs, &zero);
        let z2 = s.group_next(&xs, &invs, &z1);
        let l3 = s.lie_next(&xs, &gens, &l2);
        let z3 = s.group_next(&xs, &invs, &z2);
        assert_eq!(z3, l3, "p={p}, exponents={exp:?}");
        assert_eq!(l3,s.lie_next(&xs,&gens,&j2), "common third-center return, p={p}, exponents={exp:?}");
        matrices += xs.len();

        let one = s.unit();
        let qmax = *s.modulus.iter().max().unwrap();
        let scalars: Vec<_> = (0..qmax).step_by(p as usize).map(|v| {
            let mut diag = ZERO;
            for i in 0..s.n { diag[i*s.n+i] = v % s.modulus[i]; }
            diag
        }).collect();
        for (i, &n) in xs.iter().enumerate() {
            for (j, &x) in xs.iter().enumerate().step_by((s.count/16).max(1)) {
                let d = s.sub(s.mul(n, x), s.mul(x, n));
                let c = s.mul(s.mul(d, invs[i]), invs[j]);
                let q = s.mul(s.add(one, x), s.add(one, n));
                let group_gate = scalars.iter().any(|&v| j2[s.index(s.sub(d, s.mul(v,q)))]);
                let lie_gate = scalars.iter().any(|&v| j2[s.index(s.sub(d, v))]);
                assert_eq!(group_gate, z2[s.index(c)], "group transport, p={p}, exponents={exp:?}");
                assert_eq!(lie_gate, l2[s.index(d)], "Lie scalar gate, p={p}, exponents={exp:?}");
                paired_returns += 1;
            }
        }
    }
    println!("{matrices} matrices; {paired_returns} paired returns");
}

#[test]
fn mixed_exponent_third_center_is_not_automatically_the_whole_carrier() {
    // Use just three explicit ordered returns, not a full enumeration at this size.
    let s = Space::with_cap(2, &[5,4], 32768).unwrap();
    let mut n = ZERO;
    n[3] = 2;
    let mut x = ZERO;
    x[2] = 1;
    let _ = s.index(n);
    let _ = s.index(x);
    let lie = |a, b| s.sub(s.mul(a,b), s.mul(b,a));
    let group = |a,b| s.mul(s.mul(lie(a,b),s.inverse_one_plus(a)),s.inverse_one_plus(b));
    let l = lie(lie(lie(n,x),n),n);
    let z = group(group(group(n,x),n),n);
    let mut expected = ZERO;
    expected[2] = 8;
    assert_eq!(l, expected);
    assert_eq!(z, expected);
}

#[test]
fn all_depth_centers_match_and_saturate_on_bounded_carriers() {
    let mut layers = 0;
    let mut matrix_layer_checks = 0;
    let mut strict_after_third = 0;
    for (p, e) in [(2, &[2,2,2][..]), (2, &[3,2,1][..]), (2, &[4,2,1][..]),
                   (2, &[1,4,3][..]), (2, &[5,4][..]), (2, &[6,4][..]),
                   (3, &[5,2][..]), (5, &[3,2][..])] {
        let s = Space::with_cap(p, e, 32768).unwrap();
        let xs: Vec<_> = (0..s.count).map(|i| s.matrix(i)).collect();
        let add_gens = s.generators();
        let unit = s.unit();
        let units: Vec<_> = xs.iter().map(|&a| s.add(unit, a)).collect();
        let invs: Vec<_> = xs.iter().map(|&a| s.inverse_one_plus(a)).collect();
        let group_gens: Vec<_> = xs.iter().enumerate().filter_map(|(i,a)|
            (a.iter().filter(|&&v| v != 0).count() == 1).then_some(i)).collect();

        // Multiplicative generation is not inferred from additive generation.
        // Verify the elementary units reach this entire finite carrier.
        let mut seen = vec![false; s.count];
        let mut queue = vec![0]; seen[0] = true;
        let mut head = 0;
        while head < queue.len() {
            let a = queue[head]; head += 1;
            for &g in &group_gens {
                let b = s.index(s.sub(s.mul(units[a], units[g]), unit));
                if !seen[b] { seen[b] = true; queue.push(b); }
            }
        }
        assert_eq!(queue.len(), s.count, "multiplicative generation at p={p}, a={e:?}");

        let zero: Vec<_> = xs.iter().map(|&a| a == ZERO).collect();
        let (mut j, mut l, mut z) = (zero.clone(), zero.clone(), zero);
        let mut levels = e.to_vec();
        levels.sort_unstable(); levels.dedup();
        let max = *levels.last().unwrap();
        let depth_bound = max as usize;
        for k in 1..=depth_bound {
            let jk = s.ann_next(&xs, &add_gens, &j);
            let lk = s.lie_next(&xs, &add_gens, &l);
            let zk: Vec<_> = xs.iter().enumerate().map(|(i,&a)| group_gens.iter().all(|&g| {
                let b = xs[g];
                let d = s.sub(s.mul(a,b), s.mul(b,a));
                let c = s.mul(s.mul(d, invs[i]), invs[g]);
                z[s.index(c)]
            })).collect();
            assert_eq!(zk, lk, "group/Lie at depth {k}, p={p}, a={e:?}");
            assert_eq!(lk, s.lie_next(&xs, &add_gens, &j),
                "previous-annihilator gate at depth {k}, p={p}, a={e:?}");
            assert_eq!(lk,s.scalar_sum(&xs,&jk), "scalar gate at depth {k}, p={p}, a={e:?}");
            let cut: Mat = std::array::from_fn(|pos| {
                if pos >= s.n*s.n { return 1; }
                let height = levels.iter().filter(|&&a| a > e[pos % s.n]).count() as u32;
                p.pow(e[pos/s.n].saturating_sub((k as u32).saturating_sub(height)))
            });
            for (i,a) in xs.iter().enumerate() {
                assert_eq!(jk[i], a.iter().zip(cut).all(|(&v,q)| v % q == 0),
                    "coordinate threshold, depth {k}, p={p}, a={e:?}, matrix={a:?}");
            }
            // Cross-check the generator optimization directly when the carrier is small.
            if xs.len() <= 1024 {
                assert_eq!(zk, s.group_next(&xs, &invs, &z));
            }
            if k >= 4 && count(&zk) > count(&z) { strict_after_third += 1; }
            (j,l,z) = (jk,lk,zk);
            matrix_layer_checks += xs.len();
            layers += 1;
        }
        assert!(j.iter().all(|&x| x) && l.iter().all(|&x| x) && z.iter().all(|&x| x),
            "finite saturation at p={p}, a={e:?}");
    }
    assert!(strict_after_third > 0);
    println!("{layers} positive carrier-depth checks; {matrix_layer_checks} matrix-layer memberships; {strict_after_third} strict center expansions at depth 4 or later");
}

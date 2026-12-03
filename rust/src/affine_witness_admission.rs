// CP-SY-AUD-003.18: checked bounded witness admission.
use super::affine_movement_tree::{Tree, Token, decode_exact};
use super::affine_movement_record::Record;
use super::affine_signed_residue::recover;

fn valid_domain(m:i64,h:i64)->bool {
    h>=0 && i128::from(m)>2*i128::from(h)
}
fn bounded(x:i64,h:i64)->bool { x>=-h && x<=h }
fn checked_tree(tokens:&[Token])->Option<Tree>{
    let tree=decode_exact(tokens)?;
    let mut canonical=Vec::new();
    tree.encode(&mut canonical);
    (canonical==tokens).then_some(tree)
}
pub fn project(m:i64,h:i64,w:&Record)->Option<Record>{
    if !valid_domain(m,h) || !bounded(w.anchor,h) || !bounded(w.relation,h){return None;}
    checked_tree(&w.tokens)?;
    let tokens=w.tokens.iter().map(|t| match *t {
        Token::Leaf(d) if bounded(d,h)=>Some(Token::Leaf(d.rem_euclid(m))),
        Token::Leaf(_)=>None,
        Token::Bundle(n)=>Some(Token::Bundle(n)),
    }).collect::<Option<Vec<_>>>()?;
    Some(Record{anchor:w.anchor.rem_euclid(m),relation:w.relation.rem_euclid(m),tokens})
}
pub fn admit(m:i64,h:i64,z:&Record)->Option<Record>{
    let anchor=recover(m,h,z.anchor)?;
    let relation=recover(m,h,z.relation)?;
    let tokens=z.tokens.iter().map(|t| match *t {
        Token::Leaf(d)=>recover(m,h,d).map(Token::Leaf),
        Token::Bundle(n)=>Some(Token::Bundle(n)),
    }).collect::<Option<Vec<_>>>()?;
    checked_tree(&tokens)?;
    let w=Record{anchor,relation,tokens};
    (project(m,h,&w).as_ref()==Some(z)).then_some(w)
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test] fn exhaustive_scalar_and_leaf_admission(){
        let mut checks=0;
        for m in 1i64..=12 { for h in 0..=(m-1)/2 {
            for a in 0..m { for r in 0..m { for d in 0..m {
                let z=Record{anchor:a,relation:r,tokens:vec![Token::Leaf(d)]};
                let expected=[a,r,d].iter().all(|&v|v<=h || v>=m-h);
                let w=admit(m,h,&z);
                assert_eq!(w.is_some(),expected);
                if let Some(w)=w {assert_eq!(project(m,h,&w),Some(z));}
                checks+=1;
            }}}
        }}
        println!("exhaustive admission checks: {checks}");
    }
    #[test] fn nested_identity_and_rejection(){
        let x=Tree::Bundle(vec![Tree::Bundle(vec![Tree::Leaf(5),Tree::Leaf(-4)]),Tree::Leaf(2)]);
        let y=Tree::Bundle(vec![Tree::Leaf(5),Tree::Bundle(vec![Tree::Leaf(-4),Tree::Leaf(2)])]);
        let w=Record::encode(13,17,&x).unwrap();
        let v=Record::encode(13,17,&y).unwrap();
        let p=project(31,15,&w).unwrap();
        assert_ne!(Some(p.clone()),project(31,15,&v));
        assert_eq!(admit(31,15,&p),Some(w));
        let e=Record{anchor:0,relation:0,tokens:vec![Token::Bundle(0)]};
        assert_eq!(admit(31,15,&e),Some(e.clone()));
        for tokens in [vec![],vec![Token::Bundle(1)],vec![Token::Leaf(0),Token::Leaf(0)],vec![Token::Leaf(31)],vec![Token::Leaf(-1)],vec![Token::Bundle(usize::MAX)]] {
            assert!(admit(31,15,&Record{tokens,..e.clone()}).is_none());
        }
        assert!(admit(30,15,&e).is_none());
        assert!(admit(31,-1,&e).is_none());
        assert!(admit(31,5,&Record{tokens:vec![Token::Leaf(15)],..e.clone()}).is_none());
        let mut deep=vec![Token::Bundle(1);257];deep.push(Token::Leaf(0));
        assert!(admit(31,15,&Record{tokens:deep,..e}).is_none());
    }
}

#[cfg(test)]
mod composition_contract_tests {
    use super::*;
    use super::super::affine_signed_residue::replay_pair;

    fn compose(r:u16,s:u16,a:usize,c:usize)->bool {
        (0..3).any(|b| (r & (1 << (3*a+b))) != 0 && (s & (1 << (3*b+c))) != 0)
    }

    #[test]
    fn bounded_relational_composition() {
        let trees=[
            Tree::Bundle(vec![Tree::Leaf(1),Tree::Bundle(vec![Tree::Leaf(-1)])]),
            Tree::Bundle(vec![Tree::Bundle(vec![Tree::Leaf(1)]),Tree::Leaf(-1)]),
            Tree::Bundle(vec![]),
        ];
        let ws:Vec<_>=trees.iter().map(|t|Record::encode(2,3,t).unwrap()).collect();
        let ps:Vec<_>=ws.iter().map(|w|project(7,3,w).unwrap()).collect();
        for i in 0..3 {
            assert_eq!(admit(7,3,&ps[i]),Some(ws[i].clone()));
            for j in 0..3 {assert_eq!(ps[i]==ps[j],i==j);}
        }
        // Enumerate all relations on the three distinct structural witnesses.
        // Independently construct transported adjacency using projection equality.
        let transport=|r:u16|->u16 {
            let mut result=0u16;
            for a in 0..3 { for b in 0..3 {
                for i in 0..3 { for j in 0..3 {
                    if r & (1 << (3*i+j)) != 0 && ps[i]==ps[a] && ps[j]==ps[b] {
                        result |= 1 << (3*a+b);
                    }
                }}
            }}
            result
        };
        let images:Vec<_>=(0..512).map(transport).collect();
        let mut checks=0u64;
        for r in 0u16..512 { for s in 0u16..512 {
            for a in 0..3 { for c in 0..3 {
                assert_eq!(compose(r,s,a,c),compose(images[r as usize],images[s as usize],a,c));
                checks+=1;
            }}
        }}
        println!("composition endpoint checks: {checks}");
        // Deliberately forget structural identity: all three aggregates are zero.
        let collapsed=|r:u16| r!=0;
        let r=1u16; let s=1u16<<4;
        assert!(collapsed(r)&&collapsed(s));
        assert!(!(0..3).any(|a|(0..3).any(|c|compose(r,s,a,c))));
    }

    #[test]
    fn checked_replay_boundaries() {
        assert_eq!(replay_pair((i64::MAX,i64::MAX),&[1,-1],false),None);
        assert_eq!(replay_pair((i64::MIN,i64::MIN),&[-1,1],false),None);
        assert_eq!(replay_pair((0,0),&[i64::MIN],false),Some((i64::MIN,i64::MIN)));
        assert_eq!(replay_pair((i64::MIN,i64::MIN),&[i64::MIN],true),Some((0,0)));
        let w=Record::encode(2,3,&Tree::Bundle(vec![Tree::Leaf(-2),Tree::Leaf(3)])).unwrap();
        let p=project(7,3,&w).unwrap();
        let recovered=admit(7,3,&p).unwrap();
        let endpoint=recovered.endpoint().unwrap();
        assert_eq!(endpoint,(3,4));
        assert_eq!(recovered.rewind(endpoint),Some((2,3)));
    }
}
//! Exact count of connected two-input, three-output rules up to relabeling.

// Canonical augmentation: reject a nonminimal prefix under
// permutations of completed input or output triples.
fn normalized_less(w:&[u8;15],order:&[usize])->bool{
    let mut map=[u8::MAX;15];let mut next=0u8;
    let mut i=0;
    for &block in order{
        for j in 0..3{
            let k=w[3*block+j] as usize;
            if map[k]==u8::MAX{map[k]=next;next+=1;}
            let x=map[k];
            if x!=w[i]{return x<w[i]}
            i+=1;
        }
    }
    false
}
fn visit(w:&mut [u8;15],i:usize,next:u8,total:&mut u64){
    if i==6{
        if !w[..3].iter().any(|x|w[3..6].contains(x)){return}
        if normalized_less(w,&[1,0]){return}
    }
    if i==12{
        if normalized_less(w,&[0,1,3,2])||normalized_less(w,&[1,0,2,3])||normalized_less(w,&[1,0,3,2]){return}
    }
    if i==15{
        let mut reached=3u8;
        for _ in 0..3{for a in 0..5{if reached&(1<<a)!=0{
            for b in 2..5{if w[3*a..3*a+3].iter().any(|x|w[3*b..3*b+3].contains(x)){reached|=1<<b;}}
        }}}
        if reached!=31{return}
        for swap in [false,true]{
            for a in 2..5{for b in 2..5{if a!=b{
                let (x,y)=if swap{(1,0)}else{(0,1)};
                if normalized_less(w,&[x,y,a,b,9-a-b]){return}
            }}}
        }
        *total+=1;return
    }
    for x in 0..=next{w[i]=x;visit(w,i+1,next.max(x+1),total);}
}
/// Original restricted-growth enumeration, kept for an independent exhaustive audit.
/// Use count() for normal work.
pub fn count_exhaustive()->u64{let mut total=0;visit(&mut [0;15],1,1,&mut total);total}

use std::collections::HashMap;

const BLOCKS: usize = 5;
const MAX_POINTS: usize = BLOCKS * 3;

fn find(parent: &[usize; MAX_POINTS], mut i: usize) -> usize {
    while parent[i] != i {
        i = parent[i];
    }
    i
}

fn block_partitions() -> Vec<([usize; BLOCKS], i64)> {
    fn visit(q: &mut [usize; BLOCKS], i: usize, used: usize,
             out: &mut Vec<([usize; BLOCKS], i64)>) {
        if i == BLOCKS {
            // Möbius coefficient from this partition to the single block.
            let mu = [1, -1, 2, -6, 24][used - 1];
            out.push((*q, mu));
            return;
        }
        for color in 0..=used {
            q[i] = color;
            visit(q, i + 1, used.max(color + 1), out);
        }
    }
    let mut out = Vec::new();
    visit(&mut [0; BLOCKS], 1, 1, &mut out);
    out
}

fn powers(perm: &[usize; BLOCKS]) -> Vec<[usize; BLOCKS]> {
    let id = [0, 1, 2, 3, 4];
    let mut result = vec![id];
    let mut next = *perm;
    while next != id {
        result.push(next);
        next = next.map(|i| perm[i]);
    }
    result
}

/// Count partitions of the points fixed by a permutation with these cycle lengths.
/// One orbit of partition blocks can receive a nonempty group of point cycles.
/// Its period k must divide every length in the group. With r incoming cycles
/// there are k^(r-1) phase choices after fixing the phase of the first cycle.
fn fixed_partitions(lengths: &[usize], cache: &mut HashMap<Vec<usize>, i64>) -> i64 {
    if lengths.is_empty() {
        return 1;
    }
    if let Some(&count) = cache.get(lengths) {
        return count;
    }
    let mut count = 0;
    // Group the first cycle with any subset of the remaining cycles. Using
    // multiplicities avoids repeating equivalent choices, especially at the identity.
    fn choose(
        tail: &[usize], period: usize, chosen: u32, ways: i64,
        remain: &mut Vec<usize>, count: &mut i64, cache: &mut HashMap<Vec<usize>, i64>,
    ) {
        if tail.is_empty() {
            *count += ways * (period as i64).pow(chosen) * fixed_partitions(remain, cache);
            return;
        }
        let length = tail[0];
        let copies = tail.partition_point(|&x| x == length);
        let mut binom = 1;
        let start = remain.len();
        for take in 0..=copies {
            if take != 0 && length % period != 0 {
                break;
            }
            remain.resize(start + copies - take, length);
            choose(&tail[copies..], period, chosen + take as u32,
                   ways * binom, remain, count, cache);
            remain.truncate(start);
            if take < copies {
                binom = binom * (copies - take) as i64 / (take + 1) as i64;
            }
        }
    }
    let first = lengths[0];
    for period in 1..=first {
        if first % period == 0 {
            choose(&lengths[1..], period, 0, 1, &mut Vec::new(), &mut count, cache);
        }
    }
    cache.insert(lengths.to_vec(), count);
    count
}

/// Inclusion-exclusion forces a nonempty set of equalities across the two
/// input triples. A fixed partition also forces all translates of each equality.
fn forced_equalities(arity: usize, orbit: &[[usize; BLOCKS]], mask: usize)
    -> [usize; MAX_POINTS]
{
    let mut parent = std::array::from_fn(|i| i);
    for k in 0..arity * arity {
        if mask & (1 << k) == 0 {
            continue;
        }
        for g in orbit {
            let x = find(&parent, g[0] * arity + k / arity);
            let y = find(&parent, g[1] * arity + k % arity);
            parent[x] = y;
        }
    }
    std::array::from_fn(|i| find(&parent, i))
}

fn fixed_admissible(arity: usize, perm: [usize; BLOCKS]) -> i64 {
    let n = arity * BLOCKS;
    let orbit = powers(&perm);
    let mut total = 0;
    let mut cache = HashMap::new();
    let forced: Vec<_> = (1..1 << (arity * arity))
        .map(|mask: usize| (forced_equalities(arity, &orbit, mask),
            if mask.count_ones() % 2 == 1 { 1 } else { -1 }))
        .collect();

    // The contact graph is connected exactly when its component partition is
    // the top partition. Möbius inversion over coarser block partitions counts
    // this condition without enumerating and filtering every endpoint partition.
    for (q, mu) in block_partitions() {
        // To count partitions fixed by g, refinement of q is equivalent
        // to refinement of the meet of all translates of q. Its colors are permuted.
        let colors: [usize; BLOCKS] = std::array::from_fn(|i|
            (0..=i).find(|&j| orbit.iter().all(|g| q[g[j]] == q[g[i]])).unwrap());
        let mut color_orbits = Vec::new();
        let mut seen = [false; BLOCKS];
        for c in 0..BLOCKS {
            if colors[c] != c || seen[c] {
                continue;
            }
            let mut len = 0;
            let mut next = c;
            loop {
                len += 1;
                seen[next] = true;
                next = colors[perm[next]];
                if next == c { break; }
            }
            color_orbits.push((c, len));
        }
        for (parent, sign) in &forced {
            if (0..n).any(|i| colors[i / arity] != colors[parent[i] / arity]) {
                continue;
            }
            let mut ways = 1;
            let mut visited = [false; MAX_POINTS];
            for &(c, len) in &color_orbits {
                // A partition on the first color transports around its orbit.
                // Only its return permutation (g^len on quotient points) matters.
                let step = |i: usize| {
                    let b = orbit[len % orbit.len()][i / arity];
                    parent[b * arity + i % arity]
                };
                let mut lengths = Vec::new();
                for i in 0..n {
                    if parent[i] != i || colors[i / arity] != c || visited[i] {
                        continue;
                    }
                    let mut j = i;
                    let mut cycle = 0;
                    loop {
                        cycle += 1;
                        visited[j] = true;
                        j = step(j);
                        if j == i { break; }
                    }
                    lengths.push(cycle);
                }
                lengths.sort_unstable();
                ways *= fixed_partitions(&lengths, &mut cache);
            }
            total += mu * sign * ways;
        }
    }
    total
}

fn count_rules(arity: usize) -> u64 {
    assert!((1..=3).contains(&arity));
    let mut total = 0;
    // Burnside over input swaps and output permutations. Output classes
    // (identity, transposition, 3-cycle) have multiplicities 1, 3, and 2.
    for [a,b] in [[0,1],[1,0]] {
        for ([c,d,e], copies) in [([2,3,4],1),([3,2,4],3),([3,4,2],2)] {
            let fixed = fixed_admissible(arity, [a,b,c,d,e]);
            assert!(fixed >= 0);
            total += copies * fixed;
        }
    }
    assert_eq!(total % 12, 0);
    (total / 12) as u64
}

/// Count the original connected ternary rules exactly, without enumerating
/// each of the 79 million orbits (or all the rejected partitions).
pub fn count() -> u64 {
    count_rules(3)
}

#[cfg(test)]
mod tests {
    use super::*;

    // Independent small-carrier oracle: enumerate endpoint partitions, test
    // graph connectivity explicitly, and keep only the lexicographic orbit minimum.
    fn brute_force(arity: usize) -> u64 {
        fn enumerate(arity: usize, w: &mut [u8], i: usize, next: u8) -> u64 {
            if i != w.len() {
                return (0..=next).map(|x| {
                    w[i] = x;
                    enumerate(arity, w, i + 1, next.max(x + 1))
                }).sum();
            }
            let block = |j| &w[j*arity..(j+1)*arity];
            if !block(0).iter().any(|x| block(1).contains(x)) {
                return 0;
            }
            let mut seen = 3u8;
            for _ in 0..BLOCKS {
                for a in 0..BLOCKS {
                    for b in 0..BLOCKS {
                        if seen & (1 << a) != 0 && block(a).iter().any(|x| block(b).contains(x)) {
                            seen |= 1 << b;
                        }
                    }
                }
            }
            if seen != 31 { return 0; }
            for [a,b] in [[0,1],[1,0]] {
                for c in 2..=4 {
                    for d in 2..=4 {
                        if c == d { continue; }
                        let mut labels = [u8::MAX; MAX_POINTS];
                        let mut next = 0;
                        let copy: Vec<_> = [a,b,c,d,9-c-d].into_iter().flat_map(block)
                            .map(|&x| {
                                let l = &mut labels[x as usize];
                                if *l == u8::MAX {
                                    *l = next;
                                    next += 1;
                                }
                                *l
                            }).collect();
                        if copy.as_slice() < w { return 0; }
                    }
                }
            }
            1
        }
        enumerate(arity, &mut vec![0; arity * BLOCKS], 1, 1)
    }

    #[test]
    fn orbit_count_matches_small_exhaustive_carriers() {
        for arity in 1..=2 {
            assert_eq!(count_rules(arity), brute_force(arity));
        }
    }

    #[test]
    fn ternary_multi_published_count() {
        assert_eq!(count(), 79_359_764);
    }
}

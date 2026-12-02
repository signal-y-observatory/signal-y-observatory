import SignalY.AffineLockedLattice
namespace SignalY.ExtensionIntervalAudit
-- Reuse the finite residue model from Section 880.
def vectors : List Nat := List.range 16
def members (s : Nat) : List Nat := vectors.filter (fun i => s.testBit i)
def subgroup (s : Nat) : Bool :=
  s.testBit 0 && (members s).all (fun a => (members s).all (fun b => s.testBit (a ^^^ b)))
def subgroups : List Nat := (List.range 65536).filter subgroup
def dimension (s : Nat) : Nat := Nat.log2 (members s).length
def included (s t : Nat) : Bool := (s &&& t) == s
def intermediates (s t : Nat) : List Nat :=
  subgroups.filter (fun u => included s u && included u t && dimension u == dimension s + 1)
def intervalOK (s t : Nat) : Bool :=
  if included s t && dimension t == dimension s + 2 then
    (intermediates s t).length == 3
  else true
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem three_intermediate_subgroups :
    subgroups.all (fun s => subgroups.all (intervalOK s)) = true := by native_decide
def maximalChains : List (Nat × Nat × Nat) :=
  (subgroups.filter (fun s => dimension s == 1)).flatMap (fun a =>
    (subgroups.filter (fun s => dimension s == 2 && included a s)).flatMap (fun b =>
      (subgroups.filter (fun s => dimension s == 3 && included b s)).map (fun c => (a,b,c))))
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem maximal_chain_count : maximalChains.length = 315 := by native_decide
#print axioms three_intermediate_subgroups
#print axioms maximal_chain_count
end SignalY.ExtensionIntervalAudit
namespace SignalY.ExtensionIntervalAudit
abbrev Chain := Nat × Nat × Nat
def adjacent (a b : Chain) : Bool :=
  (if a.1 == b.1 then 0 else 1) +
  (if a.2.1 == b.2.1 then 0 else 1) +
  (if a.2.2 == b.2.2 then 0 else 1) == (1 : Nat)
def grow (all reached : List Chain) : List Chain :=
  all.filter (fun c => reached.contains c || reached.any (fun d => adjacent d c))
def reach (all : List Chain) : Nat → List Chain → List Chain
  | 0, reached => reached
  | n+1, reached => reach all n (grow all reached)
def rootChain : Chain := (3,15,255)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem root_valid : maximalChains.contains rootChain = true := by native_decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem chain_connectivity_certificate :
    maximalChains.all (fun c => (reach maximalChains 6 [rootChain]).contains c) = true := by native_decide
theorem adjacency_symmetric (a b : Chain) : adjacent a b = adjacent b a := by
  simp [adjacent, BEq.comm]
#print axioms root_valid
#print axioms chain_connectivity_certificate
#print axioms adjacency_symmetric
end SignalY.ExtensionIntervalAudit

namespace SignalY.ExtensionIntervalAudit
-- A path retains its individual transitions, not merely its terminal carrier.
inductive History : Chain → Chain → Nat → Prop
  | nil (a : Chain) : History a a 0
  | step {a b c : Chain} {n : Nat} :
      History a b n → adjacent b c = true → History a c (n+1)

theorem history_append {a b c : Chain} {n m : Nat}
    (p : History a b n) (q : History b c m) : History a c (n+m) := by
  induction q with
  | nil => simpa using p
  | step q h ih => exact History.step ih h

theorem history_reverse {a b : Chain} {n : Nat}
    (p : History a b n) : History b a n := by
  induction p with
  | nil => exact History.nil _
  | @step b c n p h ih =>
    have hr : adjacent c b = true := by rw [adjacency_symmetric, h]
    have one : History c b 1 := History.step (History.nil c) hr
    have e := history_append one ih
    simpa [Nat.add_comm] using e

theorem grow_sound (all reached : List Chain) (a : Chain) (n : Nat)
    (h : ∀ b, b ∈ reached → ∃ k, k ≤ n ∧ History a b k)
    (c : Chain) (hc : c ∈ grow all reached) :
    ∃ k, k ≤ n+1 ∧ History a c k := by
  unfold grow at hc
  have he := (List.mem_filter.mp hc).2
  rw [Bool.or_eq_true] at he
  rcases he with he | he
  · obtain ⟨k,hk,hp⟩ := h c (List.contains_iff_mem.mp he)
    exact ⟨k,by omega,hp⟩
  · obtain ⟨b,hb,hadj⟩ := List.any_eq_true.mp he
    obtain ⟨k,hk,hp⟩ := h b hb
    exact ⟨k+1,by omega,History.step hp hadj⟩
#print axioms history_append
#print axioms history_reverse
#print axioms grow_sound
end SignalY.ExtensionIntervalAudit

namespace SignalY.ExtensionIntervalAudit
theorem reach_sound (all : List Chain) (a : Chain) (n : Nat)
    (c : Chain) (hc : c ∈ reach all n [a]) :
    ∃ k, k ≤ n ∧ History a c k := by
  have general : ∀ m (reached : List Chain) (j : Nat),
      (∀ b, b ∈ reached → ∃ k, k ≤ j ∧ History a b k) →
      ∀ b, b ∈ reach all m reached → ∃ k, k ≤ j+m ∧ History a b k := by
    intro m
    induction m with
    | zero =>
      intro reached j h b hb
      simpa [reach] using h b hb
    | succ m ih =>
      intro reached j h b hb
      have e := ih (grow all reached) (j+1) (fun c hc => grow_sound all reached a j h c hc) b hb
      obtain ⟨k,hk,hp⟩ := e
      exact ⟨k,by omega,hp⟩
  simpa only [Nat.zero_add] using general n [a] 0 (by
    intro b hb
    simp at hb
    subst b
    exact ⟨0,Nat.le_refl _,History.nil a⟩) c hc

theorem grow_retains (all reached : List Chain) (c : Chain)
    (ha : c ∈ all) (hr : c ∈ reached) : c ∈ grow all reached := by
  apply List.mem_filter.mpr
  exact ⟨ha, by rw [Bool.or_eq_true]; exact Or.inl (List.contains_iff_mem.mpr hr)⟩

theorem grow_moves (all reached : List Chain) (b c : Chain)
    (ha : c ∈ all) (hb : b ∈ reached) (h : adjacent b c = true) :
    c ∈ grow all reached := by
  apply List.mem_filter.mpr
  exact ⟨ha,by rw [Bool.or_eq_true]; exact Or.inr (List.any_eq_true.mpr ⟨b,hb,h⟩)⟩

#print axioms reach_sound
#print axioms grow_retains
#print axioms grow_moves
end SignalY.ExtensionIntervalAudit

namespace SignalY.ExtensionIntervalAudit
theorem reach_succ (all : List Chain) (n : Nat) (s : List Chain) :
    reach all (n+1) s = grow all (reach all n s) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    change reach all (n+1) (grow all s) = grow all (reach all n (grow all s))
    exact ih (grow all s)

inductive ValidHistory (all : List Chain) : Chain → Chain → Nat → Prop
  | nil (a : Chain) : a ∈ all → ValidHistory all a a 0
  | step {a b c : Chain} {n : Nat} :
      ValidHistory all a b n → c ∈ all → adjacent b c = true →
      ValidHistory all a c (n+1)

theorem valid_reach {all : List Chain} {a b : Chain} {n : Nat}
    (h : ValidHistory all a b n) : b ∈ reach all n [a] := by
  induction h with
  | nil => simp [reach]
  | step p hc hadj ih =>
    rw [reach_succ]
    exact grow_moves _ _ _ _ hc ih hadj
#print axioms reach_succ
#print axioms valid_reach
end SignalY.ExtensionIntervalAudit

namespace SignalY.ExtensionIntervalAudit
theorem valid_grow_sound (all reached : List Chain) (a : Chain) (n : Nat)
    (h : ∀ b, b ∈ reached → ∃ k, k ≤ n ∧ ValidHistory all a b k)
    (c : Chain) (hc : c ∈ grow all reached) :
    ∃ k, k ≤ n+1 ∧ ValidHistory all a c k := by
  unfold grow at hc
  obtain ⟨ha,he⟩ := List.mem_filter.mp hc
  rw [Bool.or_eq_true] at he
  rcases he with he | he
  · obtain ⟨k,hk,hp⟩ := h c (List.contains_iff_mem.mp he)
    exact ⟨k,by omega,hp⟩
  · obtain ⟨b,hb,hadj⟩ := List.any_eq_true.mp he
    obtain ⟨k,hk,hp⟩ := h b hb
    exact ⟨k+1,by omega,ValidHistory.step hp ha hadj⟩

theorem valid_reach_sound (all : List Chain) (a : Chain) (ha : a ∈ all)
    (n : Nat) (c : Chain) (hc : c ∈ reach all n [a]) :
    ∃ k, k ≤ n ∧ ValidHistory all a c k := by
  induction n generalizing c with
  | zero =>
    simp [reach] at hc
    subst c
    exact ⟨0,Nat.le_refl _,ValidHistory.nil a ha⟩
  | succ n ih =>
    rw [reach_succ] at hc
    exact valid_grow_sound all (reach all n [a]) a n (fun b hb => ih b hb) c hc

theorem valid_terminal {all : List Chain} {a b : Chain} {n : Nat}
    (p : ValidHistory all a b n) : b ∈ all := by
  cases p with
  | nil h => exact h
  | step _ h _ => exact h

theorem reach_pad (all : List Chain) (a b : Chain) (hb : b ∈ all)
    (n m : Nat) (h : b ∈ reach all n [a]) :
    b ∈ reach all (n+m) [a] := by
  induction m with
  | zero => exact h
  | succ m ih =>
    rw [Nat.add_succ,reach_succ]
    exact grow_retains _ _ _ hb ih

theorem bounded_reach_iff (all : List Chain) (a b : Chain) (ha : a ∈ all) (n : Nat) :
    b ∈ reach all n [a] ↔ ∃ k, k ≤ n ∧ ValidHistory all a b k := by
  constructor
  · exact valid_reach_sound all a ha n b
  · rintro ⟨k,hk,p⟩
    have h := reach_pad all a b (valid_terminal p) k (n-k) (valid_reach p)
    rwa [Nat.add_sub_of_le hk] at h
#print axioms bounded_reach_iff
end SignalY.ExtensionIntervalAudit

namespace SignalY.ExtensionIntervalAudit
theorem minimum_reach_iff (all : List Chain) (a b : Chain) (ha : a ∈ all) (n : Nat) :
    (b ∈ reach all n [a] ∧ ∀ m, m < n → b ∉ reach all m [a]) ↔
    (ValidHistory all a b n ∧ ∀ m, m < n → ¬ ValidHistory all a b m) := by
  constructor
  · rintro ⟨hr, hmin⟩
    obtain ⟨k,hk,p⟩ := (bounded_reach_iff all a b ha n).mp hr
    have e : k = n := by
      by_cases heq : k = n
      · exact heq
      · exfalso
        exact hmin k (by omega) (valid_reach p)
    subst k
    exact ⟨p,fun m hm q => hmin m hm (valid_reach q)⟩
  · rintro ⟨p,hmin⟩
    refine ⟨valid_reach p,?_⟩
    intro m hm hr
    obtain ⟨k,hk,q⟩ := (bounded_reach_iff all a b ha m).mp hr
    exact hmin k (by omega) q

theorem minimum_unique (all : List Chain) (a b : Chain) (n m : Nat)
    (hn : b ∈ reach all n [a] ∧ ∀ k, k < n → b ∉ reach all k [a])
    (hm : b ∈ reach all m [a] ∧ ∀ k, k < m → b ∉ reach all k [a]) :
    n = m := by
  by_cases h : n = m
  · exact h
  · exfalso
    rcases Nat.lt_or_gt_of_ne h with hlt | hgt
    · exact hm.2 n hlt hn.1
    · exact hn.2 m hgt hm.1
#print axioms minimum_reach_iff
#print axioms minimum_unique
end SignalY.ExtensionIntervalAudit

namespace SignalY.ExtensionIntervalAudit
def polyEval (xs : List Nat) (x : Nat) : Nat :=
  xs.foldr (fun a b => a+x*b) 0
def polyAdd : List Nat → List Nat → List Nat
  | [], ys => ys
  | xs, [] => xs
  | a::xs, b::ys => (a+b)::polyAdd xs ys
def polyMul : List Nat → List Nat → List Nat
  | [], _ => []
  | a::xs, ys => polyAdd (ys.map (a * ·)) (0::polyMul xs ys)
theorem distribution_factorization :
    polyMul (polyMul [1,2] [1,2,4]) [1,2,4,8] =
    [1,6,20,48,80,96,64] := by decide
def exactLayer (all : List Chain) (a : Chain) (n : Nat) : List Chain :=
  (reach all (n+1) [a]).filter (fun b => !(reach all n [a]).contains b)

theorem exactLayer_iff (all : List Chain) (a b : Chain) (ha : a ∈ all) (n : Nat) :
    b ∈ exactLayer all a n ↔
    ValidHistory all a b (n+1) ∧ ∀ k, k < n+1 → ¬ ValidHistory all a b k := by
  rw [← minimum_reach_iff all a b ha (n+1)]
  constructor
  · intro h
    obtain ⟨hr,hn⟩ := List.mem_filter.mp h
    have hn' : b ∉ reach all n [a] := by
      intro hm
      have ht := List.contains_iff_mem.mpr hm
      rw [ht] at hn
      exact Bool.noConfusion hn
    refine ⟨hr,?_⟩
    intro k hk hm
    obtain ⟨j,hj,p⟩ := (bounded_reach_iff all a b ha k).mp hm
    exact hn' ((bounded_reach_iff all a b ha n).mpr ⟨j,by omega,p⟩)
  · rintro ⟨hr,hn⟩
    apply List.mem_filter.mpr
    refine ⟨hr,?_⟩
    have h := hn n (by omega)
    cases he : (reach all n [a]).contains b with
    | false => rfl
    | true => exact False.elim (h (List.contains_iff_mem.mp he))
#print axioms distribution_factorization
#print axioms exactLayer_iff
end SignalY.ExtensionIntervalAudit

namespace SignalY.ExtensionIntervalAudit
theorem eval_nil (x : Nat) : polyEval [] x = 0 := rfl
theorem eval_cons (a : Nat) (s : List Nat) (x : Nat) :
    polyEval (a::s) x = a+x*polyEval s x := rfl
theorem eval_add (s t : List Nat) (x : Nat) :
    polyEval (polyAdd s t) x = polyEval s x + polyEval t x := by
  induction s generalizing t with
  | nil => simp [polyAdd,eval_nil]
  | cons a s ih =>
    cases t with
    | nil => simp [polyAdd,eval_nil]
    | cons b t =>
      simp only [polyAdd,eval_cons,ih,Nat.mul_add]
      ac_rfl
theorem eval_scale (s : List Nat) (a x : Nat) :
    polyEval (s.map (a * ·)) x = a*polyEval s x := by
  induction s with
  | nil => simp [eval_nil]
  | cons b s ih =>
    simp only [List.map_cons,eval_cons,ih,Nat.mul_add]
    rw [Nat.mul_left_comm x a]
theorem eval_mul (s t : List Nat) (x : Nat) :
    polyEval (polyMul s t) x = polyEval s x * polyEval t x := by
  induction s with
  | nil => simp [polyMul,eval_nil]
  | cons a s ih =>
    simp only [polyMul,eval_add,eval_scale,eval_cons,ih,Nat.zero_add,Nat.add_mul,Nat.mul_assoc]
theorem factorization_evaluated (x : Nat) :
    polyEval [1,6,20,48,80,96,64] x =
      polyEval [1,2] x * polyEval [1,2,4] x * polyEval [1,2,4,8] x := by
  rw [← distribution_factorization,eval_mul,eval_mul]
#print axioms eval_mul
#print axioms factorization_evaluated
end SignalY.ExtensionIntervalAudit

namespace SignalY.ExtensionIntervalAudit
def flag (c : Chain) : List Nat := [1,c.1,c.2.1,c.2.2,65535]
def intersectionRank (a b : Nat) : Nat := dimension (a &&& b)
def relativePosition (a b : Chain) : List Nat :=
  (List.range 4).map (fun i =>
    ((List.range 4).find? (fun j =>
      intersectionRank (flag a)[i+1]! (flag b)[j+1]! >
      intersectionRank (flag a)[i]! (flag b)[j+1]!)).getD 4)
def inversions (p : List Nat) : Nat :=
  ((List.range p.length).map (fun i =>
    ((List.range p.length).filter (fun j => i < j && p[i]! > p[j]!)).length)).sum
def positions : List (List Nat) :=
  (List.range 4).flatMap (fun a => (List.range 4).flatMap (fun b =>
    (List.range 4).flatMap (fun c => (List.range 4).filterMap (fun d =>
      if ([a,b,c,d].eraseDups).length == 4 then some [a,b,c,d] else none))))
def relativeCounts (a : Chain) : Bool :=
  let ps := maximalChains.map (relativePosition a)
  ps.all (fun p => positions.contains p) &&
  positions.all (fun p => (ps.filter (· == p)).length == 2^(inversions p))
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem relative_cell_counts : relativeCounts rootChain = true := by native_decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem relative_length_reference :
    maximalChains.all (fun b =>
      let n := inversions (relativePosition rootChain b)
      (reach maximalChains n [rootChain]).contains b &&
      (n == 0 || !(reach maximalChains (n-1) [rootChain]).contains b)) = true := by native_decide
theorem relative_position_count : positions.length = 24 := by decide
#print axioms relative_cell_counts
#print axioms relative_length_reference
#print axioms relative_position_count
end SignalY.ExtensionIntervalAudit

namespace SignalY.ExtensionIntervalAudit
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem relative_cells_all :
    maximalChains.all relativeCounts = true := by native_decide

-- Recover distance using local changes rather than repeating all-pairs BFS.
def relativeLocal (a : Chain) : Bool :=
  let cs := maximalChains.map (fun b => (b,inversions (relativePosition a b)))
  cs.all (fun (b,n) =>
    (n == 0) == (a == b) &&
    (n == 0 || cs.any (fun (c,m) => adjacent b c && m+1 == n)) &&
    cs.all (fun (c,m) =>
      !adjacent b c || (m <= n+1 && n <= m+1)))
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem relative_local_all :
    maximalChains.all relativeLocal = true := by native_decide
#print axioms relative_cells_all
#print axioms relative_local_all
end SignalY.ExtensionIntervalAudit

namespace SignalY.ExtensionIntervalAudit
theorem local_length_upper (all : List Chain) (a : Chain) (ha : a ∈ all)
    (rank : Chain → Nat)
    (hzero : ∀ b, b ∈ all → rank b = 0 → b = a)
    (hdown : ∀ b, b ∈ all → 0 < rank b →
      ∃ c, c ∈ all ∧ adjacent c b = true ∧ rank c + 1 = rank b)
    (b : Chain) (hb : b ∈ all) :
    ValidHistory all a b (rank b) := by
  have aux : ∀ n (b : Chain), b ∈ all → rank b = n → ValidHistory all a b n := by
    intro n
    induction n with
    | zero =>
      intro b hb hr
      have e := hzero b hb hr
      subst b
      exact ValidHistory.nil a ha
    | succ n ih =>
      intro b hb hr
      obtain ⟨c,hc,hadj,hcRank⟩ := hdown b hb (by omega)
      exact ValidHistory.step (ih c hc (by omega)) hb hadj
  exact aux (rank b) b hb rfl

theorem local_length_lower (all : List Chain) (a : Chain) (rank : Chain → Nat)
    (hz : rank a = 0)
    (hstep : ∀ b c, b ∈ all → c ∈ all → adjacent b c = true →
      rank c ≤ rank b + 1)
    {b : Chain} {n : Nat} (p : ValidHistory all a b n) :
    rank b ≤ n := by
  induction p with
  | nil h => exact Nat.le_of_eq hz
  | step p hc hadj ih =>
    have h := hstep _ _ (valid_terminal p) hc hadj
    omega

theorem local_length_minimum (all : List Chain) (a : Chain) (ha : a ∈ all)
    (rank : Chain → Nat) (hz : rank a = 0)
    (hzero : ∀ b, b ∈ all → rank b = 0 → b = a)
    (hdown : ∀ b, b ∈ all → 0 < rank b →
      ∃ c, c ∈ all ∧ adjacent c b = true ∧ rank c + 1 = rank b)
    (hstep : ∀ b c, b ∈ all → c ∈ all → adjacent b c = true →
      rank c ≤ rank b + 1)
    (b : Chain) (hb : b ∈ all) :
    ValidHistory all a b (rank b) ∧
      ∀ k, k < rank b → ¬ ValidHistory all a b k := by
  refine ⟨local_length_upper all a ha rank hzero hdown b hb,?_⟩
  intro k hk p
  have h := local_length_lower all a rank hz hstep p
  omega
#print axioms local_length_upper
#print axioms local_length_lower
#print axioms local_length_minimum
end SignalY.ExtensionIntervalAudit


namespace SignalY.ExtensionIntervalAudit
def relativeRank (a b : Chain) : Nat := inversions (relativePosition a b)
theorem relative_conditions (a : Chain) (ha : a ∈ maximalChains) :
    ∀ b, b ∈ maximalChains →
      ((relativeRank a b == 0) == (a == b)) = true ∧
      (relativeRank a b == 0 || (maximalChains.map (fun c => (c,relativeRank a c))).any
        (fun (c,m) => adjacent b c && m+1 == relativeRank a b)) = true ∧
      (maximalChains.map (fun c => (c,relativeRank a c))).all
        (fun (c,m) => !adjacent b c || (m <= relativeRank a b+1 && relativeRank a b <= m+1)) = true := by
  have h := List.all_eq_true.mp relative_local_all a ha
  intro b hb
  have hm : (b,relativeRank a b) ∈ maximalChains.map (fun c => (c,relativeRank a c)) :=
    List.mem_map.mpr ⟨b,hb,rfl⟩
  unfold relativeLocal at h
  have e := List.all_eq_true.mp h _ hm
  simp only [Bool.and_eq_true] at e
  exact ⟨e.1.1,e.1.2,e.2⟩

theorem relative_distance_exact (a b : Chain) (ha : a ∈ maximalChains) (hb : b ∈ maximalChains) :
    ValidHistory maximalChains a b (relativeRank a b) ∧
      ∀ k, k < relativeRank a b → ¬ ValidHistory maximalChains a b k := by
  have h := relative_conditions a ha
  apply local_length_minimum maximalChains a ha (relativeRank a) _ _ _ _ b hb
  · have e := (h a ha).1
    simpa using e
  · intro c hc hz
    have e := (h c hc).1
    simp [hz] at e
    exact e.symm
  · intro c hc hp
    have e := (h c hc).2.1
    have hn : (relativeRank a c == 0) = false := by simp; omega
    rw [hn, Bool.false_or] at e
    obtain ⟨p,hm,he⟩ := List.any_eq_true.mp e
    obtain ⟨v,hv,hp'⟩ := List.mem_map.mp hm
    subst p
    simp only [Bool.and_eq_true, beq_iff_eq] at he
    exact ⟨v,hv,by rw [adjacency_symmetric]; exact he.1,he.2⟩
  · intro c v hc hv hadj
    have e := (h c hc).2.2
    have hm : (v,relativeRank a v) ∈ maximalChains.map (fun c => (c,relativeRank a c)) :=
      List.mem_map.mpr ⟨v,hv,rfl⟩
    have he := List.all_eq_true.mp e _ hm
    simp [hadj] at he
    exact he.1
#print axioms relative_distance_exact
end SignalY.ExtensionIntervalAudit

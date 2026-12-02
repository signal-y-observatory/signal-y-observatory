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
-- Each free binary coordinate doubles the number of recoverable assignments.
def binaryChoices : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => (binaryChoices n).map (false :: ·) ++ (binaryChoices n).map (true :: ·)
theorem binaryChoices_count (n : Nat) : (binaryChoices n).length = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [binaryChoices,List.length_append,List.length_map,ih,Nat.pow_succ]
    omega
theorem binaryChoices_complete (s : List Bool) :
    s ∈ binaryChoices s.length := by
  induction s with
  | nil => simp [binaryChoices]
  | cons b s ih =>
    cases b with
    | false =>
      apply List.mem_append.mpr
      exact Or.inl (List.mem_map.mpr ⟨s,ih,rfl⟩)
    | true =>
      apply List.mem_append.mpr
      exact Or.inr (List.mem_map.mpr ⟨s,ih,rfl⟩)
theorem binaryChoices_length (n : Nat) (s : List Bool)
    (h : s ∈ binaryChoices n) : s.length = n := by
  induction n generalizing s with
  | zero =>
    simp [binaryChoices] at h
    subst s
    rfl
  | succ n ih =>
    change s ∈ (binaryChoices n).map (false :: ·) ++ (binaryChoices n).map (true :: ·) at h
    rcases List.mem_append.mp h with h | h
    · obtain ⟨t,ht,e⟩ := List.mem_map.mp h
      subst s
      simp [ih t ht]
    · obtain ⟨t,ht,e⟩ := List.mem_map.mp h
      subst s
      simp [ih t ht]
#print axioms binaryChoices_count
#print axioms binaryChoices_complete
#print axioms binaryChoices_length
end SignalY.ExtensionIntervalAudit

namespace SignalY.ExtensionIntervalAudit
-- Recover assignments recursively from the retained coordinate sequence.
theorem prefix_nodup (b : Bool) (s : List (List Bool)) (h : s.Nodup) :
    (s.map (b :: ·)).Nodup := by
  induction s with
  | nil => simp
  | cons a s ih =>
    have hn := List.nodup_cons.mp h
    apply List.nodup_cons.mpr
    refine ⟨?_,ih hn.2⟩
    intro hm
    obtain ⟨v,hv,he⟩ := List.mem_map.mp hm
    exact hn.1 ((List.cons.inj he).2 ▸ hv)

theorem binaryChoices_nodup (n : Nat) : (binaryChoices n).Nodup := by
  induction n with
  | zero => simp [binaryChoices]
  | succ n ih =>
    rw [binaryChoices]
    apply List.nodup_append.mpr
    refine ⟨prefix_nodup false _ ih,prefix_nodup true _ ih,?_⟩
    intro x hx y hy
    obtain ⟨a,ha,ea⟩ := List.mem_map.mp hx
    obtain ⟨b,hb,eb⟩ := List.mem_map.mp hy
    intro e
    have ee := ea.trans (e.trans eb.symm)
    cases ee
#print axioms binaryChoices_nodup
end SignalY.ExtensionIntervalAudit
namespace SignalY.ExtensionIntervalAudit
-- Canonical echelon columns: free entries occur above the pivot,
-- excluding rows already used by earlier columns.
def freeRows (used : List Nat) (p : Nat) : List Nat :=
  (List.range p).filter (fun i => !used.contains i)
def column (p : Nat) (rows : List Nat) (bits : List Bool) : Nat :=
  (rows.zip bits).foldl (fun v (i,b) => if b then v ||| (1 <<< i) else v) (1 <<< p)
def columnChoices (used : List Nat) (p : Nat) : List Nat :=
  let rows := freeRows used p
  (binaryChoices rows.length).map (column p rows)
def basisChoices : List Nat → List Nat → List (List Nat)
  | _, [] => [[]]
  | used, p::ps =>
    (columnChoices used p).flatMap (fun v =>
      (basisChoices (p::used) ps).map (v :: ·))
theorem columnChoices_count (used : List Nat) (p : Nat) :
    (columnChoices used p).length = 2^(freeRows used p).length := by
  simp [columnChoices,binaryChoices_count]
def freeCount : List Nat → List Nat → Nat
  | _, [] => 0
  | used, p::ps => (freeRows used p).length + freeCount (p::used) ps
theorem basisChoices_count (used ps : List Nat) :
    (basisChoices used ps).length = 2^(freeCount used ps) := by
  induction ps generalizing used with
  | nil => rfl
  | cons p ps ih =>
    rw [basisChoices,freeCount,Nat.pow_add]
    have aux : ∀ l : List Nat,
      (l.flatMap (fun v => (basisChoices (p::used) ps).map (v :: ·))).length =
        l.length * (basisChoices (p::used) ps).length := by
      intro l
      induction l with
      | nil => simp
      | cons v vs hv =>
        simp [List.flatMap_cons,hv,Nat.add_mul,Nat.add_comm]
    rw [aux,columnChoices_count,ih]
#print axioms columnChoices_count
#print axioms basisChoices_count
end SignalY.ExtensionIntervalAudit

namespace SignalY.ExtensionIntervalAudit
def laterLess (p : Nat) (ps : List Nat) : Nat :=
  (ps.filter (fun q => q < p)).length
def recursiveInversions : List Nat → Nat
  | [] => 0
  | p::ps => laterLess p ps + recursiveInversions ps
-- At a pivot, the unused lower rows are precisely the smaller future pivots,
-- provided the remaining pivots enumerate the unused rows without duplicates.
theorem freeCount_from_local (used ps : List Nat)
    (h : ∀ i, i < ps.length →
      (freeRows ((ps.take i).reverse ++ used) ps[i]!).length =
        laterLess ps[i]! (ps.drop (i+1))) :
    freeCount used ps = recursiveInversions ps := by
  induction ps generalizing used with
  | nil => rfl
  | cons p ps ih =>
    have h0 := h 0 (by simp)
    simp at h0
    rw [freeCount,recursiveInversions,h0]
    congr 1
    apply ih
    intro i hi
    have hs := h (i+1) (by simp; omega)
    simpa [List.take_succ_cons,List.drop_succ_cons,List.reverse_cons,List.append_assoc] using hs
#print axioms freeCount_from_local
end SignalY.ExtensionIntervalAudit

namespace SignalY.ExtensionIntervalAudit
-- Recover unused lower rows as a set, without a counting assumption.
theorem freeRows_membership (used remaining : List Nat) (p j : Nat)
    (hcover : ∀ k, k < p → k ∈ used ∨ k ∈ remaining)
    (hdisjoint : ∀ k, k ∈ remaining → k ∉ used) :
    j ∈ freeRows used p ↔ j ∈ remaining ∧ j < p := by
  unfold freeRows
  simp only [List.mem_filter, List.mem_range]
  constructor
  · rintro ⟨hj,hn⟩
    rcases hcover j hj with hu | hr
    · have ht := List.contains_iff_mem.mpr hu
      rw [ht] at hn
      exact Bool.noConfusion hn
    · exact ⟨hr,hj⟩
  · rintro ⟨hr,hj⟩
    refine ⟨hj,?_⟩
    cases he : used.contains j with
    | false => rfl
    | true => exact False.elim (hdisjoint j hr (List.contains_iff_mem.mp he))
#print axioms freeRows_membership
end SignalY.ExtensionIntervalAudit
namespace SignalY.ExtensionIntervalAudit
theorem freeRows_cardinality (used remaining : List Nat) (p : Nat)
    (hcover : ∀ k, k < p → k ∈ used ∨ k ∈ remaining)
    (hdisjoint : ∀ k, k ∈ remaining → k ∉ used)
    (hn : remaining.Nodup) :
    (freeRows used p).length = laterLess p remaining := by
  have h1 : (freeRows used p).Nodup := by
    unfold freeRows
    exact List.Nodup.sublist List.filter_sublist List.nodup_range
  have h2 : (remaining.filter (fun q => q < p)).Nodup := List.Nodup.sublist List.filter_sublist hn
  have he : ∀ j, j ∈ freeRows used p ↔ j ∈ remaining.filter (fun q => q < p) := by
    intro j
    rw [freeRows_membership used remaining p j hcover hdisjoint]
    simp
  unfold laterLess
  exact List.Perm.length_eq ((List.perm_ext_iff_of_nodup h1 h2).mpr he)
#print axioms freeRows_cardinality
end SignalY.ExtensionIntervalAudit

namespace SignalY.ExtensionIntervalAudit
-- The retained prefix and remaining permutation partition the original rows.
theorem freeCount_complete (bound : Nat) (used ps : List Nat)
    (hcover : ∀ k, k < bound → k ∈ used ++ ps)
    (hbound : ∀ k, k ∈ ps → k < bound)
    (hn : (used ++ ps).Nodup) :
    freeCount used ps = recursiveInversions ps := by
  induction ps generalizing used with
  | nil => rfl
  | cons p ps ih =>
    have hp : p < bound := hbound p (by simp)
    have hperm : (used ++ p::ps).Perm ((p::used) ++ ps) := by
      simpa using (List.perm_middle (a := p) (l₁ := used) (l₂ := ps))
    have hn' := hperm.nodup hn
    have hparts := List.nodup_append.mp hn
    have htail := List.nodup_cons.mp hparts.2.1
    have hlocal : (freeRows used p).length = laterLess p ps := by
      apply freeRows_cardinality
      · intro k hk
        have h := List.mem_append.mp (hcover k (by omega))
        rcases h with hu | hr
        · exact Or.inl hu
        · rcases List.mem_cons.mp hr with e | ht
          · omega
          · exact Or.inr ht
      · intro k hk hu
        exact hparts.2.2 k hu k (List.mem_cons_of_mem p hk) rfl
      · exact htail.2
    rw [freeCount, recursiveInversions, hlocal]
    congr 1
    apply ih (p::used)
    · intro k hk
      exact hperm.mem_iff.mp (hcover k hk)
    · intro k hk
      exact hbound k (List.mem_cons_of_mem p hk)
    · exact hn'

theorem basis_count_complete (bound : Nat) (ps : List Nat)
    (hcover : ∀ k, k < bound → k ∈ ps)
    (hbound : ∀ k, k ∈ ps → k < bound)
    (hn : ps.Nodup) :
    (basisChoices [] ps).length = 2^(recursiveInversions ps) := by
  rw [basisChoices_count, freeCount_complete bound [] ps]
  · simpa using hcover
  · exact hbound
  · simpa using hn
#print axioms freeCount_complete
#print axioms basis_count_complete
end SignalY.ExtensionIntervalAudit

namespace SignalY.ExtensionIntervalAudit
-- The bitwise affine displacement has a uniquely recoverable coordinate
-- whenever the coordinate has not already been occupied.
theorem column_bit_recovery (v i : Nat) (h : v.testBit i = false) (b : Bool) :
    (if b then v ||| (1 <<< i) else v).testBit i = b := by
  cases b
  · exact h
  · simp [Nat.testBit_or, Nat.testBit_shiftLeft, h]
#print axioms column_bit_recovery
end SignalY.ExtensionIntervalAudit

namespace SignalY.ExtensionIntervalAudit
def setCoordinate (v : Nat) (ib : Nat × Bool) : Nat :=
  if ib.2 then v ||| (1 <<< ib.1) else v
theorem coordinate_other (v i j : Nat) (b : Bool) (h : j ≠ i) :
    (setCoordinate v (i,b)).testBit j = v.testBit j := by
  cases b
  · rfl
  · simp [setCoordinate,Nat.testBit_or,Nat.testBit_shiftLeft,Nat.testBit_one_eq_true_iff_self_eq_zero]; omega
theorem fold_preserves (xs : List (Nat × Bool)) (v j : Nat)
    (h : ∀ x, x ∈ xs → x.1 ≠ j) :
    (xs.foldl setCoordinate v).testBit j = v.testBit j := by
  induction xs generalizing v with
  | nil => rfl
  | cons x xs ih =>
    change (xs.foldl setCoordinate (setCoordinate v x)).testBit j = v.testBit j
    rw [ih (setCoordinate v x) (fun y hy => h y (List.mem_cons_of_mem x hy))]
    exact coordinate_other v x.1 j x.2 (Ne.symm (h x (by simp)))
#print axioms coordinate_other
#print axioms fold_preserves
end SignalY.ExtensionIntervalAudit

namespace SignalY.ExtensionIntervalAudit
theorem fold_coordinate_injective (rows : List Nat) (bs cs : List Bool) (v : Nat)
    (hn : rows.Nodup) (hb : bs.length = rows.length) (hc : cs.length = rows.length)
    (hz : ∀ i, i ∈ rows → v.testBit i = false)
    (he : (rows.zip bs).foldl setCoordinate v = (rows.zip cs).foldl setCoordinate v) :
    bs = cs := by
  induction rows generalizing bs cs v with
  | nil =>
    cases bs <;> cases cs <;> simp_all
  | cons i rows ih =>
    cases bs with
    | nil => simp at hb
    | cons b bs =>
      cases cs with
      | nil => simp at hc
      | cons c cs =>
        have nd := List.nodup_cons.mp hn
        have htail : ∀ (ds : List Bool) (x : Nat × Bool),
            x ∈ rows.zip ds → x.1 ≠ i := by
          intro ds x hx
          have hm : x.1 ∈ rows := by
            have hsub : ∀ (rs : List Nat) (ds : List Bool) (x : Nat × Bool),
                x ∈ rs.zip ds → x.1 ∈ rs := by
              intro rs
              induction rs with
              | nil => simp
              | cons r rs ir =>
                intro ds x hx
                cases ds with
                | nil => simp at hx
                | cons d ds =>
                  simp only [List.zip_cons_cons,List.mem_cons] at hx
                  rcases hx with e | h
                  · subst x
                    exact List.mem_cons_self
                  · exact List.mem_cons_of_mem r (ir ds x h)
            exact hsub rows ds x hx
          intro e
          exact nd.1 (e ▸ hm)
        change (rows.zip bs).foldl setCoordinate (setCoordinate v (i,b)) =
          (rows.zip cs).foldl setCoordinate (setCoordinate v (i,c)) at he
        have hbit := congrArg (fun n : Nat => n.testBit i) he
        rw [fold_preserves _ _ _ (htail bs),fold_preserves _ _ _ (htail cs)] at hbit
        change (if b then v ||| (1 <<< i) else v).testBit i =
          (if c then v ||| (1 <<< i) else v).testBit i at hbit
        rw [column_bit_recovery v i (hz i (by simp)),column_bit_recovery v i (hz i (by simp))] at hbit
        subst c
        have hh : ∀ j, j ∈ rows → (setCoordinate v (i,b)).testBit j = false := by
          intro j hj
          have hne : j ≠ i := by
            intro e
            exact nd.1 (e ▸ hj)
          rw [coordinate_other v i j b hne]
          exact hz j (List.mem_cons_of_mem i hj)
        have ht := ih bs cs (setCoordinate v (i,b)) nd.2 (by simpa using hb) (by simpa using hc) hh he
        subst cs
        rfl
#print axioms fold_coordinate_injective
end SignalY.ExtensionIntervalAudit

namespace SignalY.ExtensionIntervalAudit
theorem column_injective (used : List Nat) (p : Nat) (bs cs : List Bool)
    (hb : bs.length = (freeRows used p).length)
    (hc : cs.length = (freeRows used p).length)
    (he : column p (freeRows used p) bs = column p (freeRows used p) cs) :
    bs = cs := by
  have hn : (freeRows used p).Nodup := by
    unfold freeRows
    exact List.Nodup.sublist List.filter_sublist List.nodup_range
  have hz : ∀ i, i ∈ freeRows used p → (1 <<< p : Nat).testBit i = false := by
    intro i hi
    have hlt : i < p := List.mem_range.mp (List.mem_filter.mp hi).1
    simp [Nat.testBit_shiftLeft, show ¬ p ≤ i by omega]
  exact fold_coordinate_injective (freeRows used p) bs cs (1 <<< p) hn hb hc hz he

theorem columnChoices_nodup (used : List Nat) (p : Nat) :
    (columnChoices used p).Nodup := by
  unfold columnChoices
  have aux : ∀ l : List (List Bool), l.Nodup →
    (∀ bs, bs ∈ l → bs.length = (freeRows used p).length) →
    (l.map (column p (freeRows used p))).Nodup := by
    intro l
    induction l with
    | nil => simp
    | cons bs l ih =>
      intro hn hl
      have h := List.nodup_cons.mp hn
      apply List.nodup_cons.mpr
      refine ⟨?_, ih h.2 (fun cs hm => hl cs (List.mem_cons_of_mem bs hm))⟩
      intro hm
      obtain ⟨cs,hcs,he⟩ := List.mem_map.mp hm
      have eq := column_injective used p cs bs
        (hl cs (List.mem_cons_of_mem bs hcs)) (hl bs (by simp)) he
      exact h.1 (eq ▸ hcs)
  exact aux _ (binaryChoices_nodup _) (fun bs hm => binaryChoices_length _ bs hm)
#print axioms column_injective
#print axioms columnChoices_nodup
end SignalY.ExtensionIntervalAudit

namespace SignalY.ExtensionIntervalAudit
theorem basis_prefix_disjoint (v w : Nat) (xs ys : List (List Nat))
    (hne : v ≠ w) :
    ∀ a, a ∈ xs.map (v :: ·) →
      ∀ b, b ∈ ys.map (w :: ·) → a ≠ b := by
  intro a ha b hb he
  obtain ⟨s,hs,es⟩ := List.mem_map.mp ha
  obtain ⟨t,ht,et⟩ := List.mem_map.mp hb
  have h := List.cons.inj (es.trans (he.trans et.symm))
  exact hne h.1

theorem basis_prefix_nodup (v : Nat) (xs : List (List Nat))
    (h : xs.Nodup) : (xs.map (v :: ·)).Nodup := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have hn := List.nodup_cons.mp h
    apply List.nodup_cons.mpr
    refine ⟨?_, ih hn.2⟩
    intro hm
    obtain ⟨b,hb,he⟩ := List.mem_map.mp hm
    exact hn.1 ((List.cons.inj he).2 ▸ hb)

theorem basis_flatMap_nodup (cols : List Nat) (tails : List (List Nat))
    (hc : cols.Nodup) (ht : tails.Nodup) :
    (cols.flatMap (fun v => tails.map (v :: ·))).Nodup := by
  induction cols with
  | nil => simp
  | cons v cols ih =>
    have hn := List.nodup_cons.mp hc
    rw [List.flatMap_cons]
    apply List.nodup_append.mpr
    refine ⟨basis_prefix_nodup v tails ht, ih hn.2, ?_⟩
    intro a ha b hb
    obtain ⟨w,hw,hm⟩ := List.mem_flatMap.mp hb
    exact basis_prefix_disjoint v w tails tails (fun e => hn.1 (e ▸ hw)) a ha b hm

theorem basisChoices_nodup (used ps : List Nat) :
    (basisChoices used ps).Nodup := by
  induction ps generalizing used with
  | nil => simp [basisChoices]
  | cons p ps ih =>
    rw [basisChoices]
    exact basis_flatMap_nodup _ _ (columnChoices_nodup used p) (ih (p::used))
#print axioms basisChoices_nodup
end SignalY.ExtensionIntervalAudit

namespace SignalY.ExtensionIntervalAudit
def spanVectors : List Nat → List Nat
  | [] => [0]
  | v::vs => let s := spanVectors vs; s ++ s.map (fun x => v ^^^ x)
def spanMask (vs : List Nat) : Nat :=
  (spanVectors vs).foldl (fun m x => m ||| (1 <<< x)) 0
def basisChain (vs : List Nat) : Chain :=
  (spanMask (vs.take 1), spanMask (vs.take 2), spanMask (vs.take 3))
def pivotPermutations : List (List Nat) :=
  (List.range 4).flatMap (fun a => (List.range 4).flatMap (fun b =>
    (List.range 4).flatMap (fun c => (List.range 4).filterMap (fun d =>
      if ([a,b,c,d].eraseDups).length == 4 then some [a,b,c,d] else none))))
def allCanonicalBases : List (List Nat) :=
  pivotPermutations.flatMap (basisChoices [])
def generatedChains : List Chain := allCanonicalBases.map basisChain
theorem generated_chain_count : generatedChains.length = 315 := by native_decide
theorem generated_chain_unique : generatedChains.Nodup := by native_decide
theorem generated_chain_sound :
    generatedChains.all (fun c => maximalChains.contains c) = true := by native_decide
theorem generated_chain_complete :
    maximalChains.all (fun c => generatedChains.contains c) = true := by native_decide
#print axioms generated_chain_count
#print axioms generated_chain_unique
#print axioms generated_chain_sound
#print axioms generated_chain_complete
end SignalY.ExtensionIntervalAudit

namespace SignalY.ExtensionIntervalAudit
def recoverBasis (c : Chain) : Option (List Nat) :=
  allCanonicalBases.find? (fun b => basisChain b == c)
theorem recovery_roundtrip_certificate :
    allCanonicalBases.all (fun b => recoverBasis (basisChain b) == some b) = true := by
  native_decide
theorem carrier_roundtrip_certificate :
    maximalChains.all (fun c => (recoverBasis c).map basisChain == some c) = true := by
  native_decide
theorem recover_basis (b : List Nat) (hb : b ∈ allCanonicalBases) :
    recoverBasis (basisChain b) = some b := by
  have h := List.all_eq_true.mp recovery_roundtrip_certificate b hb
  exact beq_iff_eq.mp h
theorem recover_carrier (c : Chain) (hc : c ∈ maximalChains) :
    (recoverBasis c).map basisChain = some c := by
  have h := List.all_eq_true.mp carrier_roundtrip_certificate c hc
  exact beq_iff_eq.mp h
theorem carrier_injective (a b : List Nat) (ha : a ∈ allCanonicalBases)
    (hb : b ∈ allCanonicalBases) (he : basisChain a = basisChain b) : a = b := by
  have h := congrArg recoverBasis he
  rw [recover_basis a ha, recover_basis b hb] at h
  exact Option.some.inj h
#print axioms recover_basis
#print axioms recover_carrier
#print axioms carrier_injective
end SignalY.ExtensionIntervalAudit

namespace SignalY.ExtensionIntervalAudit
-- Recover from successive carriers, not from the table of complete bases.
def recoverColumn (prev next : Nat) (used : List Nat) : Option Nat :=
  (members next).find? (fun v =>
    !prev.testBit v && used.all (fun p => !v.testBit p))
def recoverDirectAux : List Nat → Nat → List Nat → Option (List Nat)
  | [], _, _ => some []
  | k::ks, prev, used => do
    let v ← recoverColumn prev k used
    let tail ← recoverDirectAux ks k (v.log2 :: used)
    pure (v::tail)
def recoverDirect (c : Chain) : Option (List Nat) :=
  recoverDirectAux [c.1,c.2.1,c.2.2,65535] 1 []
theorem direct_basis_roundtrip :
    allCanonicalBases.all (fun b => recoverDirect (basisChain b) == some b) = true := by native_decide
theorem direct_carrier_roundtrip :
    maximalChains.all (fun c => (recoverDirect c).map basisChain == some c) = true := by native_decide
theorem direct_recover_basis (b : List Nat) (hb : b ∈ allCanonicalBases) :
    recoverDirect (basisChain b) = some b := by
  exact beq_iff_eq.mp (List.all_eq_true.mp direct_basis_roundtrip b hb)
theorem direct_recover_carrier (c : Chain) (hc : c ∈ maximalChains) :
    (recoverDirect c).map basisChain = some c := by
  exact beq_iff_eq.mp (List.all_eq_true.mp direct_carrier_roundtrip c hc)
#print axioms direct_recover_basis
#print axioms direct_recover_carrier
end SignalY.ExtensionIntervalAudit

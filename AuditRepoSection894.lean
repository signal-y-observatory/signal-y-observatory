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
-- Use the verified list reachability directly; no second bitmask architecture.
def reachesAll (n : Nat) (a : Chain) : Bool :=
  let reached := reach maximalChains n [a]
  maximalChains.all (fun b => reached.contains b)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem direct_upper_six : maximalChains.all (reachesAll 6) = true := by native_decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem direct_lower_six : maximalChains.any (fun a => !reachesAll 5 a) = true := by native_decide
theorem diameter_upper (a b : Chain) (ha : a ∈ maximalChains) (hb : b ∈ maximalChains) :
    ∃ k, k ≤ 6 ∧ ValidHistory maximalChains a b k := by
  have h := List.all_eq_true.mp direct_upper_six a ha
  unfold reachesAll at h
  have e := List.all_eq_true.mp h b hb
  exact (bounded_reach_iff maximalChains a b ha 6).mp (List.contains_iff_mem.mp e)
#print axioms diameter_upper
#print axioms direct_lower_six
end SignalY.ExtensionIntervalAudit

namespace SignalY.ExtensionIntervalAudit
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem diameter_lower :
    ∃ a b : Chain, a ∈ maximalChains ∧ b ∈ maximalChains ∧
      (∀ k, k ≤ 5 → ¬ ValidHistory maximalChains a b k) := by
  obtain ⟨a,ha,h⟩ := List.any_eq_true.mp direct_lower_six
  have hf : reachesAll 5 a = false := by
    cases he : reachesAll 5 a <;> simp_all
  unfold reachesAll at hf
  have hn : ¬ ∀ b, b ∈ maximalChains → b ∈ reach maximalChains 5 [a] := by
    intro h
    have ht : maximalChains.all (fun b => (reach maximalChains 5 [a]).contains b) = true :=
      List.all_eq_true.mpr (fun b hb => List.contains_iff_mem.mpr (h b hb))
    rw [ht] at hf
    exact Bool.noConfusion hf
  classical
  have ex : ∃ b, b ∈ maximalChains ∧ b ∉ reach maximalChains 5 [a] := by
    by_cases he : ∃ b, b ∈ maximalChains ∧ b ∉ reach maximalChains 5 [a]
    · exact he
    · exfalso
      apply hn
      intro b hb
      by_cases hr : b ∈ reach maximalChains 5 [a]
      · exact hr
      · exact False.elim (he ⟨b,hb,hr⟩)
  obtain ⟨b,hb,hr⟩ := ex
  refine ⟨a,b,ha,hb,?_⟩
  intro k hk p
  exact hr ((bounded_reach_iff maximalChains a b ha 5).mpr ⟨k,hk,p⟩)

theorem diameter_exact :
    (∀ a b : Chain, a ∈ maximalChains → b ∈ maximalChains →
        ∃ k, k ≤ 6 ∧ ValidHistory maximalChains a b k) ∧
    (∃ a b : Chain, a ∈ maximalChains ∧ b ∈ maximalChains ∧
        ValidHistory maximalChains a b 6 ∧
        ∀ k, k < 6 → ¬ ValidHistory maximalChains a b k) := by
  refine ⟨diameter_upper,?_⟩
  obtain ⟨a,b,ha,hb,hlo⟩ := diameter_lower
  obtain ⟨k,hk,p⟩ := diameter_upper a b ha hb
  have he : k = 6 := by
    by_cases h : k = 6
    · exact h
    · exact False.elim (hlo k (by omega) p)
  subst k
  exact ⟨a,b,ha,hb,p,fun k hk => hlo k (by omega)⟩
#print axioms diameter_lower
#print axioms diameter_exact
end SignalY.ExtensionIntervalAudit

namespace SignalY.ExtensionIntervalAudit
def layerCounts (all : List Chain) : Nat → List Chain → List Nat
  | 0, s => [s.length]
  | n+1, s => s.length :: layerCounts all n (grow all s)
def expectedCumulative : List Nat := [1,7,27,75,155,251,315]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem reference_distribution :
    layerCounts maximalChains 6 [rootChain] = expectedCumulative := by native_decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem uniform_distribution :
    maximalChains.all (fun a => layerCounts maximalChains 6 [a] == expectedCumulative) = true := by native_decide
#print axioms reference_distribution
#print axioms uniform_distribution
end SignalY.ExtensionIntervalAudit

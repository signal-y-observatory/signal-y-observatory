import AuditRepoSection886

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
theorem direct_upper_six : maximalChains.all (reachesAll 6) = true := by
  apply List.all_eq_true.mpr
  intro a ha
  apply List.all_eq_true.mpr
  intro b hb
  exact List.contains_iff_mem.mpr (every_pair_reachable_six a ha b hb)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem direct_lower_six : maximalChains.any (fun a => !reachesAll 5 a) = true := by
  apply List.any_eq_true.mpr
  refine ⟨rootChain,List.contains_iff_mem.mp root_valid,?_⟩
  cases h : reachesAll 5 rootChain with
  | false => rfl
  | true =>
    have hv := (FlagReplay.rootShell_sound 6 (by decide) _ RootDistance.sixthWitness_requires_six.1).1
    have hm := List.contains_iff_mem.mp (List.all_eq_true.mp h _ hv)
    exact False.elim (RootDistance.sixthWitness_exact.2 5 (by decide) hm)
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
theorem reach_valid (a : Chain) (ha : a ∈ maximalChains) (n : Nat) :
    ∀ c ∈ reach maximalChains n [a], c ∈ maximalChains := by
  intro c hc
  obtain ⟨k,hk,h⟩ := (bounded_reach_iff maximalChains a c ha n).mp hc
  exact valid_terminal h

theorem reach_nodup (a : Chain) (n : Nat) : (reach maximalChains n [a]).Nodup := by
  cases n with
  | zero => simp [reach.eq_1]
  | succ n => rw [reach_succ]; exact FlagReplay.maximalChains_nodup.filter _

theorem root_reach_prefix (n : Nat) (hn : n ≤ 6) :
    (reach maximalChains n [rootChain]).Perm (FlagReplay.rootPrefix n) := by
  apply (List.perm_ext_iff_of_nodup (reach_nodup rootChain n) (FlagReplay.prefix_nodup n hn)).mpr
  intro c
  constructor
  · intro hc
    obtain ⟨i,hi,hm⟩ := RootDistance.reach_bound n 0 [rootChain]
      (fun c hc => ⟨0,by omega,hc⟩) c hc
    exact List.mem_flatMap.mpr ⟨i,List.mem_range.mpr (by omega : i < n+1),hm⟩
  · exact fun hc => (FlagReplay.prefix_sound n hn c hc).2

theorem nodup_map_on {α β : Type} (f : α → β) {xs : List α}
    (h : xs.Nodup) (hi : ∀ x ∈ xs, ∀ y ∈ xs, f x = f y → x = y) :
    (xs.map f).Nodup := by
  apply List.pairwise_map.mpr
  apply List.pairwise_iff_forall_sublist.mpr
  intro x y hs he
  have e := hi x (hs.subset (by simp)) y (hs.subset (by simp)) he
  exact (List.pairwise_iff_forall_sublist.mp h hs) e

theorem relabel_reach_perm (e : FlagTransport.Relabeling) (a : Chain)
    (ha : a ∈ maximalChains) (n : Nat) :
    (reach maximalChains n [e.send a]).Perm ((reach maximalChains n [a]).map e.send) := by
  have hon := reach_valid a ha n
  apply (List.perm_ext_iff_of_nodup (reach_nodup _ n)
    (nodup_map_on e.send (reach_nodup a n)
      (fun x hx y hy => e.injectiveOn x (hon x hx) y (hon y hy)))).mpr
  intro c
  constructor
  · intro hc
    have hr := FlagTransport.preimage e c (reach_valid _ (e.valid a ha) n c hc)
    obtain ⟨x,hx,rfl⟩ := hr
    obtain ⟨k,hk,p⟩ := (bounded_reach_iff _ _ _ (e.valid a ha) n).mp hc
    have pull : ∀ {y z j}, ValidHistory maximalChains (e.send a) y j →
        z ∈ maximalChains → e.send z = y → ValidHistory maximalChains a z j := by
      intro y z j q
      induction q generalizing z with
      | nil h =>
        intro hz he
        rw [e.injectiveOn z hz a ha he]
        exact .nil a ha
      | @step u v j q hv huv ih =>
        intro hz he
        obtain ⟨w,hw,ew⟩ := FlagTransport.preimage e u (valid_terminal q)
        apply ValidHistory.step (ih hw ew) hz
        rw [← e.preserves w hw z hz, ew, he]
        exact huv
    exact List.mem_map.mpr ⟨x,(bounded_reach_iff _ _ _ ha n).mpr ⟨k,hk,pull p hx rfl⟩,rfl⟩
  · intro hc
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hc
    exact FlagTransport.reach_transport e n [a] [e.send a]
      (fun z hz => (List.mem_singleton.mp hz).symm ▸ ha)
      (fun z hz => (List.mem_singleton.mp hz).symm ▸ List.mem_singleton_self _) x hx

private theorem layerCounts_eq (n k : Nat) (s : List Chain) :
    layerCounts maximalChains n (reach maximalChains k s) =
      (List.range (n+1)).map (fun i => (reach maximalChains (k+i) s).length) := by
  induction n generalizing k with
  | zero => simp [layerCounts]
  | succ n ih =>
    rw [layerCounts, ← reach_succ, ih, (List.range_succ_eq_map (n := n+1)), List.map_cons, List.map_map]
    congr 1
    apply List.map_congr_left
    intro i _
    simp only [Function.comp_apply, Nat.succ_eq_add_one]
    rw [show k+1+i = k+(i+1) by omega]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem reference_distribution :
    layerCounts maximalChains 6 [rootChain] = expectedCumulative := by
  rw [← reach.eq_1 maximalChains [rootChain], layerCounts_eq]
  change (List.range 7).map (fun i => (reach maximalChains i [rootChain]).length) = _
  have h : (List.range 7).map (fun i => (reach maximalChains i [rootChain]).length) =
      (List.range 7).map (fun i => (FlagReplay.rootPrefix i).length) := by
    apply List.map_congr_left
    intro i hi
    exact (root_reach_prefix i (by have := List.mem_range.mp hi; omega)).length_eq
  rw [h]
  decide

theorem uniform_distribution :
    maximalChains.all (fun a => layerCounts maximalChains 6 [a] == expectedCumulative) = true := by
  apply List.all_eq_true.mpr
  intro a ha
  apply beq_iff_eq.mpr
  obtain ⟨e,he⟩ := FlagTransport.root_orbit_covers a ha
  rw [← he, ← reference_distribution]
  calc
    layerCounts maximalChains 6 [e.send rootChain] =
      (List.range 7).map (fun i => (reach maximalChains i [e.send rootChain]).length) :=
      layerCounts_eq 6 0 [e.send rootChain]
    _ = (List.range 7).map (fun i => (reach maximalChains i [rootChain]).length) := by
      apply List.map_congr_left
      intro i _
      exact (relabel_reach_perm e rootChain (List.contains_iff_mem.mp root_valid) i).length_eq.trans
        (List.length_map _)
    _ = layerCounts maximalChains 6 [rootChain] := (layerCounts_eq 6 0 [rootChain]).symm
#print axioms reference_distribution
#print axioms uniform_distribution
end SignalY.ExtensionIntervalAudit

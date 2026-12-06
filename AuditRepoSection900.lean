import AuditRepoSection894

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
private theorem root_catalogue_perm : maximalChains.Perm (FlagReplay.rootPrefix 6) :=
  (List.perm_ext_iff_of_nodup FlagReplay.maximalChains_nodup (FlagReplay.prefix_nodup 6 (by omega))).mpr
    (fun c => (FlagReplay.root_catalogue c).symm)

private def positionCounts (ps : List (List Nat)) : Bool :=
  ps.all (fun p => positions.contains p) &&
  positions.all (fun p => (ps.filter (· == p)).length == 2^(inversions p))

private theorem positionCounts_perm {ps qs : List (List Nat)} (h : ps.Perm qs) :
    positionCounts ps = positionCounts qs := by
  unfold positionCounts
  have hp : ps.all (fun p => positions.contains p) = qs.all (fun p => positions.contains p) := by
    rw [Bool.eq_iff_iff]
    exact ⟨fun l => List.all_eq_true.mpr (fun p hp => List.all_eq_true.mp l p (h.mem_iff.mpr hp)),
      fun r => List.all_eq_true.mpr (fun p hp => List.all_eq_true.mp r p (h.mem_iff.mp hp))⟩
  rw [hp]
  congr 1
  apply congrArg (fun p => positions.all p)
  funext p
  rw [(h.filter (· == p)).length_eq]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem root_cell_witness :
    positionCounts ((FlagReplay.rootPrefix 6).map (relativePosition rootChain)) = true := by decide

theorem relative_cell_counts : relativeCounts rootChain = true :=
  (positionCounts_perm (root_catalogue_perm.map _)).trans root_cell_witness

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem root_rank_witness (i : Nat) (hi : i < 7) :
    (FlagReplay.rootShell i).all (fun b => inversions (relativePosition rootChain b) == i) = true := by
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem root_rank_eq (i : Nat) (hi : i < 7) (b : Chain)
    (hb : b ∈ FlagReplay.rootShell i) : inversions (relativePosition rootChain b) = i :=
  beq_iff_eq.mp (List.all_eq_true.mp (root_rank_witness i hi) b hb)

private theorem root_rank_min (b : Chain) (hb : b ∈ maximalChains) :
    let n := inversions (relativePosition rootChain b)
    b ∈ reach maximalChains n [rootChain] ∧
      ∀ m < n, b ∉ reach maximalChains m [rootChain] := by
  dsimp
  obtain ⟨i,hi,hm⟩ := FlagReplay.rootShell_covers b hb
  rw [root_rank_eq i hi b hm]
  refine ⟨FlagReplay.shell_reachable i (by omega) b hm,?_⟩
  intro m hmi hr
  obtain ⟨j,hj,hmem⟩ := RootDistance.reach_bound m 0 [rootChain]
    (fun c hc => ⟨0,by omega,hc⟩) b hr
  have e := (root_rank_eq j (by omega) b hmem).symm.trans (root_rank_eq i hi b hm)
  omega

theorem relative_length_reference :
    maximalChains.all (fun b =>
      let n := inversions (relativePosition rootChain b)
      (reach maximalChains n [rootChain]).contains b &&
      (n == 0 || !(reach maximalChains (n-1) [rootChain]).contains b)) = true := by
  apply List.all_eq_true.mpr
  intro b hb
  dsimp
  let n := inversions (relativePosition rootChain b)
  obtain ⟨hr,hm⟩ := root_rank_min b hb
  apply Bool.and_eq_true_iff.mpr
  refine ⟨List.contains_iff_mem.mpr hr, ?_⟩
  apply Bool.or_eq_true_iff.mpr
  by_cases he : n = 0
  · exact Or.inl (beq_iff_eq.mpr he)
  · apply Or.inr
    cases hc : (reach maximalChains (n-1) [rootChain]).contains b with
    | false => rfl
    | true => exact False.elim (hm (n-1) (by omega) (List.contains_iff_mem.mp hc))
theorem relative_position_count : positions.length = 24 := by decide
#print axioms relative_cell_counts
#print axioms relative_length_reference
#print axioms relative_position_count
end SignalY.ExtensionIntervalAudit

namespace SignalY.ExtensionIntervalAudit
private theorem find_congr_on {α : Type} (xs : List α) (p q : α → Bool)
    (h : ∀ x ∈ xs, p x = q x) : xs.find? p = xs.find? q := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.find?_cons, List.find?_cons, h x (by simp),
      ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

private theorem flag_send (f : FlagTransport.LinearCodes) (a : Chain) :
    flag ((FlagTransport.linearRelabeling f).send a) =
      (flag a).map (FlagTransport.imageMask f.send) := by
  change flag (FlagTransport.onRanks (FlagTransport.imageMask f.send) a) = _
  simp [flag,FlagTransport.onRanks,FlagTransport.image_bottom,FlagTransport.image_top]

private theorem flag_send_at (f : FlagTransport.LinearCodes) (a : Chain) (i : Nat)
    (hi : i < 5) :
    (flag ((FlagTransport.linearRelabeling f).send a))[i]! =
      FlagTransport.imageMask f.send (flag a)[i]! := by
  rw [flag_send]
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem relative_send (f : FlagTransport.LinearCodes) (a b : Chain) :
    relativePosition ((FlagTransport.linearRelabeling f).send a) ((FlagTransport.linearRelabeling f).send b)
      = relativePosition a b := by
  unfold relativePosition
  apply List.map_congr_left
  intro i hi
  have hi := List.mem_range.mp hi
  apply congrArg (fun x : Option Nat => x.getD 4)
  apply find_congr_on
  intro j hj
  have hj := List.mem_range.mp hj
  simp only [intersectionRank,flag_send_at f a (i+1) (by omega),flag_send_at f a i (by omega),
    flag_send_at f b (j+1) (by omega), ← FlagTransport.image_meet,FlagTransport.image_rank] <;> rfl

theorem relative_cells_all :
    maximalChains.all relativeCounts = true := by
  apply List.all_eq_true.mpr
  intro a ha
  obtain ⟨f,hf⟩ := FlagTransport.root_linear_orbit a ha
  let e := FlagTransport.linearRelabeling f
  have hp : maximalChains.Perm (maximalChains.map e.send) := by
    apply (List.perm_ext_iff_of_nodup FlagReplay.maximalChains_nodup
      (nodup_map_on e.send FlagReplay.maximalChains_nodup e.injectiveOn)).mpr
    intro c
    exact ⟨fun hc => List.mem_map.mpr (FlagTransport.preimage e c hc),
      fun hc => by obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hc; exact e.valid x hx⟩
  change positionCounts (maximalChains.map (relativePosition a)) = true
  rw [← hf,positionCounts_perm (hp.map _), List.map_map]
  have he : maximalChains.map (relativePosition (e.send rootChain) ∘ e.send) =
      maximalChains.map (relativePosition rootChain) :=
    List.map_congr_left (fun b _ => relative_send f rootChain b)
  rw [he]
  exact relative_cell_counts

-- Recover distance using local changes rather than repeating all-pairs BFS.
def relativeLocal (a : Chain) : Bool :=
  let cs := maximalChains.map (fun b => (b,inversions (relativePosition a b)))
  cs.all (fun (b,n) =>
    (n == 0) == (a == b) &&
    (n == 0 || cs.any (fun (c,m) => adjacent b c && m+1 == n)) &&
    cs.all (fun (c,m) =>
      !adjacent b c || (m <= n+1 && n <= m+1)))
private theorem root_local_zero (b : Chain) (hb : b ∈ maximalChains) :
    inversions (relativePosition rootChain b) = 0 ↔ rootChain = b := by
  constructor
  · intro h
    have hr := (root_rank_min b hb).1
    rw [h,reach.eq_1] at hr
    exact (List.mem_singleton.mp hr).symm
  · rintro rfl
    exact root_rank_eq 0 (by decide) _ (by simp [FlagReplay.rootShell])

private theorem root_local_down (b : Chain) (hb : b ∈ maximalChains)
    (h : 0 < inversions (relativePosition rootChain b)) :
    ∃ c ∈ maximalChains, adjacent b c = true ∧
      inversions (relativePosition rootChain c) + 1 = inversions (relativePosition rootChain b) := by
  let n := inversions (relativePosition rootChain b)
  obtain ⟨hr,hm⟩ := root_rank_min b hb
  have hn : n-1+1 = n := by omega
  change b ∈ reach maximalChains n [rootChain] at hr
  rw [← hn,reach_succ] at hr
  rcases Bool.or_eq_true_iff.mp (List.mem_filter.mp hr).2 with he | he
  · exact False.elim (hm (n-1) (by omega) (List.contains_iff_mem.mp he))
  · obtain ⟨c,hc,he⟩ := List.any_eq_true.mp he
    have hvc := reach_valid _ (List.contains_iff_mem.mp root_valid) _ c hc
    obtain ⟨i,hi,hs⟩ := FlagReplay.rootShell_covers b hb
    obtain ⟨j,hj,ht⟩ := FlagReplay.rootShell_covers c hvc
    have ei := root_rank_eq i hi b hs
    have ej := root_rank_eq j hj c ht
    have hl := (RootDistance.no_shell_skip j i hj hi c b ht hs he).1
    have hk : j ≤ n-1 := by
      by_cases hz : j ≤ n-1
      · exact hz
      · exact False.elim ((root_rank_min c hvc).2 (n-1) (by omega) hc)
    exact ⟨c,hvc,(adjacency_symmetric b c).trans he,by omega⟩

private theorem root_local_step (b c : Chain) (hb : b ∈ maximalChains) (hc : c ∈ maximalChains)
    (h : adjacent b c = true) :
    inversions (relativePosition rootChain c) ≤ inversions (relativePosition rootChain b)+1 ∧
    inversions (relativePosition rootChain b) ≤ inversions (relativePosition rootChain c)+1 := by
  obtain ⟨i,hi,hs⟩ := FlagReplay.rootShell_covers b hb
  obtain ⟨j,hj,ht⟩ := FlagReplay.rootShell_covers c hc
  rw [root_rank_eq i hi b hs,root_rank_eq j hj c ht]
  exact RootDistance.no_shell_skip i j hi hj b c hs ht h

theorem relative_local_all :
    maximalChains.all relativeLocal = true := by
  apply List.all_eq_true.mpr
  intro a ha
  obtain ⟨f,hf⟩ := FlagTransport.root_linear_orbit a ha
  let e := FlagTransport.linearRelabeling f
  unfold relativeLocal
  apply List.all_eq_true.mpr
  intro p hp
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hp
  obtain ⟨b,hb,rfl⟩ := FlagTransport.preimage e z hz
  rw [← hf]
  dsimp only
  change (((_ == 0) == (e.send rootChain == e.send b)) && _ && _) = true
  have rp (x : Chain) : relativePosition (e.send rootChain) (e.send x) = relativePosition rootChain x :=
    relative_send f rootChain x
  rw [rp b]
  apply Bool.and_eq_true_iff.mpr
  refine ⟨Bool.and_eq_true_iff.mpr ⟨?_,?_⟩,?_⟩
  · apply beq_iff_eq.mpr
    rw [Bool.eq_iff_iff]
    simp only [beq_iff_eq]
    exact (root_local_zero b hb).trans ⟨congrArg e.send,
      e.injectiveOn rootChain (List.contains_iff_mem.mp root_valid) b hb⟩
  · apply Bool.or_eq_true_iff.mpr
    by_cases h : inversions (relativePosition rootChain b) = 0
    · exact Or.inl (beq_iff_eq.mpr h)
    · apply Or.inr
      obtain ⟨c,hc,he,hr⟩ := root_local_down b hb (by omega)
      apply List.any_eq_true.mpr
      refine ⟨_,List.mem_map.mpr ⟨e.send c,e.valid c hc,rfl⟩,?_⟩
      rw [e.preserves b hb c hc,rp c,he,hr]
      simp
  · apply List.all_eq_true.mpr
    intro q hq
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hq
    obtain ⟨c,hc,rfl⟩ := FlagTransport.preimage e w hw
    rw [e.preserves b hb c hc,rp c]
    cases h : adjacent b c with
    | false => rfl
    | true =>
      have hs := root_local_step b c hb hc h
      simp [hs.1, hs.2]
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

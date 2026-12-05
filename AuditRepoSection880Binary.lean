import SignalY.AffineLockedLattice
namespace SignalY.ExtensionIntervalAudit

-- Finite binary residue model: bit i records membership of vector i in F_2^4.
def vectors : List Nat := List.range 16
def members (s : Nat) : List Nat := vectors.filter (fun i => s.testBit i)
def subgroup (s : Nat) : Bool :=
  s.testBit 0 && (members s).all (fun a => (members s).all (fun b => s.testBit (a ^^^ b)))
def subgroups : List Nat := (List.range 65536).filter subgroup
def merge (s t : Nat) : Nat :=
  (members s).foldl (fun acc a =>
    (members t).foldl (fun acc b => acc ||| (1 <<< (a ^^^ b))) acc) 0
def dimension (s : Nat) : Nat := Nat.log2 (members s).length
def dimIdentity (s t : Nat) : Bool :=
  dimension (merge s t) + dimension (s &&& t) == dimension s + dimension t

end SignalY.ExtensionIntervalAudit

namespace SignalY.ExtensionIntervalAudit.ReducedOrbit

def pivotPatterns : List Nat → List (List Nat)
  | [] => [[]]
  | p :: ps => let t := pivotPatterns ps; t ++ t.map (p :: ·)

def rowOptions (pivots : List Nat) (p : Nat) : List Nat :=
  (List.range 16).filter fun row =>
    decide (2^p ≤ row ∧ row < 2^(p+1)) &&
      pivots.all (fun q => decide (q = p) || !(row.testBit q))

def rowsFor (pivots : List Nat) : List Nat → List (List Nat)
  | [] => [[]]
  | p::ps =>
      (rowOptions pivots p).flatMap fun row => (rowsFor pivots ps).map (row :: ·)

def bases : List (List Nat) :=
  (pivotPatterns (List.range 4)).flatMap fun ps => rowsFor ps ps

def spanVectors : List Nat → List Nat
  | [] => [0]
  | v :: vs => let sub := spanVectors vs; sub ++ sub.map (v ^^^ ·)

def spanMask (basis : List Nat) : Nat :=
  (spanVectors basis).foldl (fun mask v => mask ||| (1 <<< v)) 0

def catalogue : List Nat := bases.map spanMask

def maskPivots (s : Nat) : List Nat :=
  (List.range 4).filter fun p =>
    (members s).any fun v => decide (2^p ≤ v ∧ v < 2^(p+1))

def recoverBasis (s : Nat) : List Nat :=
  let ps := maskPivots s
  ps.filterMap fun p =>
    (members s).find? fun v => v.testBit p &&
      ps.all (fun q => decide (q = p) || !(v.testBit q))

theorem rank_counts :
    (List.range 5).map (fun k => (bases.filter (fun b => b.length == k)).length) =
      [1,15,35,15,1] := by decide

theorem catalogue_count : catalogue.length = 67 := by decide

set_option maxRecDepth 8192 in
private theorem basis_unique : bases.Nodup := by decide

set_option maxRecDepth 8192 in
private theorem recover_check :
    bases.all (fun b => recoverBasis (spanMask b) == b) = true := by decide

theorem recover_reduced_basis (b : List Nat) (h : b ∈ bases) :
    recoverBasis (spanMask b) = b :=
  beq_iff_eq.mp (List.all_eq_true.mp recover_check b h)

theorem span_mask_injective (a b : List Nat) (ha : a ∈ bases) (hb : b ∈ bases)
    (h : spanMask a = spanMask b) : a = b :=
  (recover_reduced_basis a ha).symm.trans
    ((congrArg recoverBasis h).trans (recover_reduced_basis b hb))

theorem catalogue_unique : catalogue.Nodup := by
  unfold catalogue
  apply List.pairwise_map.mpr
  exact basis_unique.imp_of_mem (fun ha hb hne he => hne (span_mask_injective _ _ ha hb he))

set_option maxRecDepth 8192 in
private theorem sound_check :
    catalogue.all (fun s => decide (s < 65536) && subgroup s) = true := by decide

theorem catalogue_sound (s : Nat) (hs : s ∈ catalogue) : s ∈ subgroups := by
  have h := List.all_eq_true.mp sound_check s hs
  have hc : s < 65536 ∧ subgroup s = true := by simpa only [Bool.and_eq_true, decide_eq_true_eq] using h
  exact List.mem_filter.mpr ⟨List.mem_range.mpr hc.1, hc.2⟩

-- Only semantic coverage of the original masks is still needed.
theorem binary_subgroup_count_from_coverage
    (coverage : ∀ s, s ∈ subgroups → s ∈ catalogue) :
    subgroups.length = 67 := by
  have hsub : subgroups.Nodup := (List.nodup_range (n := 65536)).filter _
  exact ((List.perm_ext_iff_of_nodup hsub catalogue_unique).mpr
    (fun s => ⟨coverage s, catalogue_sound s⟩)).length_eq.trans catalogue_count

#print axioms rank_counts
#print axioms catalogue_count
#print axioms recover_reduced_basis
#print axioms catalogue_unique
#print axioms catalogue_sound
#print axioms binary_subgroup_count_from_coverage

private def checkedMasks : List Nat := [1, 257, 513, 1025, 2049, 4097, 8193, 16385, 32769, 17, 33, 65, 129, 4369, 8721, 17425, 34833, 8481, 4641, 33825, 18465, 16705, 33345, 5185, 10305, 33153, 17025, 9345, 6273, 5, 9, 1285, 2565, 20485, 40965, 2313, 1545, 36873, 24585, 85, 165, 153, 105, 21845, 43605, 42405, 23205, 39321, 26265, 26985, 38505, 3, 771, 3075, 12291, 49155, 51, 195, 13107, 52275, 50115, 15555, 15, 3855, 61455, 255, 65535]
private theorem catalogue_eq_witness : catalogue = checkedMasks := by decide

def adjoin (s v : Nat) : Nat :=
  (members s).foldl (fun m a => m ||| (1 <<< (a ^^^ v))) s

-- The finite transition check is on generated bases' carriers and single
-- vectors. It never ranges over the space of possible subgroup masks.
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem closed_witness :
    checkedMasks.all (fun s => vectors.all (fun v => checkedMasks.contains (adjoin s v))) = true := by
  decide

theorem catalogue_adjoin (r v : Nat) (hr : r ∈ catalogue) (hv : v ∈ vectors) :
    adjoin r v ∈ catalogue := by
  rw [catalogue_eq_witness] at hr ⊢
  exact List.contains_iff_mem.mp (List.all_eq_true.mp (List.all_eq_true.mp closed_witness _ hr) _ hv)

private theorem fold_adjoin_bit (l : List Nat) (s v k : Nat) :
    (l.foldl (fun m a => m ||| (1 <<< (a ^^^ v))) s).testBit k =
      (s.testBit k || l.any (fun a => a ^^^ v == k)) := by
  induction l generalizing s with
  | nil => simp
  | cons a t ih =>
    rw [List.foldl_cons, ih, Nat.testBit_or, Nat.shiftLeft_eq, Nat.one_mul,
      Nat.testBit_two_pow, List.any_cons, Bool.or_assoc, Bool.beq_eq_decide_eq]

theorem adjoin_bit (s v k : Nat) :
    (adjoin s v).testBit k = (s.testBit k || (members s).any (fun a => a ^^^ v == k)) :=
  fold_adjoin_bit _ _ _ _

private theorem member_of_bit (s k : Nat) (h : k ∈ vectors) (hb : s.testBit k = true) :
    k ∈ members s := List.mem_filter.mpr ⟨h,hb⟩

private theorem subgroup_zero (s : Nat) (hs : subgroup s = true) :
    s.testBit 0 = true := (Bool.and_eq_true_iff.mp hs).1

private theorem subgroup_closed (s a v : Nat) (hs : subgroup s = true)
    (ha : a ∈ members s) (hv : v ∈ members s) :
    s.testBit (a ^^^ v) = true :=
  List.all_eq_true.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp hs).2 a ha) v hv

private def Below (a b : Nat) : Prop := ∀ k, a.testBit k = true → b.testBit k = true

private theorem adjoin_mono (s v : Nat) : Below s (adjoin s v) := by
  intro k h
  simp [adjoin_bit, h]

private theorem adjoin_contains (s v : Nat) (hz : s.testBit 0 = true) :
    (adjoin s v).testBit v = true := by
  rw [adjoin_bit, Bool.or_eq_true]
  exact Or.inr (List.any_eq_true.mpr ⟨0, member_of_bit s 0 (by decide) hz, by simp⟩)

private theorem adjoin_below (r s v : Nat) (hs : subgroup s = true)
    (hr : Below r s) (hv : v ∈ members s) : Below (adjoin r v) s := by
  intro k hk
  rw [adjoin_bit, Bool.or_eq_true] at hk
  rcases hk with hk | hk
  · exact hr k hk
  · obtain ⟨a,ha,he⟩ := List.any_eq_true.mp hk
    have haa := List.mem_filter.mp ha
    have he' := beq_iff_eq.mp he
    exact he' ▸ subgroup_closed s a v hs (member_of_bit s a haa.1 (hr _ haa.2)) hv

private theorem seed_below (s : Nat) (hz : s.testBit 0 = true) : Below 1 s := by
  intro k hk
  change (2^0 : Nat).testBit k = true at hk
  have he : 0 = k := of_decide_eq_true (Nat.testBit_two_pow ▸ hk)
  exact he ▸ hz

private theorem fold_retains (l : List Nat) (r : Nat) : Below r (l.foldl adjoin r) := by
  induction l generalizing r with
  | nil => intro k h; exact h
  | cons v l ih =>
    intro k h
    exact ih (adjoin r v) k (adjoin_mono r v k h)

private theorem fold_members (l : List Nat) (r : Nat) (hz : r.testBit 0 = true) :
    ∀ k ∈ l, (l.foldl adjoin r).testBit k = true := by
  induction l generalizing r with
  | nil => intro k h; exact False.elim (List.not_mem_nil h)
  | cons v l ih =>
    intro k hk
    rcases List.mem_cons.mp hk with rfl | hk
    · exact fold_retains l (adjoin r k) k (adjoin_contains r k hz)
    · exact ih _ (adjoin_mono r v 0 hz) k hk

private theorem fold_below (l : List Nat) (r s : Nat) (hs : subgroup s = true)
    (hr : Below r s) (hl : ∀ v ∈ l, v ∈ members s) : Below (l.foldl adjoin r) s := by
  induction l generalizing r with
  | nil => exact hr
  | cons v l ih =>
    exact ih _ (adjoin_below r s v hs hr (hl v (by simp)))
      (fun x hx => hl x (by simp [hx]))

private theorem fold_catalogue (l : List Nat) (r : Nat) (hr : r ∈ catalogue)
    (hl : ∀ v ∈ l, v ∈ vectors) : l.foldl adjoin r ∈ catalogue := by
  induction l generalizing r with
  | nil => exact hr
  | cons v l ih =>
    exact ih _ (catalogue_adjoin r v hr (hl v (by simp)))
      (fun x hx => hl x (by simp [hx]))

theorem catalogue_covers (s : Nat) (hs : s ∈ subgroups) : s ∈ catalogue := by
  have hc := List.mem_filter.mp hs
  have hwidth : s < 65536 := List.mem_range.mp hc.1
  let recovered := (members s).foldl adjoin 1
  have hRec : recovered ∈ catalogue :=
    fold_catalogue (members s) 1 (by decide) (fun _ h => (List.mem_filter.mp h).1)
  have hBelow : Below recovered s :=
    fold_below (members s) 1 s hc.2 (seed_below s (subgroup_zero s hc.2)) (fun _ h => h)
  have hAbove : Below s recovered := by
    intro k hk
    have hk' : k < 16 := by
      by_cases h : k < 16
      · exact h
      · have hpow : 2^16 ≤ 2^k := Nat.pow_le_pow_right (by decide) (by omega)
        have he := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hwidth hpow)
        exact False.elim (Bool.false_ne_true (he.symm.trans hk))
    exact fold_members (members s) 1 (by decide) k
      (member_of_bit s k (List.mem_range.mpr hk') hk)
  have he : recovered = s := by
    apply Nat.eq_of_testBit_eq
    intro i
    cases h : recovered.testBit i
    · cases h' : s.testBit i
      · rfl
      · exact False.elim (by have hb := hAbove i h'; simp [h] at hb)
    · exact (hBelow i h).symm
  exact he ▸ hRec

theorem binary_subgroup_count_recovered : subgroups.length = 67 :=
  binary_subgroup_count_from_coverage catalogue_covers

#print axioms catalogue_adjoin
#print axioms catalogue_covers
#print axioms binary_subgroup_count_recovered
-- The head row sets its pivot and all remaining rows clear it.
def clearPivots : List Nat → Bool
  | [] => true
  | v::vs =>
    (v.testBit v.log2 && vs.all (fun w => !(w.testBit v.log2))) && clearPivots vs

private theorem clearPivots_checked : bases.all clearPivots = true := by decide

private theorem span_clears (vs : List Nat) (p : Nat)
    (h : ∀ x ∈ vs, x.testBit p = false) :
    ∀ x ∈ spanVectors vs, x.testBit p = false := by
  induction vs with
  | nil =>
    intro x hx
    have he : x = 0 := by simpa only [spanVectors, List.mem_singleton] using hx
    subst x
    exact Nat.zero_testBit p
  | cons v vs ih =>
    intro x hx
    rw [spanVectors] at hx
    have hv := h v (by simp)
    have ht := ih (fun y hy => h y (List.mem_cons.mpr (Or.inr hy)))
    rcases List.mem_append.mp hx with hx | hx
    · exact ht x hx
    · obtain ⟨y, hy, he⟩ := List.mem_map.mp hx
      rw [← he, Nat.testBit_xor, hv, ht y hy]
      rfl

private theorem xor_left_cancel (v a b : Nat) (h : v ^^^ a = v ^^^ b) : a = b := by
  have he := congrArg (v ^^^ ·) h
  simpa only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] using he

theorem span_nodup (vs : List Nat) (h : clearPivots vs = true) : (spanVectors vs).Nodup := by
  induction vs with
  | nil => simp [spanVectors]
  | cons v vs ih =>
    have hc : (v.testBit v.log2 = true ∧ vs.all (fun w => !(w.testBit v.log2)) = true) ∧
        clearPivots vs = true := by simpa only [clearPivots, Bool.and_eq_true_iff] using h
    have hz : ∀ x ∈ spanVectors vs, x.testBit v.log2 = false := by
      apply span_clears
      intro x hx
      simpa only [Bool.not_eq_true'] using List.all_eq_true.mp hc.1.2 x hx
    have hd := ih hc.2
    rw [spanVectors]
    apply List.nodup_append.mpr
    refine ⟨hd, List.pairwise_map.mpr (hd.imp (fun hn he => hn (xor_left_cancel v _ _ he))), ?_⟩
    intro x hx z hz'
    obtain ⟨y,hy,hyz⟩ := List.mem_map.mp hz'
    intro he
    have hBit := congrArg (fun n : Nat => n.testBit v.log2) (he.trans hyz.symm)
    simp only [hz x hx, Nat.testBit_xor, hc.1.1, hz y hy] at hBit
    contradiction

theorem span_length (vs : List Nat) : (spanVectors vs).length = 2^vs.length := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    simp only [spanVectors, List.length_append, List.length_map, List.length_cons, ih, Nat.pow_succ]
    omega

private theorem width_of_basis (b : List Nat) (hb : b ∈ bases) : spanMask b < 65536 :=
  List.mem_range.mp (List.mem_filter.mp (catalogue_sound _ (List.mem_map.mpr ⟨b,hb,rfl⟩))).1

private theorem mask_test (xs : List Nat) (acc k : Nat) :
    (xs.foldl (fun a x => a ||| (1 <<< x)) acc).testBit k =
      (acc.testBit k || xs.any (fun x => x == k)) := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, ih, Nat.testBit_or, Nat.shiftLeft_eq, Nat.one_mul,
      Nat.testBit_two_pow, List.any_cons, Bool.or_assoc, Bool.beq_eq_decide_eq]

theorem spanMask_bit_iff (b : List Nat) (k : Nat) :
    (spanMask b).testBit k = true ↔ k ∈ spanVectors b := by
  rw [spanMask, mask_test, Nat.zero_testBit, Bool.false_or, List.any_eq_true]
  constructor
  · rintro ⟨a, ha, h⟩
    exact (beq_iff_eq.mp h) ▸ ha
  · intro h
    exact ⟨k, h, beq_self_eq_true _⟩

theorem span_members_perm (b : List Nat) (hb : b ∈ bases) :
    (members (spanMask b)).Perm (spanVectors b) := by
  have hMembers : (members (spanMask b)).Nodup := (List.nodup_range (n := 16)).filter _
  have hSpan := span_nodup b (List.all_eq_true.mp clearPivots_checked b hb)
  apply (List.perm_ext_iff_of_nodup hMembers hSpan).mpr
  intro k
  constructor
  · intro h
    exact (spanMask_bit_iff b k).mp (List.mem_filter.mp h).2
  · intro h
    have ht := (spanMask_bit_iff b k).mpr h
    have hk : k < 16 := by
      by_cases e : k < 16
      · exact e
      · have hw : 2^16 ≤ 2^k := Nat.pow_le_pow_right (by decide) (by omega)
        have hfalse := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (width_of_basis b hb) hw)
        exact False.elim (Bool.false_ne_true (hfalse.symm.trans ht))
    exact List.mem_filter.mpr ⟨List.mem_range.mpr hk, ht⟩

theorem basis_cardinality (b : List Nat) (hb : b ∈ bases) :
    (members (spanMask b)).length = 2^b.length :=
  (span_members_perm b hb).length_eq.trans (span_length b)

theorem basis_rank (b : List Nat) (hb : b ∈ bases) :
    dimension (spanMask b) = b.length := by
  unfold dimension
  rw [basis_cardinality b hb, Nat.log2_two_pow]

theorem subgroup_cardinality (s : Nat) (hs : s ∈ subgroups) :
    (members s).length = 2 ^ dimension s := by
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp (catalogue_covers s hs)
  rw [basis_rank b hb]
  exact basis_cardinality b hb

#print axioms span_nodup
#print axioms span_members_perm
#print axioms basis_rank
#print axioms subgroup_cardinality

end SignalY.ExtensionIntervalAudit.ReducedOrbit

namespace SignalY.ExtensionIntervalAudit

theorem binary_subgroup_count : subgroups.length = 67 :=
  ReducedOrbit.binary_subgroup_count_recovered

#print axioms binary_subgroup_count
theorem binary_size_certificate :
    subgroups.all (fun s => (members s).length == 2 ^ dimension s) = true :=
  List.all_eq_true.mpr (fun s hs => beq_iff_eq.mpr (ReducedOrbit.subgroup_cardinality s hs))

#print axioms binary_size_certificate
end SignalY.ExtensionIntervalAudit

namespace SignalY.ExtensionIntervalAudit.BinaryDimension

theorem member_width {s x : Nat} (h : x ∈ members s) : x < 16 :=
  List.mem_range.mp (List.mem_filter.mp h).1

theorem member_bit {s x : Nat} (h : x ∈ members s) : s.testBit x = true :=
  (List.mem_filter.mp h).2

theorem mem_of_bit {s x : Nat} (h : x < 16) (hb : s.testBit x = true) :
    x ∈ members s := List.mem_filter.mpr ⟨List.mem_range.mpr h, hb⟩

theorem zero_mem {s : Nat} (hs : s ∈ subgroups) : 0 ∈ members s :=
  mem_of_bit (by decide) (Bool.and_eq_true_iff.mp (List.mem_filter.mp hs).2).1

theorem add_mem {s x y : Nat} (hs : s ∈ subgroups)
    (hx : x ∈ members s) (hy : y ∈ members s) : x ^^^ y ∈ members s :=
  mem_of_bit (Nat.xor_lt_two_pow (n := 4) (member_width hx) (member_width hy))
    (List.all_eq_true.mp
      (List.all_eq_true.mp (Bool.and_eq_true_iff.mp (List.mem_filter.mp hs).2).2 x hx) y hy)

private theorem project_bit (xs : List Nat) (a m k : Nat) :
    (xs.foldl (fun acc b => acc ||| (1 <<< (a ^^^ b))) m).testBit k =
      (m.testBit k || xs.any (fun b => a ^^^ b == k)) := by
  induction xs generalizing m with
  | nil => simp
  | cons b xs ih =>
    rw [List.foldl_cons, ih, Nat.testBit_or, Nat.shiftLeft_eq, Nat.one_mul,
      Nat.testBit_two_pow, List.any_cons, Bool.or_assoc, Bool.beq_eq_decide_eq]

private theorem merge_fold_bit (xs ys : List Nat) (m k : Nat) :
    (xs.foldl (fun acc a =>
      ys.foldl (fun acc b => acc ||| (1 <<< (a ^^^ b))) acc) m).testBit k =
      (m.testBit k || xs.any (fun a => ys.any (fun b => a ^^^ b == k))) := by
  induction xs generalizing m with
  | nil => simp
  | cons a xs ih =>
    rw [List.foldl_cons, ih, project_bit, List.any_cons, Bool.or_assoc]

private theorem merge_bit_iff (s t k : Nat) :
    (merge s t).testBit k = true ↔
      ∃ a ∈ members s, ∃ b ∈ members t, a ^^^ b = k := by
  change ((members s).foldl (fun acc a =>
    (members t).foldl (fun acc b => acc ||| (1 <<< (a ^^^ b))) acc) 0).testBit k = true ↔ _
  simp only [merge_fold_bit, Nat.zero_testBit, Bool.false_or, List.any_eq_true, beq_iff_eq]

theorem merge_member (s t k : Nat) :
    k ∈ members (merge s t) ↔ ∃ a ∈ members s, ∃ b ∈ members t, a ^^^ b = k := by
  constructor
  · intro hk
    exact (merge_bit_iff s t k).mp (member_bit hk)
  · rintro ⟨a,ha,b,hb,rfl⟩
    exact mem_of_bit (Nat.xor_lt_two_pow (n := 4) (member_width ha) (member_width hb))
      ((merge_bit_iff s t _).mpr ⟨a,ha,b,hb,rfl⟩)

theorem meet_member (s t k : Nat) :
    k ∈ members (s &&& t) ↔ k ∈ members s ∧ k ∈ members t := by
  simp only [members, List.mem_filter, Nat.testBit_and, Bool.and_eq_true_iff]
  grind

private theorem subgroups_intro (s : Nat) (hw : s < 65536) (h0 : 0 ∈ members s)
    (hadd : ∀ a ∈ members s, ∀ b ∈ members s, a ^^^ b ∈ members s) :
    s ∈ subgroups := by
  apply List.mem_filter.mpr
  refine ⟨List.mem_range.mpr hw, ?_⟩
  exact Bool.and_eq_true_iff.mpr ⟨member_bit h0,
    List.all_eq_true.mpr (fun a ha =>
      List.all_eq_true.mpr (fun b hb => member_bit (hadd a ha b hb)))⟩

theorem merge_subgroup (s t : Nat) (hs : s ∈ subgroups) (ht : t ∈ subgroups) :
    merge s t ∈ subgroups := by
  have hw : merge s t < 65536 := by
    by_cases h : merge s t < 65536
    · exact h
    · have hge : merge s t ≥ 2^16 := by omega
      obtain ⟨i,hi,hb⟩ := Nat.exists_ge_and_testBit_of_ge_two_pow hge
      obtain ⟨a,ha,b,hb',he⟩ := (merge_bit_iff s t i).mp hb
      have hv : a ^^^ b < 16 := Nat.xor_lt_two_pow (n := 4) (member_width ha) (member_width hb')
      omega
  refine subgroups_intro _ hw ((merge_member s t 0).mpr ⟨0,zero_mem hs,0,zero_mem ht,rfl⟩) ?_
  intro a ha b hb
  obtain ⟨x,hx,y,hy,rfl⟩ := (merge_member s t a).mp ha
  obtain ⟨u,hu,v,hv,rfl⟩ := (merge_member s t b).mp hb
  exact (merge_member s t _).mpr ⟨x ^^^ u, add_mem hs hx hu,
    y ^^^ v, add_mem ht hy hv, by ac_rfl⟩

theorem meet_subgroup (s t : Nat) (hs : s ∈ subgroups) (ht : t ∈ subgroups) :
    s &&& t ∈ subgroups := by
  have hw : s < 65536 := List.mem_range.mp (List.mem_filter.mp hs).1
  refine subgroups_intro _ (Nat.lt_of_le_of_lt Nat.and_le_left hw)
    ((meet_member s t 0).mpr ⟨zero_mem hs, zero_mem ht⟩) ?_
  intro a ha b hb
  obtain ⟨has,hat⟩ := (meet_member s t a).mp ha
  obtain ⟨hbs,hbt⟩ := (meet_member s t b).mp hb
  exact (meet_member s t _).mpr ⟨add_mem hs has hbs, add_mem ht hat hbt⟩

#print axioms merge_member
#print axioms meet_member
#print axioms merge_subgroup
#print axioms meet_subgroup

def cross (xs ys : List Nat) : List (Nat × Nat) :=
  xs.flatMap (fun x => ys.map (fun y => (x,y)))

theorem cross_mem (xs ys : List Nat) (p : Nat × Nat) :
    p ∈ cross xs ys ↔ p.1 ∈ xs ∧ p.2 ∈ ys := by
  rcases p with ⟨a,b⟩
  constructor
  · intro h
    obtain ⟨x,hx,h⟩ := List.mem_flatMap.mp h
    obtain ⟨y,hy,he⟩ := List.mem_map.mp h
    cases he
    exact ⟨hx,hy⟩
  · rintro ⟨ha,hb⟩
    exact List.mem_flatMap.mpr ⟨_,ha,List.mem_map.mpr ⟨_,hb,rfl⟩⟩

theorem cross_length (xs ys : List Nat) : (cross xs ys).length = xs.length * ys.length := by
  induction xs with
  | nil => simp [cross]
  | cons a xs ih =>
    change ((ys.map (fun y => (a,y))) ++ cross xs ys).length = (xs.length + 1) * ys.length
    rw [List.length_append, List.length_map, ih, Nat.add_mul, Nat.one_mul, Nat.add_comm]

theorem cross_nodup (xs ys : List Nat) (hx : xs.Nodup) (hy : ys.Nodup) :
    (cross xs ys).Nodup := by
  induction xs with
  | nil => simp [cross]
  | cons a xs ih =>
    have hx' := List.nodup_cons.mp hx
    change ((ys.map (fun y => (a,y))) ++ cross xs ys).Nodup
    apply List.nodup_append.mpr
    refine ⟨List.pairwise_map.mpr (hy.imp (fun hn he => hn (congrArg Prod.snd he))), ih hx'.2, ?_⟩
    intro p hp q hq he
    obtain ⟨y,_,hyq⟩ := List.mem_map.mp hp
    have e : a = q.1 := congrArg Prod.fst (hyq.trans he)
    exact hx'.1 (e.symm ▸ ((cross_mem xs ys q).mp hq).1)

theorem members_nodup (s : Nat) : (members s).Nodup :=
  (List.nodup_range (n := 16)).filter _

private theorem section_exists (s t k : Nat) (hk : k ∈ members (merge s t)) :
    ∃ p : Nat × Nat, p.1 ∈ members s ∧ p.2 ∈ members t ∧ p.1 ^^^ p.2 = k := by
  obtain ⟨a,ha,b,hb,e⟩ := (merge_member s t k).mp hk
  exact ⟨(a,b),ha,hb,e⟩

private noncomputable def pick (s t k : Nat) : Nat × Nat :=
  if h : k ∈ members (merge s t) then Classical.choose (section_exists s t k h) else (0,0)

private theorem pick_spec (s t k : Nat) (hk : k ∈ members (merge s t)) :
    (pick s t k).1 ∈ members s ∧ (pick s t k).2 ∈ members t ∧
      (pick s t k).1 ^^^ (pick s t k).2 = k := by
  rw [pick, dite_eq_left hk]
  exact Classical.choose_spec (section_exists s t k hk)

private noncomputable def translate (s t : Nat) (p : Nat × Nat) : Nat × Nat :=
    ((pick s t p.1).1 ^^^ p.2, (pick s t p.1).2 ^^^ p.2)

private theorem translate_sum (s t : Nat) (p : Nat × Nat) (hp : p.1 ∈ members (merge s t)) :
    (translate s t p).1 ^^^ (translate s t p).2 = p.1 := by
  change ((pick s t p.1).1 ^^^ p.2) ^^^ ((pick s t p.1).2 ^^^ p.2) = p.1
  calc
    _ = ((pick s t p.1).1 ^^^ (pick s t p.1).2) ^^^ (p.2 ^^^ p.2) := by ac_rfl
    _ = _ := by rw [(pick_spec s t p.1 hp).2.2, Nat.xor_self, Nat.xor_zero]

private theorem translate_injective (s t : Nat) (p q : Nat × Nat)
    (hp : p.1 ∈ members (merge s t)) (hq : q.1 ∈ members (merge s t))
    (he : translate s t p = translate s t q) : p = q := by
  have hk := (translate_sum s t p hp).symm.trans
    ((congrArg (fun z : Nat × Nat => z.1 ^^^ z.2) he).trans (translate_sum s t q hq))
  apply Prod.ext hk
  have hv := congrArg Prod.fst he
  change (pick s t p.1).1 ^^^ p.2 = (pick s t q.1).1 ^^^ q.2 at hv
  rw [← hk] at hv
  have hr := congrArg ((pick s t p.1).1 ^^^ ·) hv
  simpa only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] using hr

private theorem translate_surj (s t a b : Nat) (hs : s ∈ subgroups) (ht : t ∈ subgroups)
    (ha : a ∈ members s) (hb : b ∈ members t) :
    ∃ p ∈ cross (members (merge s t)) (members (s &&& t)), translate s t p = (a,b) := by
  let k := a ^^^ b
  have hk : k ∈ members (merge s t) := (merge_member s t k).mpr ⟨a,ha,b,hb,rfl⟩
  let q := pick s t k
  have hq : q.1 ∈ members s ∧ q.2 ∈ members t ∧ q.1 ^^^ q.2 = k := pick_spec s t k hk
  let d := q.1 ^^^ a
  have he : d = q.2 ^^^ b := by
    change q.1 ^^^ a = q.2 ^^^ b
    calc
      _ = (q.1 ^^^ (a ^^^ b)) ^^^ b := by
        rw [Nat.xor_assoc, Nat.xor_assoc a b b, Nat.xor_self, Nat.xor_zero]
      _ = (q.1 ^^^ (q.1 ^^^ q.2)) ^^^ b := by rw [hq.2.2]
      _ = _ := by rw [← Nat.xor_assoc q.1 q.1, Nat.xor_self, Nat.zero_xor]
  refine ⟨(k,d), (cross_mem _ _ _).mpr ⟨hk, (meet_member s t _).mpr
    ⟨add_mem hs hq.1 ha, he.symm ▸ add_mem ht hq.2.1 hb⟩⟩, ?_⟩
  change (q.1 ^^^ d, q.2 ^^^ d) = (a,b)
  apply Prod.ext
  · change q.1 ^^^ (q.1 ^^^ a) = a
    simp [← Nat.xor_assoc]
  · change q.2 ^^^ d = b
    rw [he]
    simp [← Nat.xor_assoc]

theorem cardinal_balance (s t : Nat) (hs : s ∈ subgroups) (ht : t ∈ subgroups) :
    (members (merge s t)).length * (members (s &&& t)).length =
      (members s).length * (members t).length := by
  let source := cross (members (merge s t)) (members (s &&& t))
  let target := cross (members s) (members t)
  have hd : source.Nodup := cross_nodup _ _ (members_nodup _) (members_nodup _)
  have hm : (source.map (translate s t)).Nodup :=
    List.pairwise_map.mpr (hd.imp_of_mem (fun hp hq hn he =>
      hn (translate_injective s t _ _ ((cross_mem _ _ _).mp hp).1 ((cross_mem _ _ _).mp hq).1 he)))
  have htarget : target.Nodup := cross_nodup _ _ (members_nodup _) (members_nodup _)
  have he : (source.map (translate s t)).Perm target := by
    apply (List.perm_ext_iff_of_nodup hm htarget).mpr
    intro p
    constructor
    · intro hp
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
      have hs' := (cross_mem _ _ q).mp hq
      have hm' := (meet_member s t _).mp hs'.2
      have hq' := pick_spec s t q.1 hs'.1
      exact (cross_mem _ _ _).mpr ⟨add_mem hs hq'.1 hm'.1, add_mem ht hq'.2.1 hm'.2⟩
    · intro hp
      have hp' := (cross_mem _ _ p).mp hp
      have hsurj := translate_surj s t p.1 p.2 hs ht hp'.1 hp'.2
      obtain ⟨q,hq,he⟩ := hsurj
      exact List.mem_map.mpr ⟨q,hq,he⟩
  have hlen : source.length = target.length := (List.length_map _).symm.trans he.length_eq
  exact (cross_length _ _).symm.trans (hlen.trans (cross_length _ _))

theorem dimension_balance (s t : Nat) (hs : s ∈ subgroups) (ht : t ∈ subgroups) :
    dimension (merge s t) + dimension (s &&& t) = dimension s + dimension t := by
  have h := cardinal_balance s t hs ht
  rw [ReducedOrbit.subgroup_cardinality _ (merge_subgroup s t hs ht),
      ReducedOrbit.subgroup_cardinality _ (meet_subgroup s t hs ht),
      ReducedOrbit.subgroup_cardinality _ hs, ReducedOrbit.subgroup_cardinality _ ht,
      ← Nat.pow_add, ← Nat.pow_add] at h
  have e := congrArg Nat.log2 h
  simpa only [Nat.log2_two_pow] using e

#print axioms cardinal_balance
#print axioms dimension_balance
end SignalY.ExtensionIntervalAudit.BinaryDimension

namespace SignalY.ExtensionIntervalAudit

theorem binary_dimension_certificate :
    subgroups.all (fun s => subgroups.all (dimIdentity s)) = true :=
  List.all_eq_true.mpr (fun s hs =>
    List.all_eq_true.mpr (fun t ht => beq_iff_eq.mpr (BinaryDimension.dimension_balance s t hs ht)))

#print axioms binary_dimension_certificate
end SignalY.ExtensionIntervalAudit

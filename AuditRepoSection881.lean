import AuditRepoSection880Binary
namespace SignalY.ExtensionIntervalAudit
def included (s t : Nat) : Bool := (s &&& t) == s
def intermediates (s t : Nat) : List Nat :=
  subgroups.filter (fun u => included s u && included u t && dimension u == dimension s + 1)
def intervalOK (s t : Nat) : Bool :=
  if included s t && dimension t == dimension s + 2 then
    (intermediates s t).length == 3
  else true
def maximalChains : List (Nat × Nat × Nat) :=
  (subgroups.filter (fun s => dimension s == 1)).flatMap (fun a =>
    (subgroups.filter (fun s => dimension s == 2 && included a s)).flatMap (fun b =>
      (subgroups.filter (fun s => dimension s == 3 && included b s)).map (fun c => (a,b,c))))
end SignalY.ExtensionIntervalAudit

namespace SignalY.ExtensionIntervalAudit.IntervalOrbit
open BinaryDimension ReducedOrbit

def Contained (s t : Nat) : Prop := ∀ x ∈ members s, x ∈ members t

private theorem bit_width {s k : Nat} (hs : s ∈ subgroups) (hk : s.testBit k = true) :
    k < 16 := by
  by_cases hi : k < 16
  · exact hi
  · have hw : s < 65536 := List.mem_range.mp (List.mem_filter.mp hs).1
    have hp : 2^16 ≤ 2^k := Nat.pow_le_pow_right (by decide) (by omega)
    have he := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hw hp)
    exact False.elim (Bool.false_ne_true (he.symm.trans hk))

theorem included_iff (s t : Nat) (hs : s ∈ subgroups) :
    included s t = true ↔ Contained s t := by
  constructor
  · intro h x hx
    have he : s &&& t = s := beq_iff_eq.mp h
    exact (meet_member s t x).mp (he.symm ▸ hx) |>.2
  · intro h
    apply beq_iff_eq.mpr
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_and]
    cases e : s.testBit k
    · rfl
    · have ht := member_bit (h k (mem_of_bit (bit_width hs e) e))
      simp only [ht, Bool.and_self]

private theorem mask_ext (s t : Nat) (hs : s ∈ subgroups) (ht : t ∈ subgroups)
    (hm : ∀ x, x ∈ members s ↔ x ∈ members t) : s = t := by
  apply Nat.eq_of_testBit_eq
  intro k
  apply Bool.eq_iff_iff.mpr
  exact ⟨fun h => member_bit ((hm k).mp (mem_of_bit (bit_width hs h) h)),
    fun h => member_bit ((hm k).mpr (mem_of_bit (bit_width ht h) h))⟩

private theorem member_filter (s t : Nat) (h : Contained s t) :
    (members t).filter s.testBit = members s := by
  unfold members
  rw [List.filter_filter]
  apply List.filter_congr
  intro x hx
  cases e : s.testBit x
  · rfl
  · have hb := member_bit (h x (mem_of_bit (List.mem_range.mp hx) e))
    simp only [hb, Bool.and_self]

theorem equal_of_contained_size (s t : Nat) (hs : s ∈ subgroups) (ht : t ∈ subgroups)
    (h : Contained s t) (he : (members s).length = (members t).length) : s = t := by
  have he' : ((members t).filter s.testBit).length = (members t).length :=
    (congrArg List.length (member_filter s t h)).trans he
  have hall := List.length_filter_eq_length_iff.mp he'
  exact mask_ext s t hs ht (fun x => ⟨h x, fun hx => mem_of_bit (member_width hx) (hall x hx)⟩)

private theorem xor_cancel (v a b : Nat) (h : v ^^^ a = v ^^^ b) : a = b := by
  have hc := congrArg (v ^^^ ·) h
  simpa only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] using hc

private theorem xor_shift (a b : Nat) : a ^^^ (a ^^^ b) = b := by
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

theorem adjoin_member (s v x : Nat) (hv : v < 16) :
    x ∈ members (adjoin s v) ↔ x ∈ members s ∨ ∃ a ∈ members s, a ^^^ v = x := by
  constructor
  · intro h
    have hb := member_bit h
    rw [adjoin_bit, Bool.or_eq_true] at hb
    rcases hb with hb | hb
    · exact Or.inl (mem_of_bit (member_width h) hb)
    · obtain ⟨a,ha,he⟩ := List.any_eq_true.mp hb
      exact Or.inr ⟨a,ha,beq_iff_eq.mp he⟩
  · rintro (h | ⟨a,ha,rfl⟩)
    · apply mem_of_bit (member_width h)
      rw [adjoin_bit, member_bit h, Bool.true_or]
    · apply mem_of_bit (Nat.xor_lt_two_pow (n := 4) (member_width ha) hv)
      rw [adjoin_bit, Bool.or_eq_true]
      exact Or.inr (List.any_eq_true.mpr ⟨a,ha,beq_iff_eq.mpr rfl⟩)

theorem adjoin_subgroup (s v : Nat) (hs : s ∈ subgroups) (hv : v < 16) :
    adjoin s v ∈ subgroups :=
  catalogue_sound _ (catalogue_adjoin s v (catalogue_covers s hs) (List.mem_range.mpr hv))

theorem adjoin_doubles (s v : Nat) (hs : s ∈ subgroups) (hv : v < 16)
    (hNo : v ∉ members s) :
    (members (adjoin s v)).length = (members s).length + (members s).length := by
  let shifted := (members s).map (fun x => x ^^^ v)
  have hnd : shifted.Nodup :=
    List.pairwise_map.mpr ((members_nodup s).imp (fun hn he =>
      hn (xor_cancel v _ _ ((Nat.xor_comm _ _).trans (he.trans (Nat.xor_comm _ _))))))
  have hDis : ∀ x ∈ members s, ∀ y ∈ shifted, x ≠ y := by
    intro x hx y hy he
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hy
    have h := add_mem hs ha hx
    rw [he, xor_shift] at h
    exact hNo h
  have hap := List.nodup_append.mpr ⟨members_nodup s,hnd,hDis⟩
  have hp : (members (adjoin s v)).Perm (members s ++ shifted) := by
    apply (List.perm_ext_iff_of_nodup (members_nodup _) hap).mpr
    intro x
    rw [adjoin_member s v x hv, List.mem_append, List.mem_map]
  exact hp.length_eq.trans (by simp [shifted])

theorem adjoin_dimension (s v : Nat) (hs : s ∈ subgroups) (hv : v < 16)
    (hNo : v ∉ members s) : dimension (adjoin s v) = dimension s + 1 := by
  have he := adjoin_doubles s v hs hv hNo
  rw [ReducedOrbit.subgroup_cardinality _ (adjoin_subgroup s v hs hv),
    ReducedOrbit.subgroup_cardinality _ hs] at he
  have hp : 2 ^ dimension (adjoin s v) = 2 ^ (dimension s + 1) := by
    rw [Nat.pow_succ]
    omega
  simpa only [Nat.log2_two_pow] using congrArg Nat.log2 hp

#print axioms adjoin_dimension

private theorem inter_spec (s t u : Nat) (hs : s ∈ subgroups) :
    u ∈ intermediates s t ↔ u ∈ subgroups ∧ Contained s u ∧ Contained u t ∧
      dimension u = dimension s + 1 := by
  rw [intermediates, List.mem_filter]
  constructor
  · rintro ⟨hu, hc⟩
    simp only [Bool.and_eq_true_iff, beq_iff_eq] at hc
    exact ⟨hu,(included_iff s u hs).mp hc.1.1,(included_iff u t hu).mp hc.1.2,hc.2⟩
  · rintro ⟨hu,hsu,hut,hr⟩
    exact ⟨hu, Bool.and_eq_true_iff.mpr ⟨
      Bool.and_eq_true_iff.mpr ⟨(included_iff s u hs).mpr hsu,(included_iff u t hu).mpr hut⟩,
      beq_iff_eq.mpr hr⟩⟩

private theorem adjoin_contained (s u v : Nat) (hu : u ∈ subgroups)
    (hsu : Contained s u) (hv : v ∈ members u) : Contained (adjoin s v) u := by
  intro x hx
  rcases (adjoin_member s v x (member_width hv)).mp hx with hx | ⟨a,ha,rfl⟩
  · exact hsu x hx
  · exact add_mem hu (hsu a ha) hv

theorem recover_intermediate (s t u v : Nat) (hs : s ∈ subgroups)
    (hu : u ∈ intermediates s t) (hv : v ∈ members u) (hv' : v ∉ members s) :
    adjoin s v = u := by
  have hh := (inter_spec s t u hs).mp hu
  have had := adjoin_subgroup s v hs (member_width hv)
  apply equal_of_contained_size _ _ had hh.1 (adjoin_contained s u v hh.1 hh.2.1 hv)
  rw [ReducedOrbit.subgroup_cardinality _ had, ReducedOrbit.subgroup_cardinality _ hh.1,
      adjoin_dimension s v hs (member_width hv) hv', hh.2.2.2]

private theorem witness_exists (s t u : Nat) (hs : s ∈ subgroups)
    (hu : u ∈ intermediates s t) : ∃ v ∈ members u, v ∉ members s := by
  classical
  have hh := (inter_spec s t u hs).mp hu
  by_cases e : ∃ v ∈ members u, v ∉ members s
  · exact e
  · have hu' : Contained u s := by
      intro x hx
      by_cases h : x ∈ members s
      · exact h
      · exact False.elim (e ⟨x,hx,h⟩)
    have he := mask_ext u s hh.1 hs (fun x => ⟨hu' x,hh.2.1 x⟩)
    have hdim := hh.2.2.2
    rw [he] at hdim
    omega

private noncomputable def representative (s u : Nat) : Nat :=
  open Classical in
  if h : ∃ v ∈ members u, v ∉ members s then Classical.choose h else 0

private theorem representative_spec (s t u : Nat) (hs : s ∈ subgroups)
    (hu : u ∈ intermediates s t) :
    representative s u ∈ members u ∧ representative s u ∉ members s := by
  classical
  rw [representative, dite_eq_left (witness_exists s t u hs hu)]
  exact Classical.choose_spec (witness_exists s t u hs hu)

private def outside (s t : Nat) : List Nat := (members t).filter (fun v => !(s.testBit v))

private theorem outside_mem (s t x : Nat) :
    x ∈ outside s t ↔ x ∈ members t ∧ x ∉ members s := by
  constructor
  · intro hx
    have hh := List.mem_filter.mp hx
    have e : s.testBit x = false := by simpa only [Bool.not_eq_true'] using hh.2
    exact ⟨hh.1, fun hm => Bool.false_ne_true (e.symm.trans (member_bit hm))⟩
  · rintro ⟨ht,hNo⟩
    apply List.mem_filter.mpr
    refine ⟨ht, ?_⟩
    cases hb : s.testBit x
    · rfl
    · exact False.elim (hNo (mem_of_bit (member_width ht) hb))

private theorem outside_adjoin (s t x : Nat) (hs : s ∈ subgroups) (ht : t ∈ subgroups)
    (hst : Contained s t) (hx : x ∈ outside s t) :
    adjoin s x ∈ intermediates s t := by
  have hh := (outside_mem s t x).mp hx
  have hw := member_width hh.1
  exact (inter_spec s t _ hs).mpr ⟨adjoin_subgroup s x hs hw,
    fun v hv => (adjoin_member s x v hw).mpr (Or.inl hv),
    adjoin_contained s t x ht hst hh.1, adjoin_dimension s x hs hw hh.2⟩

private noncomputable def unpack (s : Nat) (p : Nat × Nat) : Nat :=
  p.2 ^^^ representative s p.1

private theorem unpack_mem (s t : Nat) (p : Nat × Nat) (hs : s ∈ subgroups)
    (hp : p ∈ cross (intermediates s t) (members s)) :
    unpack s p ∈ outside s t ∧ unpack s p ∈ members p.1 := by
  have hp' := (cross_mem _ _ p).mp hp
  have hrep := representative_spec s t p.1 hs hp'.1
  have hu := (inter_spec s t p.1 hs).mp hp'.1
  have hin : unpack s p ∈ members p.1 := add_mem hu.1 (hu.2.1 _ hp'.2) hrep.1
  have hNo : unpack s p ∉ members s := by
    intro h
    have he := add_mem hs hp'.2 h
    change p.2 ^^^ (p.2 ^^^ representative s p.1) ∈ members s at he
    rw [xor_shift] at he
    exact hrep.2 he
  exact ⟨(outside_mem s t _).mpr ⟨hu.2.2.1 _ hin, hNo⟩, hin⟩

private theorem unpack_inj (s t : Nat) (hs : s ∈ subgroups) (p q : Nat × Nat)
    (hp : p ∈ cross (intermediates s t) (members s))
    (hq : q ∈ cross (intermediates s t) (members s)) (he : unpack s p = unpack s q) : p = q := by
  have hpu := unpack_mem s t p hs hp
  have hqu := unpack_mem s t q hs hq
  have hpg := recover_intermediate s t p.1 _ hs ((cross_mem _ _ p).mp hp).1
    hpu.2 ((outside_mem s t _).mp hpu.1).2
  have hqg := recover_intermediate s t q.1 _ hs ((cross_mem _ _ q).mp hq).1
    hqu.2 ((outside_mem s t _).mp hqu.1).2
  have hu : p.1 = q.1 := hpg.symm.trans ((congrArg (adjoin s) he).trans hqg)
  apply Prod.ext hu
  change p.2 ^^^ representative s p.1 = q.2 ^^^ representative s q.1 at he
  rw [← hu] at he
  exact xor_cancel (representative s p.1) _ _
    ((Nat.xor_comm _ _).trans (he.trans (Nat.xor_comm _ _)))

private theorem unpack_surj (s t x : Nat) (hs : s ∈ subgroups) (ht : t ∈ subgroups)
    (hst : Contained s t) (hx : x ∈ outside s t) :
    ∃ p ∈ cross (intermediates s t) (members s), unpack s p = x := by
  let u := adjoin s x
  have hi : u ∈ intermediates s t := outside_adjoin s t x hs ht hst hx
  have hrep := representative_spec s t u hs hi
  have hu : adjoin s (representative s u) = u := recover_intermediate s t u _ hs hi hrep.1 hrep.2
  have hx' := (outside_mem s t x).mp hx
  have hxu : x ∈ members u :=
    (adjoin_member s x x (member_width hx'.1)).mpr (Or.inr ⟨0,zero_mem hs,Nat.zero_xor x⟩)
  have he : x ∈ members (adjoin s (representative s u)) := hu.symm ▸ hxu
  rcases (adjoin_member s _ x (member_width hrep.1)).mp he with he | ⟨k,hk,hxe⟩
  · exact False.elim (hx'.2 he)
  · exact ⟨(u,k), (cross_mem _ _ _).mpr ⟨hi,hk⟩, hxe⟩

theorem interval_fiber_count (s t : Nat) (hs : s ∈ subgroups) (ht : t ∈ subgroups)
    (hst : Contained s t) :
    (intermediates s t).length * (members s).length = (outside s t).length := by
  let src := cross (intermediates s t) (members s)
  have hi : (intermediates s t).Nodup := ((List.nodup_range (n := 65536)).filter _).filter _
  have hsrc : src.Nodup := cross_nodup _ _ hi (members_nodup s)
  have hMap : (src.map (unpack s)).Nodup :=
    List.pairwise_map.mpr (hsrc.imp_of_mem (fun hp hq hn he => hn (unpack_inj s t hs _ _ hp hq he)))
  have ho : (outside s t).Nodup := (members_nodup t).filter _
  have he : (src.map (unpack s)).Perm (outside s t) := by
    apply (List.perm_ext_iff_of_nodup hMap ho).mpr
    intro x
    constructor
    · intro h
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
      exact (unpack_mem s t p hs hp).1
    · intro h
      exact List.mem_map.mpr (unpack_surj s t x hs ht hst h)
  exact (cross_length _ _).symm.trans ((List.length_map _).symm.trans he.length_eq)

private theorem partition_count (l : List Nat) (p : Nat → Bool) :
    (l.filter p).length + (l.filter (fun x => !p x)).length = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases ha : p a <;> simp [ha] <;> omega

theorem three_intermediate_bijection (s t : Nat) (hs : s ∈ subgroups) (ht : t ∈ subgroups)
    (hst : Contained s t) (hgap : dimension t = dimension s + 2) :
    (intermediates s t).length = 3 := by
  have hc := interval_fiber_count s t hs ht hst
  have hp := partition_count (members t) s.testBit
  rw [member_filter s t hst] at hp
  have he : (members t).length = 4 * (members s).length := by
    rw [ReducedOrbit.subgroup_cardinality _ ht, ReducedOrbit.subgroup_cardinality _ hs,
      hgap, Nat.pow_add, Nat.mul_comm]
  have ho : (outside s t).length = 3 * (members s).length := by
    change (members s).length + (outside s t).length = (members t).length at hp
    omega
  have hn : 0 < (members s).length := List.length_pos_of_mem (zero_mem hs)
  exact Nat.eq_of_mul_eq_mul_right hn (hc.trans ho)

#print axioms recover_intermediate
#print axioms interval_fiber_count
#print axioms three_intermediate_bijection
end SignalY.ExtensionIntervalAudit.IntervalOrbit

namespace SignalY.ExtensionIntervalAudit

theorem intervalOK_of_subgroups (s t : Nat) (hs : s ∈ subgroups) (ht : t ∈ subgroups) :
    intervalOK s t = true := by
  unfold intervalOK
  split
  · rename_i h
    have h' := Bool.and_eq_true_iff.mp h
    exact beq_iff_eq.mpr (IntervalOrbit.three_intermediate_bijection s t hs ht
      ((IntervalOrbit.included_iff s t hs).mp h'.1) (beq_iff_eq.mp h'.2))
  · rfl

theorem three_intermediate_subgroups :
    subgroups.all (fun s => subgroups.all (intervalOK s)) = true :=
  List.all_eq_true.mpr (fun s hs =>
    List.all_eq_true.mpr (fun t ht => intervalOK_of_subgroups s t hs ht))

#print axioms three_intermediate_subgroups
end SignalY.ExtensionIntervalAudit

namespace SignalY.ExtensionIntervalAudit.IntervalOrbit
open BinaryDimension ReducedOrbit

theorem top_subgroup : 65535 ∈ subgroups :=
  List.mem_filter.mpr ⟨List.mem_range.mpr (by decide), by decide⟩

theorem contained_top (s : Nat) : Contained s 65535 := by
  intro x hx
  have h := member_width hx
  apply mem_of_bit h
  change (2^16-1).testBit x = true
  rw [Nat.testBit_two_pow_sub_one]
  exact decide_eq_true h

theorem top_rank : dimension 65535 = 4 := by
  have h : members 65535 = vectors := by
    apply List.filter_eq_self.mpr
    intro x hx
    exact member_bit (contained_top 65535 x (mem_of_bit (List.mem_range.mp hx) (by
      change (2^16-1).testBit x = true
      rw [Nat.testBit_two_pow_sub_one]
      exact decide_eq_true (List.mem_range.mp hx))))
  unfold dimension
  rw [h]
  decide

-- Every nonzero quotient class is one rank-one extension.
theorem extension_count_top (s d : Nat) (hs : s ∈ subgroups) (hgap : dimension s + d = 4) :
    (intermediates s 65535).length + 1 = 2^d := by
  have hc := interval_fiber_count s 65535 hs top_subgroup (contained_top s)
  have hp := partition_count (members 65535) s.testBit
  rw [member_filter s 65535 (contained_top s)] at hp
  change (members s).length + (outside s 65535).length = (members 65535).length at hp
  have he : (members 65535).length = 2^d * (members s).length := by
    rw [ReducedOrbit.subgroup_cardinality _ top_subgroup,
      ReducedOrbit.subgroup_cardinality _ hs, top_rank, ← Nat.pow_add, Nat.add_comm d, hgap]
  have hm : ((intermediates s 65535).length + 1) * (members s).length =
      2^d * (members s).length := by
    rw [Nat.add_mul, Nat.one_mul, hc, Nat.add_comm]
    exact hp.trans he
  exact Nat.eq_of_mul_eq_mul_right (List.length_pos_of_mem (zero_mem hs)) hm

def extensions (s : Nat) : List Nat :=
  subgroups.filter (fun u => included s u && dimension u == dimension s + 1)

private theorem extensions_eq (s : Nat) : extensions s = intermediates s 65535 := by
  unfold extensions intermediates
  apply List.filter_congr
  intro u hu
  have h := (included_iff u 65535 hu).mpr (contained_top u)
  simp only [h, Bool.and_true]

theorem rank_one_extensions (s : Nat) (hs : s ∈ subgroups) (hr : dimension s = 1) :
    (extensions s).length = 7 := by
  rw [extensions_eq]
  have h := extension_count_top s 3 hs (by omega)
  omega

theorem rank_two_extensions (s : Nat) (hs : s ∈ subgroups) (hr : dimension s = 2) :
    (extensions s).length = 3 := by
  rw [extensions_eq]
  have h := extension_count_top s 2 hs (by omega)
  omega

theorem rank_one_count : (subgroups.filter (fun s => dimension s == 1)).length = 15 := by
  have hnd : subgroups.Nodup := (List.nodup_range (n := 65536)).filter _
  have hp : subgroups.Perm catalogue :=
    (List.perm_ext_iff_of_nodup hnd catalogue_unique).mpr
      (fun s => ⟨catalogue_covers s, catalogue_sound s⟩)
  rw [(hp.filter (fun s => dimension s == 1)).length_eq]
  change ((bases.map spanMask).filter (fun s => dimension s == 1)).length = 15
  rw [List.filter_map, List.length_map]
  change (bases.filter (fun b => dimension (spanMask b) == 1)).length = 15
  have he : bases.filter (fun b => dimension (spanMask b) == 1) =
      bases.filter (fun b => b.length == 1) :=
    List.filter_congr (fun b hb => congrArg (· == 1) (basis_rank b hb))
  rw [he]
  have h := congrArg (fun l : List Nat => l[1]?) rank_counts
  simp only [List.getElem?_map, List.getElem?_range (by decide : 1 < 5), Option.map_some] at h
  exact Option.some.inj h

private theorem flat_length_const {α β : Type} (l : List α) (f : α → List β) (k : Nat)
    (h : ∀ a ∈ l, (f a).length = k) : (l.flatMap f).length = l.length * k := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons, List.length_append, h a (by simp),
      ih (fun b hb => h b (by simp [hb])), List.length_cons, Nat.add_mul,
      Nat.one_mul, Nat.add_comm]

theorem maximal_chain_product : maximalChains.length = 15 * (7 * 3) := by
  unfold maximalChains
  rw [flat_length_const _ _ (7 * 3), rank_one_count]
  intro a ha
  have ha' := List.mem_filter.mp ha
  have haRank : dimension a = 1 := beq_iff_eq.mp ha'.2
  have hbLen : (subgroups.filter (fun s => dimension s == 2 && included a s)).length = 7 := by
    simpa only [extensions, haRank, Bool.and_comm] using rank_one_extensions a ha'.1 haRank
  rw [flat_length_const _ _ 3, hbLen]
  intro b hb
  have hb' := List.mem_filter.mp hb
  have hbRank : dimension b = 2 := beq_iff_eq.mp (Bool.and_eq_true_iff.mp hb'.2).1
  rw [List.length_map]
  simpa only [extensions, hbRank, Bool.and_comm] using rank_two_extensions b hb'.1 hbRank

#print axioms extension_count_top
#print axioms rank_one_count
#print axioms maximal_chain_product

end SignalY.ExtensionIntervalAudit.IntervalOrbit

namespace SignalY.ExtensionIntervalAudit

-- The three retained carriers determine chain membership.
theorem maximal_chain_mem_iff (a b c : Nat) :
    (a,b,c) ∈ maximalChains ↔
      a ∈ subgroups ∧ b ∈ subgroups ∧ c ∈ subgroups ∧
      dimension a = 1 ∧ dimension b = 2 ∧ dimension c = 3 ∧
      included a b = true ∧ included b c = true := by
  unfold maximalChains
  constructor
  · intro h
    obtain ⟨x,hx,h⟩ := List.mem_flatMap.mp h
    obtain ⟨y,hy,h⟩ := List.mem_flatMap.mp h
    obtain ⟨z,hz,he⟩ := List.mem_map.mp h
    cases he
    obtain ⟨hA,rA⟩ := List.mem_filter.mp hx
    obtain ⟨hB,rB⟩ := List.mem_filter.mp hy
    obtain ⟨hC,rC⟩ := List.mem_filter.mp hz
    obtain ⟨rB,ab⟩ := Bool.and_eq_true_iff.mp rB
    obtain ⟨rC,bc⟩ := Bool.and_eq_true_iff.mp rC
    exact ⟨hA,hB,hC,beq_iff_eq.mp rA,beq_iff_eq.mp rB,beq_iff_eq.mp rC,ab,bc⟩
  · rintro ⟨hA,hB,hC,rA,rB,rC,ab,bc⟩
    exact List.mem_flatMap.mpr ⟨a, List.mem_filter.mpr ⟨hA,beq_iff_eq.mpr rA⟩,
      List.mem_flatMap.mpr ⟨b,List.mem_filter.mpr
        ⟨hB,Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr rB,ab⟩⟩,
        List.mem_map.mpr ⟨c,List.mem_filter.mpr ⟨hC,Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr rC,bc⟩⟩,rfl⟩⟩⟩

#print axioms maximal_chain_mem_iff

theorem maximal_chain_count : maximalChains.length = 315 :=
  IntervalOrbit.maximal_chain_product

#print axioms maximal_chain_count

end SignalY.ExtensionIntervalAudit

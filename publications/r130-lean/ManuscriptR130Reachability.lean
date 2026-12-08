import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.FieldTheory.Finiteness

/-! R130 §3.5: everywhere-enabled translations on the manuscript's fixed-r
anchor coordinates. A list is an ordered history; the quotient forgets the list. -/
namespace SignalY.ManuscriptR130Reachability

abbrev K := ZMod 3
abbrev V (n : ℕ) := Fin n → K
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

variable {n : ℕ}

def Allowed (D : Set (V n)) (h : List (V n)) : Prop :=
  ∀ d ∈ h, d ∈ D

def run (a : V n) (h : List (V n)) : V n :=
  h.foldl (· + ·) a

theorem run_eq (a : V n) (h : List (V n)) : run a h = a + h.sum := by
  induction h generalizing a with
  | nil => simp [run]
  | cons d h ih =>
    change run (a+d) h = a + (d::h).sum
    rw [ih, List.sum_cons, add_assoc]

def Reach (D : Set (V n)) (a b : V n) : Prop :=
  ∃ h, Allowed D h ∧ run a h = b

private theorem repeat_sum (d : V n) (j : ℕ) :
    (List.replicate j d).sum = j • d := by
  induction j with
  | zero => simp
  | succ j ih => rw [List.replicate_succ, List.sum_cons, ih, succ_nsmul, add_comm]

theorem coefficient_history (c : K) (d : V n) :
    c.val < 3 ∧ (List.replicate c.val d).sum = c • d := by
  constructor
  · exact ZMod.val_lt c
  · rw [repeat_sum, ← Nat.cast_smul_eq_nsmul K, ZMod.natCast_zmod_val]

theorem inverse_in_two (d : V n) : ([d,d] : List (V n)).sum = -d := by
  have h : (2 : K) = -1 := by decide
  simpa [h, List.sum_cons, two_smul] using (coefficient_history (2 : K) d).2

private theorem sum_mem {D : Set (V n)} (h : List (V n)) (hh : Allowed D h) :
    h.sum ∈ Submodule.span K D := by
  induction h with
  | nil => exact Submodule.zero_mem _
  | cons d h ih =>
    exact Submodule.add_mem _ (Submodule.subset_span (hh d (by simp)))
      (ih (fun x hx => hh x (List.mem_cons_of_mem _ hx)))

private def historySpan (D : Set (V n)) : Submodule K (V n) where
  carrier := { x | ∃ h, Allowed D h ∧ h.sum = x }
  zero_mem' := ⟨[], by simp [Allowed], rfl⟩
  add_mem' := by
    rintro x y ⟨p,hp,rfl⟩ ⟨q,hq,rfl⟩
    refine ⟨p ++ q, ?_, List.sum_append⟩
    intro z hz
    exact (List.mem_append.mp hz).elim (hp z) (hq z)
  smul_mem' := by
    rintro c x ⟨h,hh,rfl⟩
    have repeatHist : ∀ j : ℕ, ∃ g, Allowed D g ∧ g.sum = j • h.sum := by
      intro j
      induction j with
      | zero => exact ⟨[], by simp [Allowed], by simp⟩
      | succ j ih =>
        obtain ⟨g,hg,hs⟩ := ih
        refine ⟨g ++ h, ?_, by rw [List.sum_append, hs, succ_nsmul]⟩
        intro y hy
        exact (List.mem_append.mp hy).elim (hg y) (hh y)
    obtain ⟨g,hg,hs⟩ := repeatHist c.val
    exact ⟨g,hg,by rw [hs, ← Nat.cast_smul_eq_nsmul K, ZMod.natCast_zmod_val]⟩

private theorem span_le_history (D : Set (V n)) : Submodule.span K D ≤ historySpan D := by
  apply Submodule.span_le.mpr
  intro d hd
  exact ⟨[d], by simpa [Allowed] using hd, by simp⟩

theorem reachable_iff (D : Set (V n)) (a b : V n) :
    Reach D a b ↔ b - a ∈ Submodule.span K D := by
  constructor
  · rintro ⟨h,hh,he⟩
    rw [run_eq] at he
    rw [← he, add_sub_cancel_left]
    exact sum_mem h hh
  · intro hb
    obtain ⟨h,hh,hs⟩ := span_le_history D hb
    exact ⟨h,hh,by rw [run_eq, hs, add_sub_cancel]⟩

abbrev Components (D : Set (V n)) := V n ⧸ Submodule.span K D

def component (D : Set (V n)) (a : V n) : Components D :=
  Submodule.Quotient.mk a

theorem strongly_connected_iff (D : Set (V n)) (a b : V n) :
    (Reach D a b ∧ Reach D b a) ↔ component D b = component D a := by
  rw [component, component, Submodule.Quotient.eq, reachable_iff, reachable_iff]
  refine ⟨And.left, fun h => ⟨h, ?_⟩⟩
  simpa using (Submodule.span K D).neg_mem h

theorem component_surjective (D : Set (V n)) : Function.Surjective (component D) :=
  Submodule.Quotient.mk_surjective _

def reachableEquiv (D : Set (V n)) (a : V n) :
    {b : V n // Reach D a b} ≃ Submodule.span K D where
  toFun b := ⟨b.val - a, (reachable_iff D a _).mp b.property⟩
  invFun u := ⟨a + u.val, (reachable_iff D a _).mpr (by simp [u.property])⟩
  left_inv b := Subtype.ext (add_sub_cancel a b.val)
  right_inv u := Subtype.ext (add_sub_cancel_left a u.val)

theorem reachable_card (D : Set (V n)) (a : V n) :
    Nat.card {b : V n // Reach D a b} = 3 ^ Module.finrank K (Submodule.span K D) := by
  classical
  let := Fintype.ofFinite (Submodule.span K D)
  rw [Nat.card_congr (reachableEquiv D a), Nat.card_eq_fintype_card,
    Module.card_eq_pow_finrank (K := K), ZMod.card]

theorem components_card (D : Set (V n)) :
    Nat.card (Components D) = 3 ^ (n - Module.finrank K (Submodule.span K D)) := by
  classical
  let := Fintype.ofFinite (Components D)
  have hr := (Submodule.span K D).finrank_quotient_add_finrank
  change Module.finrank K (Components D) + Module.finrank K (Submodule.span K D) =
    Module.finrank K (Fin n → K) at hr
  rw [Module.finrank_pi, Fintype.card_fin] at hr
  have he : Module.finrank K (Components D) = n - Module.finrank K (Submodule.span K D) := by omega
  rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := K), ZMod.card, he]

theorem insert_inside (D : Set (V n)) (d : V n)
    (hd : d ∈ Submodule.span K D) :
    Submodule.span K (insert d D) = Submodule.span K D := by
  rw [Submodule.span_insert, sup_eq_right.mpr (Submodule.span_le.mpr
    (Set.singleton_subset_iff.mpr hd))]

theorem insert_outside_rank (D : Set (V n)) (d : V n)
    (hd : d ∉ Submodule.span K D) :
    Module.finrank K (Submodule.span K (insert d D)) =
      Module.finrank K (Submodule.span K D) + 1 := by
  have hj : Disjoint (Submodule.span K D) (K ∙ d) :=
    Submodule.disjoint_span_singleton.mpr (fun hx => False.elim (hd hx))
  have h := Submodule.finrank_sup_add_finrank_inf_eq (K ∙ d) (Submodule.span K D)
  have hn : d ≠ 0 := fun he => hd (he ▸ (Submodule.span K D).zero_mem)
  rw [hj.symm.eq_bot, finrank_bot, add_zero,
    finrank_span_singleton hn, add_comm 1, ← Submodule.span_insert] at h
  exact h

def oldLabels (D : Set (V n)) (d a : V n) : Set (Components D) :=
  {q | ∃ b, Reach (insert d D) a b ∧ component D b = q}

def labelFrom (D : Set (V n)) (d a : V n) (c : K) : Components D :=
  component D (a + c • d)

theorem merged_labels (D : Set (V n)) (d a : V n) :
    oldLabels D d a = Set.range (labelFrom D d a) := by
  ext q
  constructor
  · rintro ⟨b,hb,rfl⟩
    have h := (reachable_iff (insert d D) a b).mp hb
    rw [Submodule.span_insert, Submodule.mem_sup] at h
    obtain ⟨x,hx,y,hy,he⟩ := h
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hx
    refine ⟨c, ?_⟩
    change component D (a + c • d) = component D b
    apply (Submodule.Quotient.eq _).mpr
    have hy' : (a + c • d) - b = -y := by
      calc
        (a + c • d) - b = c • d - (b-a) := by abel
        _ = -y := by rw [← he]; abel
    rw [hy']
    exact (Submodule.span K D).neg_mem hy
  · rintro ⟨c,rfl⟩
    refine ⟨a+c • d,(reachable_iff _ _ _).mpr ?_,rfl⟩
    rw [add_sub_cancel_left, Submodule.span_insert]
    exact Submodule.mem_sup.mpr ⟨c • d, Submodule.mem_span_singleton.mpr ⟨c,rfl⟩, 0, Submodule.zero_mem _, add_zero _⟩

theorem three_way_merge (D : Set (V n)) (d a : V n)
    (hd : d ∉ Submodule.span K D) : Nat.card (oldLabels D d a) = 3 := by
  have hinj : Function.Injective (labelFrom D d a) := by
    intro c e he
    let f := (Submodule.span K D).mkQ
    change f (a + c • d) = f (a + e • d) at he
    simp only [map_add, map_smul, add_right_inj] at he
    have hn : f d ≠ 0 := fun h => hd ((Submodule.Quotient.mk_eq_zero _).mp h)
    have hz : (c-e) • f d = 0 := by rw [sub_smul, he, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_right hn)
  rw [merged_labels, ← Nat.card_congr (Equiv.ofInjective _ hinj),
    Nat.card_eq_fintype_card, ZMod.card]

theorem reachable_from_set (D S : Set (V n)) (b : V n) :
    (∃ a ∈ S, Reach D a b) ↔
    ∃ a ∈ S, ∃ u ∈ Submodule.span K D, b = a + u := by
  constructor
  · rintro ⟨a,ha,h⟩
    exact ⟨a,ha,b-a,(reachable_iff D a b).mp h,(add_sub_cancel a b).symm⟩
  · rintro ⟨a,ha,u,hu,rfl⟩
    exact ⟨a,ha,(reachable_iff D a _).mpr (by simpa using hu)⟩

def reached (D S : Set (V n)) : Set (V n) :=
  {b | ∃ a ∈ S, Reach D a b}

/-- Translate the seeds back to the admitted anchor before taking their span. -/
def seedDirections (a : V n) (S : Set (V n)) : Submodule K (V n) :=
  Submodule.span K ((fun b => b-a) '' S)

theorem reached_directions (D S : Set (V n)) (a : V n) (ha : a ∈ S) :
    seedDirections a (reached D S) = seedDirections a S ⊔ Submodule.span K D := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨b,hb,rfl⟩
    obtain ⟨x,hx,u,hu,rfl⟩ := (reachable_from_set D S b).mp hb
    exact Submodule.mem_sup.mpr ⟨x-a,Submodule.subset_span ⟨x,hx,rfl⟩,u,hu,by abel_nf⟩
  · apply sup_le
    · apply Submodule.span_mono
      rintro _ ⟨b,hb,rfl⟩
      exact ⟨b,⟨b,hb,[],by simp [Allowed],by simp [run]⟩,rfl⟩
    · intro u hu
      apply Submodule.subset_span
      exact ⟨a+u,(reachable_from_set D S _).mpr ⟨a,ha,u,hu,rfl⟩,add_sub_cancel_left a u⟩

/-- On the same anchor, the directional equation is the affine hull equation. -/
theorem reached_hull (D S : Set (V n)) (a b : V n) (ha : a ∈ S) :
    b-a ∈ seedDirections a (reached D S) ↔
      ∃ x, x-a ∈ seedDirections a S ∧ ∃ u ∈ Submodule.span K D, b = x+u := by
  rw [reached_directions D S a ha, Submodule.mem_sup]
  constructor
  · rintro ⟨v,hv,u,hu,he⟩
    exact ⟨a+v,by simpa using hv,u,hu,by calc
      b = a+(b-a) := (add_sub_cancel a b).symm
      _ = (a+v)+u := by rw [← he, add_assoc]⟩
  · rintro ⟨x,hx,u,hu,rfl⟩
    exact ⟨x-a,hx,u,hu,by abel⟩

abbrev oneDim (c : K) : V 1 := fun _ => c

def twoSeeds : Set (V 1) := {oneDim 0, oneDim 1}

theorem hull_strict_example :
    oneDim 2 - oneDim 0 ∈ seedDirections (oneDim 0) (reached ∅ twoSeeds) ∧
      oneDim 2 ∉ reached ∅ twoSeeds := by
  constructor
  · rw [reached_directions ∅ twoSeeds (oneDim 0) (by simp [twoSeeds]),
      Submodule.span_empty, sup_bot_eq]
    have h : oneDim 1 - oneDim 0 ∈ seedDirections (oneDim 0) twoSeeds :=
      Submodule.subset_span ⟨oneDim 1,by simp [twoSeeds],rfl⟩
    have hh := (seedDirections (oneDim 0) twoSeeds).smul_mem (2 : K) h
    exact hh
  · rintro ⟨a,ha,hr⟩
    have h := (reachable_iff ∅ a (oneDim 2)).mp hr
    rw [Submodule.span_empty, Submodule.mem_bot, sub_eq_zero] at h
    rw [← h] at ha
    have hne0 : oneDim 2 ≠ oneDim 0 := fun he =>
      (by decide : (2 : K) ≠ 0) (congrFun he 0)
    have hne1 : oneDim 2 ≠ oneDim 1 := fun he =>
      (by decide : (2 : K) ≠ 1) (congrFun he 0)
    simp [twoSeeds, hne0, hne1] at ha

def runLocked (r a : V n) (h : List (V n)) : V n × V n :=
  (run a h, run (a+r) h)

theorem locked_history (r a : V n) (h : List (V n)) :
    (runLocked r a h).2 - (runLocked r a h).1 = r := by
  change run (a+r) h - run a h = r
  rw [run_eq, run_eq]
  abel

#print axioms coefficient_history
#print axioms inverse_in_two
#print axioms reachable_iff
#print axioms strongly_connected_iff
#print axioms component_surjective
#print axioms reachable_card
#print axioms components_card
#print axioms insert_inside
#print axioms insert_outside_rank
#print axioms merged_labels
#print axioms three_way_merge
#print axioms reachable_from_set
#print axioms reached_directions
#print axioms reached_hull
#print axioms hull_strict_example
#print axioms locked_history

end SignalY.ManuscriptR130Reachability

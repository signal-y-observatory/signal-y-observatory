import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.Field.ZMod

/-! Rank deficiency counts generator occurrences, including repeated vectors. -/

open Module
noncomputable section

namespace SpanIntersectionRank

variable {K E ι κ : Type*} [Field K] [AddCommGroup E] [Module K E]
  [FiniteDimensional K E] [Fintype ι] [Fintype κ]

def generated (K : Type*) [Field K] [Module K E] {α : Type*} (v : α → E) :
    Submodule K E := Submodule.span K (Set.range v)

omit [FiniteDimensional K E] [Fintype ι] [Fintype κ] in
theorem generated_sum (v : ι → E) (w : κ → E) :
    generated K (Sum.elim v w) = generated K v ⊔ generated K w := by
  have hr : Set.range (Sum.elim v w) = Set.range v ∪ Set.range w := by
    ext x
    constructor
    · rintro ⟨i | j, rfl⟩
      · exact Or.inl ⟨i, rfl⟩
      · exact Or.inr ⟨j, rfl⟩
    · rintro (⟨i, rfl⟩ | ⟨j, rfl⟩)
      · exact ⟨Sum.inl i, rfl⟩
      · exact ⟨Sum.inr j, rfl⟩
  unfold generated
  rw [hr, Submodule.span_union]

def deficiency (v : ι → E) (w : κ → E) : ℕ :=
  Fintype.card ι + Fintype.card κ - finrank K (generated K (Sum.elim v w))

theorem intersection_dim_le (v : ι → E) (w : κ → E) :
    finrank K (generated K v ⊓ generated K w : Submodule K E) ≤ deficiency (K := K) v w := by
  have hv : finrank K (generated K v) ≤ Fintype.card ι := finrank_range_le_card (R := K) v
  have hw : finrank K (generated K w) ≤ Fintype.card κ := finrank_range_le_card (R := K) w
  have he := Submodule.finrank_sup_add_finrank_inf_eq (generated K v) (generated K w)
  rw [deficiency, generated_sum]
  omega

section Ternary

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

variable {F : Type*} [AddCommGroup F] [Module (ZMod 3) F] [FiniteDimensional (ZMod 3) F]

noncomputable def nonzeroVectors (W : Submodule (ZMod 3) F) [Fintype W] :
    Finset W := by
  classical
  exact Finset.univ.erase 0

theorem nonzero_count (W : Submodule (ZMod 3) F) [Fintype W] :
    (nonzeroVectors W).card = 3 ^ finrank (ZMod 3) W - 1 := by
  have he := (Module.finBasis (ZMod 3) W).equivFun.toEquiv
  have hc : Fintype.card W = 3 ^ finrank (ZMod 3) W := by
    rw [Fintype.card_congr he, Fintype.card_fun, Fintype.card_fin, ZMod.card]
  classical
  rw [nonzeroVectors, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hc]

theorem intersection_count_le (v : ι → F) (w : κ → F)
    [Fintype (generated (ZMod 3) v ⊓ generated (ZMod 3) w : Submodule (ZMod 3) F)] :
    (nonzeroVectors (generated (ZMod 3) v ⊓ generated (ZMod 3) w)).card ≤
      3 ^ deficiency (K := ZMod 3) v w - 1 := by
  rw [nonzero_count]
  exact Nat.sub_le_sub_right
    (Nat.pow_le_pow_right (by decide) (intersection_dim_le (K := ZMod 3) v w)) 1

end Ternary

end SpanIntersectionRank

#print axioms SpanIntersectionRank.intersection_dim_le
#print axioms SpanIntersectionRank.nonzero_count
#print axioms SpanIntersectionRank.intersection_count_le

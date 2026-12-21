import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Lean.Elab.Tactic.Omega

namespace CoverGapCount

noncomputable def fiber {A B : Type*} (S : Finset A) (R : A → B → Prop) (y : B) :
    Finset A := by
  classical
  exact S.filter fun x => R x y

theorem mem_fiber {A B : Type*} {S : Finset A} {R : A → B → Prop}
    {x : A} {y : B} : x ∈ fiber S R y ↔ x ∈ S ∧ R x y := by
  classical
  unfold fiber
  exact Finset.mem_filter

/-- Cover by fibers. The relation need not assign each item to a unique label. -/
theorem count_cover {A B : Type*} (S : Finset A) (T : Finset B) (R : A → B → Prop)
    (m : ℕ) (hcover : ∀ x ∈ S, ∃ y ∈ T, R x y)
    (hfiber : ∀ y ∈ T, (fiber S R y).card ≤ m) :
    S.card ≤ T.card * m := by
  classical
  have hsub : S ⊆ T.biUnion (fiber S R) := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := hcover x hx
    exact Finset.mem_biUnion.mpr ⟨y, hy, mem_fiber.mpr ⟨hx, hxy⟩⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_biUnion_le_card_mul T _ m hfiber)

/-- A crossing point supplies one polygon outside D that hits the same column. -/
theorem one_line {P : Type*} (S T H D : Finset P) (hitsColumn : P → P → Prop)
    (k m : ℕ) (hTS : T ⊆ S) (hH : H.card ≤ k)
    (hcross : ∀ p ∈ T, ∃ q ∈ H, q ∉ D ∧ hitsColumn p q)
    (hcol : ∀ q ∈ H, q ∉ D → (fiber S hitsColumn q).card ≤ m) :
    T.card ≤ k * m := by
  have hfiber : ∀ q ∈ H, (fiber T (fun p q => q ∉ D ∧ hitsColumn p q) q).card ≤ m := by
    intro q hq
    by_cases hd : q ∈ D
    · have he : fiber T (fun p q => q ∉ D ∧ hitsColumn p q) q = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro p hp
        exact (mem_fiber.mp hp).2.1 hd
      simp [he]
    · refine (Finset.card_le_card (t := fiber S hitsColumn q) ?_).trans (hcol q hq hd)
      intro p hp
      obtain ⟨ht, _, hhit⟩ := mem_fiber.mp hp
      exact mem_fiber.mpr ⟨hTS ht, hhit⟩
  exact (count_cover T H _ m hcross hfiber).trans (Nat.mul_le_mul_right m hH)

/-- Two crossing lines suffice for each ordered pair of gap endpoints. -/
theorem two_lines_per_pair {P A B : Type*} [DecidableEq P] (S : Finset P) (U : Finset A)
    (V : Finset B) (R : P → A × B → Prop) (d k m : ℕ)
    (hu : U.card ≤ d + 1) (hv : V.card ≤ d + 1)
    (hcover : ∀ p ∈ S, ∃ j ∈ U ×ˢ V, R p j)
    (hsplit : ∀ j ∈ U ×ˢ V, ∃ L R' : Finset P,
      fiber S R j ⊆ L ∪ R' ∧ L.card ≤ k * m ∧ R'.card ≤ k * m) :
    S.card ≤ (d + 1) * (d + 1) * (2 * (k * m)) := by
  classical
  have hfiber : ∀ j ∈ U ×ˢ V, (fiber S R j).card ≤ 2 * (k * m) := by
    intro j hj
    obtain ⟨L, R', hsub, hl, hr⟩ := hsplit j hj
    have h := Finset.card_le_card hsub
    have hc := Finset.card_union_le L R'
    omega
  have h := count_cover S (U ×ˢ V) R (2 * (k * m)) hcover hfiber
  rw [Finset.card_product] at h
  exact h.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul hu hv))

#print axioms count_cover
#print axioms one_line
#print axioms two_lines_per_pair

end CoverGapCount

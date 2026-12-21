import AffineFiberEnergy
import Mathlib.Tactic.Linarith

/-! Exact removal energy and a threshold bound for Section 8 of Bateman–Katz. -/

open scoped BigOperators

noncomputable section

namespace FourierRemoval

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

def fourier (A : Finset G) (χ : AddChar G ℂ) : ℂ :=
  (∑ x ∈ A, χ x) / (Fintype.card G : ℂ)

private def indicator (A : Finset G) (x : G) : ℝ := if x ∈ A then 1 else 0

private theorem coeff_indicator (A : Finset G) (χ : AddChar G ℂ) :
    AffineFiberEnergy.coeff (indicator A) χ = ∑ x ∈ A, χ x := by
  calc
    _ = ∑ x : G, if x ∈ A then χ x else 0 := by
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : x ∈ A <;> simp [indicator, hx]
    _ = _ := by rw [← Finset.sum_filter]; simp

theorem set_parseval (A : Finset G) :
    ∑ χ : AddChar G ℂ, ‖fourier A χ‖ ^ 2 = (A.card : ℝ) / (Fintype.card G : ℝ) := by
  have hN : (Fintype.card G : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hcard : ∑ x, indicator A x ^ 2 = (A.card : ℝ) := by
    simp [indicator, ite_pow]
  simp_rw [fourier, ← coeff_indicator A, norm_div, Complex.norm_natCast, div_pow]
  rw [← Finset.sum_div, AffineFiberEnergy.parseval, hcard]
  field_simp

theorem fourier_sub (A B : Finset G) (h : B ⊆ A) (χ : AddChar G ℂ) :
    fourier A χ - fourier B χ = fourier (A \ B) χ := by
  rw [fourier, fourier, fourier, ← sub_div]
  congr 1
  exact (eq_sub_of_add_eq (Finset.sum_sdiff h (f := fun x => χ x))).symm

/-- The sum of squared changes is exactly the density of removed points. -/
theorem removal_energy (A B : Finset G) (h : B ⊆ A) :
    ∑ χ : AddChar G ℂ, ‖fourier A χ - fourier B χ‖ ^ 2 =
      ((A \ B).card : ℝ) / (Fintype.card G : ℝ) := by
  simp_rw [fourier_sub A B h]
  exact set_parseval (A \ B)

def affected (A B : Finset G) (t : ℝ) : Finset (AddChar G ℂ) :=
  Finset.univ.filter fun χ => t ≤ ‖fourier A χ - fourier B χ‖

theorem affected_count (A B : Finset G) (h : B ⊆ A) {t : ℝ} (ht : 0 < t) :
    ((affected A B t).card : ℝ) ≤
      (((A \ B).card : ℝ) / (Fintype.card G : ℝ)) / t ^ 2 := by
  apply (le_div_iff₀ (pow_pos ht 2)).2
  calc
    ((affected A B t).card : ℝ) * t ^ 2 = ∑ _χ ∈ affected A B t, t ^ 2 := by
      simp [nsmul_eq_mul]
    _ ≤ ∑ χ ∈ affected A B t, ‖fourier A χ - fourier B χ‖ ^ 2 := by
      refine Finset.sum_le_sum fun χ hχ => ?_
      exact pow_le_pow_left₀ ht.le (Finset.mem_filter.mp hχ).2 2
    _ ≤ ∑ χ : AddChar G ℂ, ‖fourier A χ - fourier B χ‖ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun χ _ _ => sq_nonneg _
    _ = _ := removal_energy A B h

omit [DecidableEq G] in
/-- Off the affected set, a coefficient at least s + t keeps magnitude above s. -/
theorem retains_threshold (A B : Finset G) {s t : ℝ} {χ : AddChar G ℂ}
    (hx : χ ∉ affected A B t) (hlarge : s + t ≤ ‖fourier A χ‖) :
    s < ‖fourier B χ‖ := by
  have hsmall : ‖fourier A χ - fourier B χ‖ < t := by
    apply lt_of_not_ge
    intro h
    exact hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  have htri := norm_add_le (fourier A χ - fourier B χ) (fourier B χ)
  rw [sub_add_cancel] at htri
  linarith

end FourierRemoval

#print axioms FourierRemoval.removal_energy
#print axioms FourierRemoval.affected_count
#print axioms FourierRemoval.retains_threshold

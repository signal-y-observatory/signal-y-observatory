import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Select only frequencies over a chosen part of the fine dual space.
Parseval acts in the coarse coordinate without summing out those labels. -/

open scoped BigOperators ComplexConjugate

noncomputable section

namespace SpanFiberEnergy

variable {U V : Type*} [AddCommGroup U] [Fintype U] [AddCommGroup V] [Fintype V]

private def coarseSum (g : U → ℂ) (χ : AddChar U ℂ) : ℂ :=
  ∑ u, g u * χ u

private theorem coarse_sq (g : U → ℂ) (χ : AddChar U ℂ) :
    ((‖coarseSum g χ‖ ^ 2 : ℝ) : ℂ) =
      ∑ u, ∑ w, g u * conj (g w) * χ (u - w) := by
  rw [Complex.sq_norm, ← Complex.mul_conj, coarseSum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [map_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [sub_eq_add_neg, χ.map_add_eq_mul, χ.map_neg_eq_inv, AddChar.inv_apply_eq_conj]
  ring

private theorem coarse_parseval (g : U → ℂ) :
    ∑ χ : AddChar U ℂ, ‖coarseSum g χ‖ ^ 2 =
      (Fintype.card U : ℝ) * ∑ u, ‖g u‖ ^ 2 := by
  classical
  have h : (∑ χ : AddChar U ℂ, ((‖coarseSum g χ‖ ^ 2 : ℝ) : ℂ)) =
      (Fintype.card U : ℂ) * ∑ u, ((‖g u‖ ^ 2 : ℝ) : ℂ) := by
    simp_rw [coarse_sq]
    rw [Finset.sum_comm]
    calc
      _ = ∑ u, ∑ w, ∑ χ : AddChar U ℂ, g u * conj (g w) * χ (u - w) := by
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.sum_comm]
      _ = _ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        simp_rw [← Finset.mul_sum, AddChar.sum_apply_eq_ite, sub_eq_zero]
        rw [Finset.sum_eq_single u]
        · rw [if_pos rfl, Complex.sq_norm, ← Complex.mul_conj]
          ring
        · intro w _ hw
          simp [Ne.symm hw]
        · simp
  exact_mod_cast h

/-- The ambient-normalized transform at the product character (χ, ψ). -/
def globalCoeff (D : ℝ) (f : U × V → ℝ) (χ : AddChar U ℂ) (ψ : AddChar V ℂ) : ℂ :=
  (∑ p : U × V, (f p : ℂ) * (χ p.1 * ψ p.2)) / (D : ℂ)

/-- Local normalization D / |U|, so averaging local energies gives the global energy. -/
def localCoeff (D : ℝ) (f : U × V → ℝ) (u : U) (ψ : AddChar V ℂ) : ℂ :=
  (∑ v, (f (u, v) : ℂ) * ψ v) / ((D / (Fintype.card U : ℝ) : ℝ) : ℂ)

private theorem global_from_local (D : ℝ) (hD : D ≠ 0) (f : U × V → ℝ)
    (χ : AddChar U ℂ) (ψ : AddChar V ℂ) :
    globalCoeff D f χ ψ =
      coarseSum (fun u => localCoeff D f u ψ) χ / (Fintype.card U : ℂ) := by
  have hU : (Fintype.card U : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hd : (D : ℂ) ≠ 0 := by exact_mod_cast hD
  unfold globalCoeff coarseSum localCoeff
  simp only [Fintype.sum_prod_type, Finset.sum_div, Finset.sum_mul,
    Complex.ofReal_div, Complex.ofReal_natCast]
  refine Finset.sum_congr rfl fun u _ => ?_
  refine Finset.sum_congr rfl fun v _ => ?_
  field_simp


theorem energy_over_label (D : ℝ) (hD : D ≠ 0) (f : U × V → ℝ) (ψ : AddChar V ℂ) :
    ∑ χ : AddChar U ℂ, ‖globalCoeff D f χ ψ‖ ^ 2 =
      (∑ u, ‖localCoeff D f u ψ‖ ^ 2) / (Fintype.card U : ℝ) := by
  have hU : (Fintype.card U : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp_rw [global_from_local D hD f, norm_div, Complex.norm_natCast, div_pow]
  rw [← Finset.sum_div, coarse_parseval]
  field_simp

def localEnergy (D : ℝ) (f : U × V → ℝ) (L : Finset (AddChar V ℂ)) (u : U) : ℝ :=
  ∑ ψ ∈ L, ‖localCoeff D f u ψ‖ ^ 2

/-- Keep an arbitrary chosen finite set of fine-frequency labels. -/
theorem average_energy (D : ℝ) (hD : D ≠ 0) (f : U × V → ℝ) (L : Finset (AddChar V ℂ)) :
    ∑ p ∈ L ×ˢ (Finset.univ : Finset (AddChar U ℂ)), ‖globalCoeff D f p.2 p.1‖ ^ 2 =
      (∑ u, localEnergy D f L u) / (Fintype.card U : ℝ) := by
  rw [Finset.sum_product]
  simp_rw [energy_over_label D hD f]
  unfold localEnergy
  rw [← Finset.sum_div, Finset.sum_comm]

/-- Count distinct large product frequencies lying above the chosen nonzero labels. -/
theorem average_lower_bound (D : ℝ) (hD : D ≠ 0) (f : U × V → ℝ)
    (span : Finset (AddChar V ℂ)) (P : Finset (AddChar V ℂ × AddChar U ℂ))
    (hP : P ⊆ span.erase 0 ×ˢ Finset.univ) {s : ℝ} (hs : 0 ≤ s)
    (hlarge : ∀ p ∈ P, s ≤ ‖globalCoeff D f p.2 p.1‖) :
    (P.card : ℝ) * s ^ 2 ≤
      (∑ u, localEnergy D f (span.erase 0) u) / (Fintype.card U : ℝ) := by
  classical
  rw [← average_energy D hD f]
  calc
    _ = ∑ _p ∈ P, s ^ 2 := by simp [nsmul_eq_mul]
    _ ≤ ∑ p ∈ P, ‖globalCoeff D f p.2 p.1‖ ^ 2 :=
      Finset.sum_le_sum fun p hp => pow_le_pow_left₀ hs (hlarge p hp) 2
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hP fun p _ _ => sq_nonneg _

end SpanFiberEnergy

#print axioms SpanFiberEnergy.energy_over_label
#print axioms SpanFiberEnergy.average_energy
#print axioms SpanFiberEnergy.average_lower_bound

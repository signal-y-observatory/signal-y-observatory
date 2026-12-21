import AffineFiberEnergy

/-! The variance decomposition in Bateman–Katz, Proposition 8.3,
in a product chart for two nested affine quotients. -/

open scoped BigOperators

noncomputable section

namespace NestedFiberVariance

open AffineFiberEnergy

variable {U V : Type*} [Fintype U] [Fintype V] [Nonempty V]

/-- Subtracting the slice mean leaves residuals with zero sum. -/
theorem sum_deviation (g : V → ℝ) : ∑ v, (g v - mean g) = 0 := by
  have h : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [mean, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp
  ring

theorem split_slice (g : V → ℝ) (m : ℝ) :
    ∑ v, (g v - m) ^ 2 =
      (Fintype.card V : ℝ) * (mean g - m) ^ 2 + ∑ v, (g v - mean g) ^ 2 := by
  have h (v : V) : (g v - m) ^ 2 =
      (mean g - m) ^ 2 + 2 * (mean g - m) * (g v - mean g) + (g v - mean g) ^ 2 := by
    ring
  simp only [h, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← Finset.mul_sum, sum_deviation]
  ring

theorem variance_split (f : U × V → ℝ) (m : ℝ) :
    ∑ p, (f p - m) ^ 2 =
      (Fintype.card V : ℝ) * (∑ u, (mean (fun v => f (u, v)) - m) ^ 2) +
        ∑ u, ∑ v, (f (u, v) - mean (fun w => f (u, w))) ^ 2 := by
  rw [Fintype.sum_prod_type]
  calc
    _ = ∑ u, ((Fintype.card V : ℝ) * (mean (fun v => f (u, v)) - m) ^ 2 +
        ∑ v, (f (u, v) - mean (fun w => f (u, w))) ^ 2) := by
      refine Finset.sum_congr rfl fun u _ => ?_
      exact split_slice (fun v => f (u, v)) m
    _ = _ := by rw [Finset.sum_add_distrib, Finset.mul_sum]

def coarseMass (f : U × V → ℝ) (u : U) : ℝ := ∑ v, f (u, v)

omit [Nonempty V] in
theorem mean_coarse (f : U × V → ℝ) :
    mean f = mean (coarseMass f) / (Fintype.card V : ℝ) := by
  simp only [mean, coarseMass, Fintype.card_prod, Nat.cast_mul, Fintype.sum_prod_type, div_div]

section Fourier

variable [AddCommGroup U] [AddCommGroup V]

/-- Nontrivial Fourier energy with transform normalization 1 / D. -/
def energy {Q : Type*} [AddCommGroup Q] [Fintype Q] (D : ℝ) (g : Q → ℝ) : ℝ := by
  classical
  exact (∑ χ ∈ Finset.univ.erase (0 : AddChar Q ℂ), ‖coeff g χ‖ ^ 2) / D ^ 2

theorem energy_eq {Q : Type*} [AddCommGroup Q] [Fintype Q] (D : ℝ) (g : Q → ℝ) :
    energy D g = ((Fintype.card Q : ℝ) / D ^ 2) * ∑ x, (g x - mean g) ^ 2 := by
  classical
  rw [energy, centered_energy]
  ring

/-- The normalization in Proposition 8.3: use D on the full chart and coarse
marginal, D / |U| within each coarse slice, then average local energies. -/
theorem nested_energy_split (D : ℝ) (hD : D ≠ 0) (f : U × V → ℝ) :
    energy D f = energy D (coarseMass f) +
      (∑ u, energy (D / (Fintype.card U : ℝ)) (fun v => f (u, v))) /
        (Fintype.card U : ℝ) := by
  have hU : (Fintype.card U : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hV : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hb :
      (∑ u, (mean (fun v => f (u, v)) - mean f) ^ 2) =
        (∑ u, (coarseMass f u - mean (coarseMass f)) ^ 2) / (Fintype.card V : ℝ) ^ 2 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [mean_coarse]
    change (coarseMass f u / (Fintype.card V : ℝ) -
      mean (coarseMass f) / (Fintype.card V : ℝ)) ^ 2 = _
    rw [← sub_div, div_pow]
  simp only [energy_eq, Fintype.card_prod, Nat.cast_mul]
  rw [variance_split, hb, ← Finset.mul_sum]
  field_simp

end Fourier

end NestedFiberVariance

#print axioms NestedFiberVariance.variance_split
#print axioms NestedFiberVariance.nested_energy_split

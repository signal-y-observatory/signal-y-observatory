import AffineFiberEnergy
import Mathlib.GroupTheory.Index
import Mathlib.Tactic.Linarith

/-! Finite energy and frequency-count estimates behind Proposition 3.3. -/

open scoped BigOperators Classical
noncomputable section

namespace QuotientDensityCeiling

/-- A nonnegative distribution with mean rho and cap rho + delta has
mean squared deviation at most rho * delta. -/
theorem variance_cap {I : Type*} [Fintype I] (f : I → ℝ) (rho delta : ℝ)
    (hsum : ∑ i, f i = (Fintype.card I : ℝ) * rho)
    (hn : ∀ i, 0 ≤ f i) (hc : ∀ i, f i ≤ rho + delta) :
    ∑ i, (f i - rho) ^ 2 ≤ (Fintype.card I : ℝ) * (rho * delta) := by
  have hsq : (∑ i, f i ^ 2) ≤ (rho + delta) * ((Fintype.card I : ℝ) * rho) := by
    rw [← hsum, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right (hc i) (hn i)
  have hex : ∑ i, (f i - rho) ^ 2 = (∑ i, f i ^ 2) - (Fintype.card I : ℝ) * rho ^ 2 := by
    calc
      _ = ∑ i, (f i ^ 2 - (2 * rho) * f i + rho ^ 2) := by
        refine Finset.sum_congr rfl fun _ _ => ?_
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum]
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring
  rw [hex]
  nlinarith only [hsq]

variable {G Q : Type*} [Fintype G] [Nonempty G] [AddCommGroup Q] [Fintype Q]

def density (A : Finset G) : ℝ := (A.card : ℝ) / (Fintype.card G : ℝ)

def cellDensity (A : Finset G) (q : G → Q) (v : Q) : ℝ :=
  ((Fintype.card Q : ℝ) / (Fintype.card G : ℝ)) * (AffineFiberEnergy.fiberSize A q v : ℝ)

def coeff (A : Finset G) (q : G → Q) (ψ : AddChar Q ℂ) : ℂ :=
  (∑ x ∈ A, ψ (q x)) / (Fintype.card G : ℂ)

def energy (A : Finset G) (q : G → Q) : ℝ :=
  ∑ ψ ∈ Finset.univ.erase 0, ‖coeff A q ψ‖ ^ 2

omit [Nonempty G] in
theorem sum_cellDensity (A : Finset G) (q : G → Q) :
    ∑ v, cellDensity A q v = (Fintype.card Q : ℝ) * density A := by
  unfold cellDensity density
  rw [← Finset.mul_sum, AffineFiberEnergy.sum_fiberSize]
  ring

theorem energy_eq_density_variance (A : Finset G) (q : G → Q) :
    energy A q =
      (∑ v, (cellDensity A q v - density A) ^ 2) / (Fintype.card Q : ℝ) := by
  have hQ : (Fintype.card Q : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hG : (Fintype.card G : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hs (v : Q) : (cellDensity A q v - density A) ^ 2 =
      ((Fintype.card Q : ℝ) / (Fintype.card G : ℝ)) ^ 2 *
      ((AffineFiberEnergy.fiberSize A q v : ℝ) - (A.card : ℝ) / (Fintype.card Q : ℝ)) ^ 2 := by
    unfold cellDensity density
    field_simp
  unfold energy coeff
  rw [AffineFiberEnergy.affine_fiber_energy A q]
  simp_rw [hs]
  rw [← Finset.mul_sum]
  field_simp

theorem energy_cap (A : Finset G) (q : G → Q) (delta : ℝ)
    (hc : ∀ v, cellDensity A q v ≤ density A + delta) :
    energy A q ≤ density A * delta := by
  have hQ : (0 : ℝ) < Fintype.card Q := by exact_mod_cast Fintype.card_pos
  have hG : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  rw [energy_eq_density_variance]
  apply (div_le_iff₀ hQ).2
  rw [mul_comm (density A * delta)]
  exact variance_cap _ _ _ (sum_cellDensity A q)
    (fun _ => mul_nonneg (div_nonneg hQ.le hG.le) (Nat.cast_nonneg _)) hc

/-- This is the relative-increment form. Take eta proportional to the codimension
when the no-increment hypothesis supplies that ceiling. -/
theorem relative_energy_cap (A : Finset G) (q : G → Q) (eta : ℝ)
    (hc : ∀ v, cellDensity A q v ≤ density A * (1 + eta)) :
    energy A q ≤ density A ^ 2 * eta := by
  calc
    _ ≤ density A * (density A * eta) := energy_cap A q _ (fun v => by
      convert hc v using 1
      ring)
    _ = _ := by ring

/-- The same ceiling also controls how many distinct nontrivial modes reach a threshold. -/
theorem large_mode_count (A : Finset G) (q : G → Q) (eta : ℝ)
    (hc : ∀ v, cellDensity A q v ≤ density A * (1 + eta))
    (P : Finset (AddChar Q ℂ)) (hP : P ⊆ Finset.univ.erase 0)
    {s : ℝ} (hs : 0 ≤ s) (hlarge : ∀ ψ ∈ P, s ≤ ‖coeff A q ψ‖) :
    (P.card : ℝ) * s ^ 2 ≤ density A ^ 2 * eta := by
  calc
    _ = ∑ _ψ ∈ P, s ^ 2 := by simp [nsmul_eq_mul]
    _ ≤ ∑ ψ ∈ P, ‖coeff A q ψ‖ ^ 2 :=
      Finset.sum_le_sum fun ψ hψ => pow_le_pow_left₀ hs (hlarge ψ hψ) 2
    _ ≤ energy A q := Finset.sum_le_sum_of_subset_of_nonneg hP (fun ψ _ _ => sq_nonneg _)
    _ ≤ _ := relative_energy_cap A q eta hc

/-- If the retained fiber loses at most a fraction b of the ambient density,
an ambient increment cap becomes this explicit, possibly larger, local cap. -/
theorem inherit_relative_ceiling {ambient fiberMean sub b a : ℝ}
    (hb : b < 1) (ha : 0 ≤ 1 + a)
    (hretained : ambient * (1 - b) ≤ fiberMean) (hsub : sub ≤ ambient * (1 + a)) :
    sub ≤ fiberMean * (1 + (a + b) / (1 - b)) := by
  have hp : 0 < 1 - b := sub_pos.mpr hb
  have he : 1 + (a + b) / (1 - b) = (1 + a) / (1 - b) := by
    field_simp [hp.ne']; ring
  rw [he]
  apply hsub.trans
  have hmul := mul_le_mul_of_nonneg_right hretained (div_nonneg ha hp.le)
  have hid : ambient * (1 - b) * ((1 + a) / (1 - b)) = ambient * (1 + a) := by
    field_simp [hp.ne']
  simpa only [hid] using hmul

section ActualCosets

variable {X : Type*} [AddCommGroup X] [Fintype X]
    (H : AddSubgroup X) [Fintype H] [Fintype (X ⧸ H)]

/-- On an additive quotient the normalized cell size is the actual affine coset density:
every coset has the cardinality of the subgroup. -/
theorem cellDensity_coset (A : Finset X) (v : X ⧸ H) :
    cellDensity A (QuotientAddGroup.mk' H) v =
      (AffineFiberEnergy.fiberSize A (QuotientAddGroup.mk' H) v : ℝ) / (Fintype.card H : ℝ) := by
  have hQ : (Fintype.card (X ⧸ H) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hH : (Fintype.card H : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hcard : (Fintype.card X : ℝ) = (Fintype.card (X ⧸ H) : ℝ) * (Fintype.card H : ℝ) := by
    exact_mod_cast (by simpa only [Nat.card_eq_fintype_card] using
      H.card_eq_card_quotient_mul_card_addSubgroup :
      Fintype.card X = Fintype.card (X ⧸ H) * Fintype.card H)
  unfold cellDensity
  rw [hcard]
  field_simp

/-- The no-increment ceiling is supplied in coset density units; the resulting bound
is in ambient Fourier units. The parameter d is the quotient codimension budget. -/
theorem quotient_dimension_cap (A : Finset X) (d : ℕ) (τ : ℝ)
    (hc : ∀ v : X ⧸ H,
      (AffineFiberEnergy.fiberSize A (QuotientAddGroup.mk' H) v : ℝ) / (Fintype.card H : ℝ) ≤
        density A * (1 + (d : ℝ) * τ)) :
    energy A (QuotientAddGroup.mk' H) ≤ density A ^ 2 * (d : ℝ) * τ := by
  calc
    _ ≤ density A ^ 2 * ((d : ℝ) * τ) :=
      relative_energy_cap A (QuotientAddGroup.mk' H) _ (fun v => by
        rw [cellDensity_coset H]
        exact hc v)
    _ = _ := by rw [mul_assoc]

/-- Accept ambient ceilings on subfibers without substituting the ambient mean
for the retained fiber mean. -/
theorem inherited_quotient_cap (A : Finset X) (ambient a b : ℝ)
    (hb : b < 1) (ha : 0 ≤ 1 + a)
    (hretained : ambient * (1 - b) ≤ density A)
    (hsub : ∀ v : X ⧸ H,
      (AffineFiberEnergy.fiberSize A (QuotientAddGroup.mk' H) v : ℝ) / (Fintype.card H : ℝ) ≤
        ambient * (1 + a)) :
    energy A (QuotientAddGroup.mk' H) ≤ density A ^ 2 * ((a + b) / (1 - b)) := by
  refine relative_energy_cap A (QuotientAddGroup.mk' H) _ fun v => ?_
  rw [cellDensity_coset H]
  exact inherit_relative_ceiling hb ha hretained (hsub v)

end ActualCosets

end QuotientDensityCeiling

#print axioms QuotientDensityCeiling.variance_cap
#print axioms QuotientDensityCeiling.energy_eq_density_variance
#print axioms QuotientDensityCeiling.relative_energy_cap
#print axioms QuotientDensityCeiling.large_mode_count
#print axioms QuotientDensityCeiling.cellDensity_coset
#print axioms QuotientDensityCeiling.quotient_dimension_cap
#print axioms QuotientDensityCeiling.inherited_quotient_cap

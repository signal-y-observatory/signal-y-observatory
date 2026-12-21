import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! A finite quotient form of Bateman–Katz, Proposition 8.2. -/

open scoped BigOperators ComplexConjugate

noncomputable section

namespace AffineFiberEnergy

variable {Q : Type*} [AddCommGroup Q] [Fintype Q]

def coeff (f : Q → ℝ) (χ : AddChar Q ℂ) : ℂ :=
  ∑ v, (f v : ℂ) * χ v

private theorem coeff_sq (f : Q → ℝ) (χ : AddChar Q ℂ) :
    ((‖coeff f χ‖ ^ 2 : ℝ) : ℂ) =
      ∑ v, ∑ w, (f v : ℂ) * (f w : ℂ) * χ (v - w) := by
  rw [Complex.sq_norm, ← Complex.mul_conj, coeff, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [map_mul, Complex.conj_ofReal, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [sub_eq_add_neg, χ.map_add_eq_mul, χ.map_neg_eq_inv,
    AddChar.inv_apply_eq_conj]
  ring

theorem parseval (f : Q → ℝ) :
    ∑ χ : AddChar Q ℂ, ‖coeff f χ‖ ^ 2 = (Fintype.card Q : ℝ) * ∑ v, f v ^ 2 := by
  classical
  have h : (∑ χ : AddChar Q ℂ, ((‖coeff f χ‖ ^ 2 : ℝ) : ℂ)) =
      (Fintype.card Q : ℂ) * ∑ v, (f v : ℂ) ^ 2 := by
    simp_rw [coeff_sq]
    rw [Finset.sum_comm]
    calc
      _ = ∑ v, ∑ w, ∑ χ : AddChar Q ℂ, (f v : ℂ) * (f w : ℂ) * χ (v - w) := by
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [Finset.sum_comm]
      _ = _ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        simp_rw [← Finset.mul_sum, AddChar.sum_apply_eq_ite, sub_eq_zero]
        rw [Finset.sum_eq_single v]
        · simp
          ring
        · intro w _ hw
          simp [Ne.symm hw]
        · simp
  exact_mod_cast h

def mean (f : Q → ℝ) : ℝ := (∑ v, f v) / (Fintype.card Q : ℝ)

theorem centered_energy (f : Q → ℝ) :
    ∑ χ ∈ (Finset.univ.erase (0 : AddChar Q ℂ)), ‖coeff f χ‖ ^ 2 =
      (Fintype.card Q : ℝ) * ∑ v, (f v - mean f) ^ 2 := by
  classical
  let g : Q → ℝ := fun v => f v - mean f
  have hcard : (Fintype.card Q : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hg : ∑ v, g v = 0 := by
    dsimp [g, mean]
    rw [Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
    ring
  have hzero : coeff g 0 = 0 := by
    simpa [coeff, ← Complex.ofReal_sum] using congrArg Complex.ofReal hg
  have hχ (χ : AddChar Q ℂ) (hne : χ ≠ 0) : coeff g χ = coeff f χ := by
    have hz := (AddChar.sum_eq_zero_iff_ne_zero (ψ := χ)).2 hne
    simp [coeff, g, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hz]
  calc
    _ = ∑ χ ∈ Finset.univ.erase (0 : AddChar Q ℂ), ‖coeff g χ‖ ^ 2 := by
      refine Finset.sum_congr rfl fun χ hmem => ?_
      rw [hχ χ (Finset.mem_erase.mp hmem).1]
    _ = ∑ χ : AddChar Q ℂ, ‖coeff g χ‖ ^ 2 := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : AddChar Q ℂ)), hzero]
      simp
    _ = _ := parseval g

variable {X : Type*}

def fiberSize (A : Finset X) (q : X → Q) (v : Q) : ℕ := by
  classical
  exact (A.filter fun x => q x = v).card

theorem coeff_eq_pullback (A : Finset X) (q : X → Q) (χ : AddChar Q ℂ) :
    coeff (fun v => (fiberSize A q v : ℝ)) χ = ∑ x ∈ A, χ (q x) := by
  classical
  unfold coeff
  rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ)
    (fun x _ => Finset.mem_univ (q x)) (fun x => χ (q x))]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [show (∑ x ∈ A.filter (fun x => q x = v), χ (q x)) =
      ∑ _ ∈ A.filter (fun x => q x = v), χ v from
    Finset.sum_congr rfl fun x hx => congrArg χ (Finset.mem_filter.mp hx).2]
  simp [fiberSize, nsmul_eq_mul]

theorem sum_fiberSize (A : Finset X) (q : X → Q) :
    ∑ v, (fiberSize A q v : ℝ) = (A.card : ℝ) := by
  have h := coeff_eq_pullback A q (0 : AddChar Q ℂ)
  simp [coeff] at h
  exact_mod_cast h

theorem affine_fiber_energy [Fintype X] [Nonempty X] (A : Finset X) (q : X → Q) :
    ∑ χ ∈ (Finset.univ.erase (0 : AddChar Q ℂ)),
        ‖(∑ x ∈ A, χ (q x)) / (Fintype.card X : ℂ)‖ ^ 2 =
      ((Fintype.card Q : ℝ) / (Fintype.card X : ℝ) ^ 2) *
        ∑ v, ((fiberSize A q v : ℝ) - (A.card : ℝ) / (Fintype.card Q : ℝ)) ^ 2 := by
  classical
  simp_rw [← coeff_eq_pullback A q, norm_div, Complex.norm_natCast, div_pow]
  rw [← Finset.sum_div, centered_energy]
  simp only [mean, sum_fiberSize]
  ring

section Quotient

variable [AddCommGroup X] (K : AddSubgroup X)

theorem same_fiber_iff (x y : X) :
    QuotientAddGroup.mk' K x = QuotientAddGroup.mk' K y ↔ x - y ∈ K :=
  QuotientAddGroup.eq_iff_sub_mem

theorem quotient_fiber_energy [Fintype X] [Fintype (X ⧸ K)] (A : Finset X) :
    ∑ χ ∈ (Finset.univ.erase (0 : AddChar (X ⧸ K) ℂ)),
        ‖(∑ x ∈ A, χ (QuotientAddGroup.mk' K x)) / (Fintype.card X : ℂ)‖ ^ 2 =
      ((Fintype.card (X ⧸ K) : ℝ) / (Fintype.card X : ℝ) ^ 2) *
        ∑ v, ((fiberSize A (QuotientAddGroup.mk' K) v : ℝ) -
          (A.card : ℝ) / (Fintype.card (X ⧸ K) : ℝ)) ^ 2 :=
  affine_fiber_energy A (QuotientAddGroup.mk' K)

end Quotient

end AffineFiberEnergy

#print axioms AffineFiberEnergy.same_fiber_iff
#print axioms AffineFiberEnergy.quotient_fiber_energy

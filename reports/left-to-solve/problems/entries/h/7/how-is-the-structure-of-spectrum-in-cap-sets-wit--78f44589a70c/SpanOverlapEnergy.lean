import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Tactic.Ring

/-! Weighted multiplicities in the overlap step of the cap-set spectrum argument. -/

open scoped BigOperators

noncomputable section

namespace SpanOverlapEnergy

variable {X ι : Type*} [DecidableEq X]

def hit (S : Finset X) (x : X) : ℝ := if x ∈ S then 1 else 0

def mass (Ω : Finset X) (w : X → ℝ) (S : Finset X) : ℝ :=
  ∑ x ∈ Ω, w x * hit S x

def multiplicity (I : Finset ι) (S : ι → Finset X) (x : X) : ℝ :=
  ∑ i ∈ I, hit (S i) x

theorem hit_inter (A B : Finset X) (x : X) :
    hit (A ∩ B) x = hit A x * hit B x := by
  by_cases ha : x ∈ A <;> by_cases hb : x ∈ B <;> simp [hit, ha, hb]

theorem total_mass (Ω : Finset X) (w : X → ℝ) (I : Finset ι) (S : ι → Finset X) :
    ∑ i ∈ I, mass Ω w (S i) = ∑ x ∈ Ω, w x * multiplicity I S x := by
  unfold mass multiplicity
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]

/-- A frequency of multiplicity k contributes its weight to k² ordered pairs. -/
theorem total_overlap (Ω : Finset X) (w : X → ℝ) (I : Finset ι) (S : ι → Finset X) :
    ∑ i ∈ I, ∑ j ∈ I, mass Ω w (S i ∩ S j) =
      ∑ x ∈ Ω, w x * (multiplicity I S x) ^ 2 := by
  simp only [mass, hit_inter, ← mul_assoc]
  calc
    _ = ∑ i ∈ I, ∑ x ∈ Ω, ∑ j ∈ I, (w x * hit (S i) x) * hit (S j) x := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
    _ = ∑ x ∈ Ω, ∑ i ∈ I, ∑ j ∈ I, (w x * hit (S i) x) * hit (S j) x :=
      Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl fun x _ => ?_
      calc
        _ = ∑ i ∈ I, (w x * hit (S i) x) * multiplicity I S x := by
          simp only [multiplicity, Finset.mul_sum]
        _ = (w x * multiplicity I S x) * multiplicity I S x := by
          rw [← Finset.sum_mul, multiplicity, ← Finset.mul_sum]
        _ = _ := by ring

/-- No independence assumption; both sums count ordered pairs including self-pairs. -/
theorem shared_energy (Ω : Finset X) (w : X → ℝ) (hw : ∀ x ∈ Ω, 0 ≤ w x)
    (I : Finset ι) (S : ι → Finset X) :
    (∑ i ∈ I, mass Ω w (S i)) ^ 2 ≤
      (∑ x ∈ Ω, w x) * ∑ i ∈ I, ∑ j ∈ I, mass Ω w (S i ∩ S j) := by
  rw [total_mass, total_overlap]
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Ω hw
    (fun x hx => mul_nonneg (hw x hx) (sq_nonneg _)) (fun x _ => ?_)
  ring_nf
  exact le_rfl

/-- With mass at least q in each span, the sum of shared energies is at least
(I.card * q)^2 / total ambient mass. Restrict Ω to exclude the zero frequency. -/
theorem shared_energy_of_each (Ω : Finset X) (w : X → ℝ) (hw : ∀ x ∈ Ω, 0 ≤ w x)
    (hpos : 0 < ∑ x ∈ Ω, w x) (I : Finset ι) (S : ι → Finset X) {q : ℝ}
    (hq : 0 ≤ q) (he : ∀ i ∈ I, q ≤ mass Ω w (S i)) :
    ((I.card : ℝ) * q) ^ 2 / (∑ x ∈ Ω, w x) ≤
      ∑ i ∈ I, ∑ j ∈ I, mass Ω w (S i ∩ S j) := by
  apply (div_le_iff₀ hpos).2
  have hsum : (I.card : ℝ) * q ≤ ∑ i ∈ I, mass Ω w (S i) := by
    simpa [nsmul_eq_mul] using (Finset.sum_le_sum he)
  calc
    _ ≤ (∑ i ∈ I, mass Ω w (S i)) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) hq) hsum 2
    _ ≤ (∑ x ∈ Ω, w x) * ∑ i ∈ I, ∑ j ∈ I, mass Ω w (S i ∩ S j) :=
      shared_energy Ω w hw I S
    _ = _ := mul_comm _ _

/-- Removing self-pairs subtracts exactly the sum of the individual masses. -/
theorem distinct_pair_bound [DecidableEq ι] (Ω : Finset X) (w : X → ℝ)
    (hw : ∀ x ∈ Ω, 0 ≤ w x) (hpos : 0 < ∑ x ∈ Ω, w x)
    (I : Finset ι) (S : ι → Finset X) {q : ℝ}
    (hq : 0 ≤ q) (he : ∀ i ∈ I, q ≤ mass Ω w (S i)) :
    ((I.card : ℝ) * q) ^ 2 / (∑ x ∈ Ω, w x) - (∑ i ∈ I, mass Ω w (S i)) ≤
      ∑ i ∈ I, ∑ j ∈ I.erase i, mass Ω w (S i ∩ S j) := by
  apply sub_le_iff_le_add.mpr
  rw [← Finset.sum_add_distrib]
  have h : (∑ i ∈ I, ((∑ j ∈ I.erase i, mass Ω w (S i ∩ S j)) + mass Ω w (S i))) =
      ∑ i ∈ I, ∑ j ∈ I, mass Ω w (S i ∩ S j) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    simpa using Finset.sum_erase_add I (fun j => mass Ω w (S i ∩ S j)) hi
  rw [h]
  exact shared_energy_of_each Ω w hw hpos I S hq he

end SpanOverlapEnergy

#print axioms SpanOverlapEnergy.total_overlap
#print axioms SpanOverlapEnergy.shared_energy
#print axioms SpanOverlapEnergy.shared_energy_of_each
#print axioms SpanOverlapEnergy.distinct_pair_bound

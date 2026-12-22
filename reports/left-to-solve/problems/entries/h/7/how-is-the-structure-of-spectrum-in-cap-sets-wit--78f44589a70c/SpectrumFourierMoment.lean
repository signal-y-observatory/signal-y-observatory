import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-! The full ordered sum-collision energy is exactly the Fourier moment.
All repetitions are retained. No cap-set or sparsity assumption is needed. -/
namespace SpectrumFourierMoment

open scoped BigOperators ComplexConjugate
open Finset

noncomputable section
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

def readSum {m : ℕ} (P : Finset G) (a : Fin m → ↥P) : G :=
  ∑ i, (a i : G)

def collisions (P : Finset G) (m : ℕ) : Finset ((Fin m → ↥P) × (Fin m → ↥P)) :=
  univ.filter fun a => readSum P a.1 = readSum P a.2

def rawFourier (P : Finset G) (χ : AddChar G ℂ) : ℂ :=
  ∑ x : ↥P, χ (x : G)

/-- The two halves of a full signed tuple are recovered without dropping
any original address. -/
def halves {m : ℕ} {X : Type*} : (Fin (2*m) → X) ≃ (Fin m → X) × (Fin m → X) where
  toFun a := (fun i => a ((Fin.castAdd m i).cast (by omega)),
    fun i => a ((Fin.natAdd m i).cast (by omega)))
  invFun p := fun i => Fin.addCases p.1 p.2 (i.cast (by omega))
  left_inv a := by
    funext i
    have h (j : Fin (m+m)) :
        Fin.addCases (fun k : Fin m => a ((Fin.castAdd m k).cast (by omega)))
          (fun k : Fin m => a ((Fin.natAdd m k).cast (by omega))) j =
          a (j.cast (by omega)) := by
      induction j using Fin.addCases <;> simp only [Fin.addCases_left, Fin.addCases_right]
    have hc : (i.cast (by omega : 2*m=m+m)).cast (by omega : m+m=2*m) = i :=
      Fin.ext rfl
    exact (h (i.cast (by omega))).trans (congrArg a hc)
  right_inv p := by
    ext i <;> simp only [Fin.cast_cast, Fin.cast_eq_self, Fin.addCases_left, Fin.addCases_right]

def signedRead {m : ℕ} (P : Finset G) (a : Fin (2*m) → ↥P) : G :=
  ∑ i, if i.val < m then (a i : G) else -(a i : G)

def signedTuples (P : Finset G) (m : ℕ) : Finset (Fin (2*m) → ↥P) :=
  univ.filter fun a => signedRead P a = 0

theorem signed_read_split {m : ℕ} (P : Finset G) (a : Fin (2*m) → ↥P) :
    signedRead P a = readSum P (halves a).1 - readSum P (halves a).2 := by
  unfold signedRead readSum
  rw [← Fin.sum_congr' _ (by omega : m+m=2*m), Fin.sum_univ_add]
  simp only [halves, Equiv.coe_fn_mk, Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd]
  have h₁ (i : Fin m) : i.val < m := i.isLt
  have h₂ (i : Fin m) : ¬ m+i.val < m := by omega
  simp only [h₁, h₂, if_true, if_false, Finset.sum_neg_distrib, sub_eq_add_neg]

theorem signed_count (P : Finset G) (m : ℕ) :
    (signedTuples P m).card = (collisions P m).card := by
  apply Finset.card_equiv halves
  intro a
  simp [signedTuples, collisions, signed_read_split, sub_eq_zero]

theorem char_sum {ι : Type*} (s : Finset ι) (f : ι → G) (χ : AddChar G ℂ) :
    χ (∑ i ∈ s, f i) = ∏ i ∈ s, χ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp [ha, AddChar.map_add_eq_mul, ih]

theorem power_sum (P : Finset G) (χ : AddChar G ℂ) (m : ℕ) :
    rawFourier P χ ^ m = ∑ a : Fin m → ↥P, χ (readSum P a) := by
  rw [rawFourier, Fintype.sum_pow]
  apply sum_congr rfl
  intro a _
  exact (char_sum univ (fun i => (a i : G)) χ).symm

theorem negative_power_sum (P : Finset G) (χ : AddChar G ℂ) (m : ℕ) :
    (conj (rawFourier P χ)) ^ m =
      ∑ a : Fin m → ↥P, χ (-readSum P a) := by
  rw [← map_pow, power_sum, map_sum]
  apply sum_congr rfl
  intro a _
  exact (AddChar.map_neg_eq_conj χ _).symm

theorem moment_expansion (P : Finset G) (χ : AddChar G ℂ) (m : ℕ) :
    ((‖rawFourier P χ‖ ^ (2*m) : ℝ) : ℂ) =
      ∑ a : (Fin m → ↥P) × (Fin m → ↥P), χ (readSum P a.1 - readSum P a.2) := by
  rw [pow_mul, ← Complex.normSq_eq_norm_sq, Complex.ofReal_pow, ← Complex.mul_conj,
    mul_pow, power_sum, negative_power_sum, Fintype.sum_prod_type, Finset.sum_mul]
  apply sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro b _
  rw [sub_eq_add_neg, AddChar.map_add_eq_mul]

theorem full_fourier_moment (P : Finset G) (m : ℕ) :
    ∑ χ : AddChar G ℂ, ‖rawFourier P χ‖ ^ (2*m) =
      (Fintype.card G : ℝ) * (collisions P m).card := by
  classical
  have h : ((∑ χ : AddChar G ℂ, ‖rawFourier P χ‖ ^ (2*m) : ℝ) : ℂ) =
      (Fintype.card G : ℂ) * (collisions P m).card := by
    rw [Complex.ofReal_sum]
    simp_rw [moment_expansion]
    rw [sum_comm]
    simp_rw [AddChar.sum_apply_eq_ite, sub_eq_zero]
    rw [← sum_filter]
    simp [collisions, mul_comm]
  exact_mod_cast h

/-- This is the same weighted tuple filter as the full-moment counting
bound: +1 on the first m positions, -1 on the remaining m. -/
theorem weighted_signed_count {F : Type*} [Field F] [Module F G]
    (P : Finset G) (m : ℕ) :
    (univ.filter (fun a : Fin (2*m) → ↥P =>
      (∑ i, (if i.val < m then (1 : F) else -1) • (a i : G)) = 0)).card =
      (collisions P m).card := by
  rw [← signed_count]
  apply congrArg Finset.card
  unfold signedTuples
  apply Finset.filter_congr
  intro a _
  simp [signedRead, ite_smul, one_smul, neg_smul]

theorem signed_fourier_moment (P : Finset G) (m : ℕ) :
    ∑ χ : AddChar G ℂ, ‖rawFourier P χ‖ ^ (2*m) =
      (Fintype.card G : ℝ) * (signedTuples P m).card := by
  rw [full_fourier_moment, signed_count]

/-- Match the raw sum to the finite-set sum used in the source normalization. -/
theorem raw_eq_sum (P : Finset G) (χ : AddChar G ℂ) :
    rawFourier P χ = ∑ x ∈ P, χ x := by
  unfold rawFourier
  exact P.sum_attach (fun x => χ x)

theorem weighted_fourier_moment {F : Type*} [Field F] [Module F G]
    (P : Finset G) (m : ℕ) :
    ∑ χ : AddChar G ℂ, ‖rawFourier P χ‖ ^ (2*m) =
    (Fintype.card G : ℝ) *
      (univ.filter (fun a : Fin (2*m) → ↥P =>
        (∑ i, (if i.val < m then (1 : F) else -1) • (a i : G)) = 0)).card := by
  rw [weighted_signed_count, full_fourier_moment]

#print axioms signed_count
#print axioms full_fourier_moment
#print axioms weighted_signed_count
#print axioms signed_fourier_moment
#print axioms weighted_fourier_moment
#print axioms raw_eq_sum
end
end SpectrumFourierMoment

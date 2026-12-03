import Mathlib.Tactic
import Mathlib.LinearAlgebra.Matrix.Block
import SignalY.NiemeierGlueBinding
open Matrix
namespace SignalY.NiemeierGlue
 def integerMatrix : Matrix (Fin 24) (Fin 24) Int := fun i j => entry rows i.val j.val
 theorem matrix_term_split (a b : Int) (r : Fin 4 → Fin 6 → Int) (h0 : r 0 0 = 0) (h1 : r 1 0 = 0) (k j : Fin 24) : normalizedCoeff a b r k.val * integerMatrix k j = (if k = 0 then a * integerMatrix 0 j else 0) + (if k = 6 then b * integerMatrix 6 j else 0) + (if k = j then 3 * r (Fin.ofNat 4 (j.val/6)) (Fin.ofNat 6 (j.val%6)) else 0) := by
  by_cases hk0 : k = 0
  · subst k
    by_cases hj : j = 0
    · subst j; simp [integerMatrix, normalizedCoeff, Fin.ofNat, h0]
    · simp [integerMatrix, normalizedCoeff, Ne.symm hj]
  · by_cases hk6 : k = 6
    · subst k
      by_cases hj : j = 6
      · subst j; simp [integerMatrix, normalizedCoeff, Fin.ofNat, h1]
      · simp [integerMatrix, normalizedCoeff, Ne.symm hj]
    · have hh0 : k.val ≠ 0 := fun h => hk0 (Fin.ext h)
      have hh6 : k.val ≠ 6 := fun h => hk6 (Fin.ext h)
      rw [integerMatrix, normalized_matrix_term a b r k.val j.val k.isLt j.isLt hh0 hh6]
      simp only [hk0,hk6,ite_false,zero_add]
      by_cases h : k = j
      · subst k; simp
      · have hv : k.val ≠ j.val := fun e => h (Fin.ext e)
        simp [h,hv]
#print axioms matrix_term_split
 theorem matrix_synthesis (a b : Int) (r : Fin 4 → Fin 6 → Int) (h0 : r 0 0 = 0) (h1 : r 1 0 = 0) (i : Fin 4) (j : Fin 6) : ((fun k : Fin 24 => normalizedCoeff a b r k.val) ᵥ* integerMatrix) ⟨6*i.val+j.val, by omega⟩ = rowSynth a b r i j := by
  let t : Fin 24 := ⟨6*i.val+j.val, by omega⟩
  change (∑ k : Fin 24, normalizedCoeff a b r k.val * integerMatrix k t) = _
  calc
    _ = ∑ k : Fin 24, ((if k = 0 then a * integerMatrix 0 t else 0) + (if k = 6 then b * integerMatrix 6 t else 0) + (if k = t then 3 * r (Fin.ofNat 4 (t.val/6)) (Fin.ofNat 6 (t.val%6)) else 0)) := Finset.sum_congr rfl (fun k _ => matrix_term_split a b r h0 h1 k t)
    _ = a * integerMatrix 0 t + b * integerMatrix 6 t + 3 * r (Fin.ofNat 4 (t.val/6)) (Fin.ofNat 6 (t.val%6)) := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      simp
    _ = _ := by
      have hi : Fin.ofNat 4 (t.val/6) = i := by apply Fin.ext; simp [t, Fin.ofNat] <;> omega
      have hj : Fin.ofNat 6 (t.val%6) = j := by apply Fin.ext; simp [t, Fin.ofNat] <;> omega
      rw [hi,hj]
      rfl
#print axioms matrix_synthesis
 theorem exact_matrix_carrier (x : Fin 4 → Fin 6 → Int) : exactCarrier x ↔ ∃ a b : Int, ∃ r : Fin 4 → Fin 6 → Int, r 0 0 = 0 ∧ r 1 0 = 0 ∧ ∀ (i : Fin 4) (j : Fin 6), ((fun k : Fin 24 => normalizedCoeff a b r k.val) ᵥ* integerMatrix) ⟨6*i.val+j.val, by omega⟩ = x i j := by
  rw [normalized_carrier_iff]
  constructor
  · rintro ⟨a,b,r,h0,h1,h⟩
    exact ⟨a,b,r,h0,h1,fun i j => (matrix_synthesis a b r h0 h1 i j).trans (h i j)⟩
  · rintro ⟨a,b,r,h0,h1,h⟩
    exact ⟨a,b,r,h0,h1,fun i j => (matrix_synthesis a b r h0 h1 i j).symm.trans (h i j)⟩
#print axioms exact_matrix_carrier
end SignalY.NiemeierGlue
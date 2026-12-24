import Mathlib

/-! A finite count bridge for a marked lattice simplex. The geometric
inputs are the simplex-class count and the bounded barycentric profile count.
They are discharged against the pinned catalog proof in the joined replay. -/

namespace SignalY.VolumeUniformBound

open Finset

/-- Each nonzero profile is a length-v integer vector in [-v,v].
Its multiplicity in one character class is in [0,2v²]. -/
def profileCapacity (q v : ℕ) : ℕ :=
  (2 * v ^ 2 + 1) ^ (q * (2 * v + 1) ^ v)

/-- Dimension-independent multiplier for positive normalized cap v. -/
def coefficient (L : ℕ → ℕ) (v : ℕ) : ℕ :=
  L v + ∑ q ∈ Icc 1 (v - 1), L q * profileCapacity q v

def upper (L : ℕ → ℕ) (d v : ℕ) : ℕ :=
  L v * (d + 2) ^ (v - 1) +
    ∑ q ∈ Icc 1 (v - 1), L q * (d + 2) ^ (q - 1) * profileCapacity q v

abbrev Box (v : ℕ) := ↥(Icc (-(v : ℤ)) (v : ℤ))
abbrev Profile (v : ℕ) := {a : Fin v → Box v // ∃ j, (a j).val ≠ 0}

theorem sparse_profile_count (q v : ℕ) :
    Fintype.card (Fin q → Profile v → Fin (2*v^2+1)) ≤ profileCapacity q v := by
  classical
  have hBox : Fintype.card (Box v) = 2*v+1 := by simp [Box]; omega
  have h : Fintype.card (Profile v) ≤ (2*v+1)^v :=
    (Fintype.card_subtype_le _).trans_eq (by simp [hBox])
  simp only [Fintype.card_fun, Fintype.card_fin, profileCapacity, ← pow_mul]
  rw [mul_comm (Fintype.card (Profile v)) q]
  exact Nat.pow_le_pow_right (by positivity) (Nat.mul_le_mul_left _ h)

/-- The all-zero profile is not counted independently. The source uses
the recovered total multiplicity of each character to determine it. -/
theorem zero_multiplicity_recovered {total a b rest : ℕ}
    (ha : a + rest = total) (hb : b + rest = total) : a = b := by
  omega

theorem upper_from_split (C : ℕ) (L code : ℕ → ℕ) (d v : ℕ)
    (hsplit : C ≤ code v +
      ∑ q ∈ Icc 1 (v-1), code q * profileCapacity q v)
    (hcode : ∀ q, 1 ≤ q → code q ≤ L q * (d+2)^(q-1))
    (hv : 1 ≤ v) : C ≤ upper L d v := by
  apply hsplit.trans
  unfold upper
  exact Nat.add_le_add (hcode v hv) (sum_le_sum fun q hq =>
    Nat.mul_le_mul_right _ (hcode q (mem_Icc.mp hq).1))

theorem upper_le_coefficient (L : ℕ → ℕ) (d v : ℕ) :
    upper L d v ≤ coefficient L v * (d+2)^(v-1) := by
  unfold upper coefficient
  rw [add_mul, sum_mul]
  apply Nat.add_le_add (le_refl _)
  apply sum_le_sum
  intro q hq
  have hqv : q - 1 ≤ v - 1 := by have := (mem_Icc.mp hq).2; omega
  calc
    L q * (d+2)^(q-1) * profileCapacity q v
        = (L q * profileCapacity q v) * (d+2)^(q-1) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hqv)

theorem upper_monotone_law (L1 L2 : ℕ → ℕ) (d v : ℕ)
    (h : ∀ q, L1 q ≤ L2 q) :
    upper L1 d v ≤ upper L2 d v := by
  unfold upper
  exact Nat.add_le_add (Nat.mul_le_mul_right _ (h v))
    (sum_le_sum fun q _ => Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ (h q)))

/-- Without a group-law enumeration, every binary-operation table
has q² entries, each drawn from q labels. -/
theorem law_table_count (q : ℕ) (ok : (Fin q → Fin q → Fin q) → Prop) :
    Nat.card {op : Fin q → Fin q → Fin q // ok op} ≤ q ^ (q*q) := by
  classical
  let _ : Fintype {op : Fin q → Fin q → Fin q // ok op} := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card]
  exact (Fintype.card_subtype_le _).trans_eq (by simp [← pow_mul])

end SignalY.VolumeUniformBound

#print axioms SignalY.VolumeUniformBound.sparse_profile_count
#print axioms SignalY.VolumeUniformBound.zero_multiplicity_recovered
#print axioms SignalY.VolumeUniformBound.upper_from_split
#print axioms SignalY.VolumeUniformBound.upper_le_coefficient
#print axioms SignalY.VolumeUniformBound.upper_monotone_law
#print axioms SignalY.VolumeUniformBound.law_table_count

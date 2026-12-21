import Mathlib.Data.Fintype.BigOperators
import Lean.Elab.Tactic.Omega

namespace FiniteAffineExtension

theorem three_pow_floor (d : ℕ) : 2*d+1 ≤ 3^d := by
  induction d with
  | zero => decide
  | succ d ih =>
    rw [Nat.pow_succ]
    omega

/-- Over a field of size greater than two, only a ternary line can fit. -/
theorem ternary_only {q m : ℕ} (hq : 2 < q) (hm : 3 ≤ m)
    (hfit : q^(m-2) ≤ m) : q = 3 ∧ m = 3 := by
  have hpow : 3^(m-2) ≤ q^(m-2) := Nat.pow_le_pow_left (by omega) _
  have hlow := three_pow_floor (m-2)
  have hm3 : m = 3 := by omega
  subst m
  change q^1 ≤ 3 at hfit
  rw [Nat.pow_one] at hfit
  exact ⟨by omega,rfl⟩

variable {P : Type*} [DecidableEq P]

/-- An enumeration of a completed flat can use at most one point outside A. -/
theorem erase_extension_eq_inter {A F : Finset P} {p : P}
    (hout : p ∉ A) (hcomplete : F ⊆ insert p A) : F.erase p = A ∩ F := by
  ext x
  constructor
  · intro hx
    obtain ⟨hne,hF⟩ := Finset.mem_erase.mp hx
    rcases Finset.mem_insert.mp (hcomplete hF) with he | hA
    · exact (hne he).elim
    · exact Finset.mem_inter.mpr ⟨hA,hF⟩
  · intro hx
    obtain ⟨hA,hF⟩ := Finset.mem_inter.mp hx
    exact Finset.mem_erase.mpr ⟨fun he => hout (he ▸ hA),hF⟩

/-- General position gives the per-flat intersection bound.
The flat size is supplied by its affine coordinate count. -/
theorem completed_flat_ternary {A F : Finset P} {p : P} {q m : ℕ}
    (hq : 2 < q) (hm : 3 ≤ m) (hout : p ∉ A) (hcomplete : F ⊆ insert p A)
    (hgeneral : (A ∩ F).card < m) (hflat : F.card = q^(m-2)) :
    q = 3 ∧ m = 3 ∧ p ∈ F ∧ (A ∩ F).card = 2 := by
  have he := erase_extension_eq_inter hout hcomplete
  have herase : (F.erase p).card < m := by
    rw [he]
    exact hgeneral
  have hfit : q^(m-2) ≤ m := by
    by_cases hp : p ∈ F
    · rw [Finset.card_erase_of_mem hp, hflat] at herase
      omega
    · rw [Finset.erase_eq_of_notMem hp, hflat] at herase
      omega
  obtain ⟨rfl,rfl⟩ := ternary_only hq hm hfit
  have hf3 : F.card = 3 := hflat
  have hp : p ∈ F := by
    by_contra hn
    rw [Finset.erase_eq_of_notMem hn,hf3] at herase
    omega
  refine ⟨rfl,rfl,hp,?_⟩
  rw [← he,Finset.card_erase_of_mem hp,hf3]

/-- A finite affine coordinate chart gives the exact size of the flat. -/
theorem flat_card_from_chart {P' K : Type*} [Fintype K] (F : Finset P') (d : ℕ)
    (chart : ↥F ≃ (Fin d → K)) : F.card = Fintype.card K ^ d := by
  classical
  calc
    F.card = Fintype.card ↥F := (Fintype.card_coe F).symm
    _ = Fintype.card (Fin d → K) := Fintype.card_congr chart
    _ = Fintype.card K ^ d := Fintype.card_pi_const K d

theorem completed_chart_ternary {K : Type*} [Fintype K] {A F : Finset P} {p : P}
    {m : ℕ} (hq : 2 < Fintype.card K) (hm : 3 ≤ m) (hout : p ∉ A)
    (hcomplete : F ⊆ insert p A) (hgeneral : (A ∩ F).card < m)
    (chart : ↥F ≃ (Fin (m-2) → K)) :
    Fintype.card K = 3 ∧ m = 3 ∧ p ∈ F ∧ (A ∩ F).card = 2 :=
  completed_flat_ternary hq hm hout hcomplete hgeneral (flat_card_from_chart F _ chart)

/-- In the example from the source discussion, a dependent triple is not a full line. -/
def exampleA : Finset (Fin 5 × Fin 5) := {(0,0),(0,1),(1,0)}
def exampleP : Fin 5 × Fin 5 := (0,2)
def exampleTriple : Finset (Fin 5 × Fin 5) := {(0,0),(0,1),(0,2)}
def exampleColumn : Finset (Fin 5 × Fin 5) := {(0,0),(0,1),(0,2),(0,3),(0,4)}

theorem five_point_line_distinction :
    exampleP ∉ exampleA ∧ exampleTriple.card = 3 ∧ exampleTriple ⊆ exampleColumn ∧
    exampleTriple ⊆ insert exampleP exampleA ∧
    ¬ ∃ F : Finset (Fin 5 × Fin 5), F.card = 5 ∧ F ⊆ insert exampleP exampleA := by
  refine ⟨by decide,by decide,by decide,by decide,?_⟩
  rintro ⟨F,hF,hsub⟩
  have h := Finset.card_le_card hsub
  have hc : (insert exampleP exampleA).card = 4 := by decide
  omega

#print axioms ternary_only
#print axioms erase_extension_eq_inter
#print axioms completed_flat_ternary
#print axioms completed_chart_ternary
#print axioms five_point_line_distinction

end FiniteAffineExtension

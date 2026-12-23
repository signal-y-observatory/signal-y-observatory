import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Erdős 1159: bounded intersections with every line.
Recover the first two moments from the same incidence relation.
The only plane-specific inputs here are the number of lines,
point degrees, and the unique line through distinct points. -/
namespace Erdos1159Blocking
open scoped BigOperators Classical
open Finset
variable {P L : Type*} [Fintype L]

def ind (I : L → P → Bool) (l : L) (p : P) : ℤ :=
  if I l p then 1 else 0

def hit (I : L → P → Bool) (S : Finset P) (l : L) : ℤ :=
  ∑ p ∈ S, ind I l p

theorem indicator_count {T : Type*} (F : Finset T) (f : T → Bool) :
    (∑ x ∈ F, if f x then (1:ℤ) else 0) =
      ((F.filter fun x => f x = true).card : ℤ) := by
  rw [← Finset.sum_filter]
  simp

omit [Fintype L] in
theorem hit_count (I : L → P → Bool) (S : Finset P) (l : L) :
    hit I S l = ((S.filter fun p => I l p = true).card : ℤ) :=
  indicator_count S (I l)

theorem column_count (I : L → P → Bool) (q : ℕ)
    (hdeg : ∀ p, (Finset.univ.filter fun l => I l p = true).card = q+1)
    (p : P) : ∑ l, ind I l p = (q:ℤ)+1 := by
  rw [show (∑ l, ind I l p) =
      ((Finset.univ.filter fun l => I l p = true).card : ℤ) from
    indicator_count Finset.univ (fun l => I l p), hdeg]
  norm_cast

/-- Two original points recover exactly one common line unless the
two points coincide; the diagonal retains its full point degree. -/
theorem pair_count (I : L → P → Bool) (q : ℕ)
    (hdeg : ∀ p, (Finset.univ.filter fun l => I l p = true).card = q+1)
    (huniq : ∀ p r, p ≠ r → ∃! l, I l p = true ∧ I l r = true)
    (p r : P) :
    (∑ l, ind I l p * ind I l r) = if p=r then (q:ℤ)+1 else 1 := by
  classical
  by_cases h : p=r
  · subst r
    rw [if_pos rfl, ← column_count I q hdeg p]
    apply Finset.sum_congr rfl
    intro l _
    cases hl : I l p <;> simp [ind,hl]
  · rw [if_neg h]
    obtain ⟨l,hl,hu⟩ := huniq p r h
    have hsing : (Finset.univ.filter fun t => (I t p && I t r) = true) = {l} := by
      ext t
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton,
        Bool.and_eq_true_iff]
      exact ⟨fun ht => hu t ht, fun ht => ht.symm ▸ hl⟩
    calc
      _ = ∑ t : L, if I t p && I t r then (1:ℤ) else 0 := by
        apply Finset.sum_congr rfl
        intro t _
        cases hp : I t p <;> cases hr : I t r <;> simp [ind,hp,hr]
      _ = ((Finset.univ.filter fun t => (I t p && I t r) = true).card : ℤ) :=
        indicator_count Finset.univ _
      _ = 1 := by rw [hsing]; simp

theorem moment_one (I : L → P → Bool) (S : Finset P) (q : ℕ)
    (hdeg : ∀ p, (Finset.univ.filter fun l => I l p = true).card = q+1) :
    ∑ l, hit I S l = (S.card:ℤ)*((q:ℤ)+1) := by
  unfold hit
  rw [Finset.sum_comm]
  simp [column_count I q hdeg]

/-- The second moment includes both diagonal and distinct ordered
pairs. Each pair remains attached to its original two points. -/
theorem moment_two (I : L → P → Bool) (S : Finset P) (q : ℕ)
    (hdeg : ∀ p, (Finset.univ.filter fun l => I l p = true).card = q+1)
    (huniq : ∀ p r, p ≠ r → ∃! l, I l p = true ∧ I l r = true) :
    ∑ l, (hit I S l)^2 = (S.card:ℤ)*((q:ℤ)+S.card) := by
  classical
  calc
    _ = ∑ l : L, ∑ p ∈ S, ∑ r ∈ S, ind I l p * ind I l r := by
      apply Finset.sum_congr rfl
      intro l _
      rw [pow_two,hit,Finset.sum_mul]
      simp only [Finset.mul_sum]
    _ = ∑ p ∈ S, ∑ r ∈ S, ∑ l : L, ind I l p * ind I l r := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro p _
      rw [Finset.sum_comm]
    _ = ∑ p ∈ S, ∑ r ∈ S, if p=r then (q:ℤ)+1 else 1 := by
      simp only [pair_count I q hdeg huniq]
    _ = ∑ p ∈ S, ((q:ℤ)+S.card) := by
      apply Finset.sum_congr rfl
      intro p hp
      calc
        _ = ∑ r ∈ S, ((if r=p then (q:ℤ) else 0)+1) := by
          apply Finset.sum_congr rfl
          intro r _
          by_cases hr : r=p
          · subst r; simp
          · simp [hr,Ne.symm hr]
        _ = _ := by simp [Finset.sum_add_distrib,hp]
    _ = _ := by simp

/-- The line cap and coverage give a single quadratic inequality in
the size of the original point set. -/
theorem cap_balance (I : L → P → Bool) (S : Finset P) (q C : ℕ)
    (hdeg : ∀ p, (Finset.univ.filter fun l => I l p = true).card = q+1)
    (huniq : ∀ p r, p ≠ r → ∃! l, I l p = true ∧ I l r = true)
    (hcard : Fintype.card L = q^2+q+1)
    (hlo : ∀ l, 1 ≤ hit I S l)
    (hhi : ∀ l, hit I S l ≤ (C:ℤ)) :
    (S.card:ℤ)^2 - ((C:ℤ)*(q+1)+1)*S.card +
      (C:ℤ)*((q:ℤ)^2+q+1) ≤ 0 := by
  have hline (l : L) : (hit I S l)^2 + C ≤ ((C:ℤ)+1)*hit I S l := by
    have h := mul_nonneg (sub_nonneg.mpr (hlo l)) (sub_nonneg.mpr (hhi l))
    nlinarith only [h]
  have hsum := Finset.sum_le_sum (s:=Finset.univ) (fun l _ => hline l)
  rw [Finset.sum_add_distrib,moment_two I S q hdeg huniq,← Finset.mul_sum,
    moment_one I S q hdeg] at hsum
  simp only [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,hcard,Nat.cast_add,
    Nat.cast_pow,Nat.cast_one] at hsum
  nlinarith only [hsum]

/-- A cap of three is impossible in any plane of order at least five. -/
theorem three_impossible (q s : ℤ) (hq : 5≤q)
    (h : s^2-(3*(q+1)+1)*s+3*(q^2+q+1)≤0) : False := by
  have ha := sq_nonneg (2*s-(3*q+4))
  have hb := mul_nonneg (sub_nonneg.mpr hq) (show 0 ≤ 3*q+3 by linarith)
  nlinarith only [h,ha,hb]

theorem must_have_four (I : L → P → Bool) (S : Finset P) (q : ℕ)
    (hq : 5≤q)
    (hdeg : ∀ p, (Finset.univ.filter fun l => I l p = true).card = q+1)
    (huniq : ∀ p r, p ≠ r → ∃! l, I l p = true ∧ I l r = true)
    (hcard : Fintype.card L = q^2+q+1)
    (hlo : ∀ l, 1 ≤ hit I S l) : ∃ l, 4 ≤ hit I S l := by
  by_contra! h
  have hh := cap_balance I S q 3 hdeg huniq hcard hlo (by
    intro l; have := h l; omega)
  exact three_impossible q S.card (by exact_mod_cast hq) (by simpa using hh)

/-- The smallest still-possible cap has a narrow mass range. -/
theorem four_mass_band (q s : ℤ)
    (h : s^2-(4*(q+1)+1)*s+4*(q^2+q+1)≤0) :
    (2*s-(4*q+5))^2 ≤ 24*q+9 := by nlinarith only [h]

#print axioms hit_count
#print axioms pair_count
#print axioms moment_one
#print axioms moment_two
#print axioms cap_balance
#print axioms three_impossible
#print axioms must_have_four
#print axioms four_mass_band
end Erdos1159Blocking

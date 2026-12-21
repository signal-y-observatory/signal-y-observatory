import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.Powerset
import Mathlib.Logic.Equiv.Sum
import Mathlib.InformationTheory.Hamming
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

import Mathlib.Data.Fintype.Fin
import Mathlib.Logic.ExistsUnique
import Mathlib.Data.Finset.Card

namespace LeftToSolveOrder10

/-- The exact incidence hypotheses imply the row-intersection counts used
to pass to the binary incidence code. This is not a nonexistence proof. -/
theorem rowIntersectionCount
    (incidence : Fin 111 → Fin 111 → Bool)
    (rowSize : ∀ l, (Finset.univ.filter fun p => incidence l p = true).card = 11)
    (uniqueMeet : ∀ l m, l ≠ m →
      ∃! p, incidence l p = true ∧ incidence m p = true)
    (l m : Fin 111) :
    (Finset.univ.filter fun p => incidence l p = true ∧ incidence m p = true).card =
      if l = m then 11 else 1 := by
  by_cases h : l = m
  · subst m
    simpa using rowSize l
  · obtain ⟨p, hp, uniq⟩ := uniqueMeet l m h
    have hsing :
        (Finset.univ.filter fun q => incidence l q = true ∧ incidence m q = true) =
          {p} := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · exact uniq q
      · intro hq
        exact hq.symm ▸ hp
    simp [hsing, h]

#print axioms rowIntersectionCount

end LeftToSolveOrder10

open scoped BigOperators

namespace LeftToSolveOrder10

/-- Every pair of incidence rows has dot product 1 over the binary field. -/
theorem rowDotProduct
    (incidence : Fin 111 → Fin 111 → Bool)
    (rowSize : ∀ l, (Finset.univ.filter fun p => incidence l p = true).card = 11)
    (uniqueMeet : ∀ l m, l ≠ m →
      ∃! p, incidence l p = true ∧ incidence m p = true)
    (l m : Fin 111) :
    (∑ p : Fin 111, (if incidence l p then (1 : ZMod 2) else 0) *
      (if incidence m p then (1 : ZMod 2) else 0)) = 1 := by
  calc
    _ = ∑ p ∈ Finset.univ.filter (fun p => incidence l p = true ∧ incidence m p = true),
        (1 : ZMod 2) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro p _
      cases hl : incidence l p <;> cases hm : incidence m p <;> simp_all
    _ = 1 := by
      simp only [Finset.sum_const, nsmul_one]
      rw [rowIntersectionCount incidence rowSize uniqueMeet l m]
      split <;> decide

#print axioms rowDotProduct

end LeftToSolveOrder10

open scoped BigOperators

namespace LeftToSolveOrder10

def binaryRow (incidence : Fin 111 → Fin 111 → Bool) (l p : Fin 111) : ZMod 2 :=
  if incidence l p then 1 else 0

def binaryCombination (incidence : Fin 111 → Fin 111 → Bool)
    (c : Fin 111 → ZMod 2) (p : Fin 111) : ZMod 2 :=
  ∑ l, c l * binaryRow incidence l p

theorem combinationDotProduct
    (incidence : Fin 111 → Fin 111 → Bool)
    (rowSize : ∀ l, (Finset.univ.filter fun p => incidence l p = true).card = 11)
    (uniqueMeet : ∀ l m, l ≠ m →
      ∃! p, incidence l p = true ∧ incidence m p = true)
    (a b : Fin 111 → ZMod 2) :
    (∑ p, binaryCombination incidence a p * binaryCombination incidence b p) =
      (∑ l, a l) * (∑ m, b m) := by
  calc
    _ = ∑ p, ∑ l, ∑ m, (a l * b m) *
        (binaryRow incidence l p * binaryRow incidence m p) := by
      apply Finset.sum_congr rfl
      intro p _
      unfold binaryCombination
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro l _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m _
      ac_rfl
    _ = ∑ l, ∑ m, ∑ p, (a l * b m) *
        (binaryRow incidence l p * binaryRow incidence m p) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro l _
      exact Finset.sum_comm
    _ = ∑ l, ∑ m, a l * b m := by
      apply Finset.sum_congr rfl
      intro l _
      apply Finset.sum_congr rfl
      intro m _
      rw [← Finset.mul_sum]
      have h : (∑ p, binaryRow incidence l p * binaryRow incidence m p) = 1 :=
        rowDotProduct incidence rowSize uniqueMeet l m
      rw [h, mul_one]
    _ = _ := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro l _
      rw [Finset.mul_sum]

theorem evenCombinationOrthogonal
    (incidence : Fin 111 → Fin 111 → Bool)
    (rowSize : ∀ l, (Finset.univ.filter fun p => incidence l p = true).card = 11)
    (uniqueMeet : ∀ l m, l ≠ m →
      ∃! p, incidence l p = true ∧ incidence m p = true)
    (a b : Fin 111 → ZMod 2) (ha : (∑ l, a l) = 0) :
    (∑ p, binaryCombination incidence a p * binaryCombination incidence b p) = 0 := by
  rw [combinationDotProduct incidence rowSize uniqueMeet a b, ha, zero_mul]

#print axioms combinationDotProduct
#print axioms evenCombinationOrthogonal

end LeftToSolveOrder10

open scoped BigOperators

namespace LeftToSolveOrder10

/-- The parity of the support on each line equals the coefficient parity. -/
theorem lineSupportParity
    (incidence : Fin 111 → Fin 111 → Bool)
    (rowSize : ∀ l, (Finset.univ.filter fun p => incidence l p = true).card = 11)
    (uniqueMeet : ∀ l m, l ≠ m →
      ∃! p, incidence l p = true ∧ incidence m p = true)
    (a : Fin 111 → ZMod 2) (l : Fin 111) :
    ((Finset.univ.filter fun p => incidence l p = true ∧
      binaryCombination incidence a p = 1).card : ZMod 2) = ∑ m, a m := by
  calc
    _ = ∑ p ∈ Finset.univ.filter (fun p => incidence l p = true ∧
        binaryCombination incidence a p = 1), (1 : ZMod 2) := by
      simp
    _ = ∑ p, binaryCombination incidence a p * binaryRow incidence l p := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro p _
      by_cases h : binaryCombination incidence a p = 1
      · cases hi : incidence l p <;> simp [h, hi, binaryRow]
      · have hall : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
        have h0 := (hall (binaryCombination incidence a p)).resolve_right h
        simp [h0]
    _ = ∑ m, a m := by
      unfold binaryCombination
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro m _
      calc
        _ = ∑ p, a m * (binaryRow incidence m p * binaryRow incidence l p) := by
          apply Finset.sum_congr rfl
          intro p _
          rw [mul_assoc]
        _ = a m := by
          rw [← Finset.mul_sum]
          have h : (∑ p, binaryRow incidence m p * binaryRow incidence l p) = 1 :=
            rowDotProduct incidence rowSize uniqueMeet m l
          rw [h, mul_one]

/-- An odd combination has a nonzero entry on every line. -/
theorem oddCombinationMeetsEveryLine
    (incidence : Fin 111 → Fin 111 → Bool)
    (rowSize : ∀ l, (Finset.univ.filter fun p => incidence l p = true).card = 11)
    (uniqueMeet : ∀ l m, l ≠ m →
      ∃! p, incidence l p = true ∧ incidence m p = true)
    (a : Fin 111 → ZMod 2) (ha : (∑ m, a m) = 1) (l : Fin 111) :
    ∃ p, incidence l p = true ∧ binaryCombination incidence a p = 1 := by
  by_contra h
  have hempty : (Finset.univ.filter fun p => incidence l p = true ∧
      binaryCombination incidence a p = 1) = ∅ := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty]
    exact iff_false_intro (fun hp => h ⟨p, hp⟩)
  have hp := lineSupportParity incidence rowSize uniqueMeet a l
  rw [hempty, Finset.card_empty, Nat.cast_zero, ha] at hp
  exact (zero_ne_one : (0 : ZMod 2) ≠ 1) hp

#print axioms lineSupportParity
#print axioms oddCombinationMeetsEveryLine

end LeftToSolveOrder10

open scoped BigOperators

namespace LeftToSolveOrder10

/-- An odd combination meets all 111 lines, and each supported point
is on 11 lines. Counting incidences both ways gives at least 11 points. -/
theorem oddCombinationSupportLowerBound
    (incidence : Fin 111 → Fin 111 → Bool)
    (rowSize : ∀ l, (Finset.univ.filter fun p => incidence l p = true).card = 11)
    (pointDegree : ∀ p, (Finset.univ.filter fun l => incidence l p = true).card = 11)
    (uniqueMeet : ∀ l m, l ≠ m →
      ∃! p, incidence l p = true ∧ incidence m p = true)
    (a : Fin 111 → ZMod 2) (ha : (∑ m, a m) = 1) :
    11 ≤ (Finset.univ.filter fun p => binaryCombination incidence a p = 1).card := by
  let support := Finset.univ.filter fun p => binaryCombination incidence a p = 1
  have hcount : 111 ≤ 11 * support.card := by
    calc
      111 = ∑ _l : Fin 111, (1 : ℕ) := by simp
      _ ≤ ∑ l : Fin 111, ∑ p : Fin 111,
          if incidence l p = true ∧ binaryCombination incidence a p = 1 then (1 : ℕ)
          else 0 := by
        apply Finset.sum_le_sum
        intro l _
        rw [← Finset.sum_filter]
        simp only [Finset.sum_const, smul_eq_mul, mul_one]
        obtain ⟨p, hp⟩ := oddCombinationMeetsEveryLine incidence rowSize uniqueMeet a ha l
        exact Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩⟩
      _ = ∑ p : Fin 111, ∑ l : Fin 111,
          if incidence l p = true ∧ binaryCombination incidence a p = 1 then (1 : ℕ)
          else 0 := Finset.sum_comm
      _ = ∑ p : Fin 111, if binaryCombination incidence a p = 1 then (11 : ℕ) else 0 := by
        apply Finset.sum_congr rfl
        intro p _
        by_cases hp : binaryCombination incidence a p = 1
        · simp only [hp, and_true, if_true]
          rw [← Finset.sum_filter]
          simpa using pointDegree p
        · simp [hp]
      _ = 11 * support.card := by
        rw [← Finset.sum_filter]
        simp [support, Nat.mul_comm]
  change 11 ≤ support.card
  omega

#print axioms oddCombinationSupportLowerBound

end LeftToSolveOrder10

open scoped BigOperators

namespace LeftToSolveOrder10

/-- Selecting every line yields the all-ones word because every point
is on eleven lines. -/
theorem allOnesInRowCombinations
    (incidence : Fin 111 → Fin 111 → Bool)
    (pointDegree : ∀ p, (Finset.univ.filter fun l => incidence l p = true).card = 11)
    (p : Fin 111) :
    binaryCombination incidence (fun _ => 1) p = 1 := by
  unfold binaryCombination binaryRow
  simp only [one_mul]
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_one]
  rw [pointDegree p]
  decide

theorem binaryCombinationAdd
    (incidence : Fin 111 → Fin 111 → Bool)
    (a b : Fin 111 → ZMod 2) (p : Fin 111) :
    binaryCombination incidence (fun l => a l + b l) p =
      binaryCombination incidence a p + binaryCombination incidence b p := by
  simp only [binaryCombination, add_mul, Finset.sum_add_distrib]

/-- Flipping the chosen lines flips the bit at every point. -/
theorem binaryCombinationComplement
    (incidence : Fin 111 → Fin 111 → Bool)
    (pointDegree : ∀ p, (Finset.univ.filter fun l => incidence l p = true).card = 11)
    (a : Fin 111 → ZMod 2) (p : Fin 111) :
    binaryCombination incidence (fun l => a l + 1) p =
      binaryCombination incidence a p + 1 := by
  rw [binaryCombinationAdd incidence a (fun _ => 1) p,
    allOnesInRowCombinations incidence pointDegree p]

#print axioms allOnesInRowCombinations
#print axioms binaryCombinationAdd
#print axioms binaryCombinationComplement

end LeftToSolveOrder10

open scoped BigOperators

namespace LeftToSolveOrder10

def supportSize (incidence : Fin 111 → Fin 111 → Bool)
    (a : Fin 111 → ZMod 2) : ℕ :=
  (Finset.univ.filter fun p => binaryCombination incidence a p = 1).card

theorem complementSupportSize
    (incidence : Fin 111 → Fin 111 → Bool)
    (pointDegree : ∀ p, (Finset.univ.filter fun l => incidence l p = true).card = 11)
    (a : Fin 111 → ZMod 2) :
    supportSize incidence a + supportSize incidence (fun l => a l + 1) = 111 := by
  classical
  let s := Finset.univ.filter fun p => binaryCombination incidence a p = 1
  let t := Finset.univ.filter fun p => binaryCombination incidence (fun l => a l + 1) p = 1
  have hbit : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  have hd : Disjoint s t := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    have h₁ := (Finset.mem_filter.mp hp).2
    have h₂ := (Finset.mem_filter.mp hq).2
    rw [binaryCombinationComplement incidence pointDegree a p, h₁] at h₂
    exact (by decide : ¬ ((1 : ZMod 2) + 1 = 1)) h₂
  have hu : s ∪ t = Finset.univ := by
    ext p
    simp only [Finset.mem_union, Finset.mem_univ, iff_true]
    rcases hbit (binaryCombination incidence a p) with hp | hp
    · right
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _, by rw [binaryCombinationComplement incidence pointDegree a p,
        hp, zero_add]⟩
    · left
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩
  change s.card + t.card = 111
  rw [← Finset.card_union_of_disjoint hd, hu]
  simp

theorem evenCombinationSupportUpperBound
    (incidence : Fin 111 → Fin 111 → Bool)
    (rowSize : ∀ l, (Finset.univ.filter fun p => incidence l p = true).card = 11)
    (pointDegree : ∀ p, (Finset.univ.filter fun l => incidence l p = true).card = 11)
    (uniqueMeet : ∀ l m, l ≠ m →
      ∃! p, incidence l p = true ∧ incidence m p = true)
    (a : Fin 111 → ZMod 2) (ha : (∑ m, a m) = 0) :
    supportSize incidence a ≤ 100 := by
  have hone : (∑ _ : Fin 111, (1 : ZMod 2)) = 1 := by
    simp only [Finset.sum_const, nsmul_one, Finset.card_univ, Fintype.card_fin]
    decide
  have hodd : (∑ m, (a m + 1)) = 1 := by
    rw [Finset.sum_add_distrib, ha, hone, zero_add]
  have hl : 11 ≤ supportSize incidence (fun l => a l + 1) :=
    oddCombinationSupportLowerBound incidence rowSize pointDegree uniqueMeet _ hodd
  have hc := complementSupportSize incidence pointDegree a
  omega

#print axioms complementSupportSize
#print axioms evenCombinationSupportUpperBound

end LeftToSolveOrder10

namespace LeftToSolveOrder10

/-- If a weight-19 support meets lines only in 1, 3 or 5 points, the
three incidence counts force the sizes of the three line classes.
The hypotheses are the line, point-incidence and point-pair totals. -/
theorem primitiveWeight19RowCounts
    (n1 n3 n5 : ℕ)
    (lineTotal : n1 + n3 + n5 = 111)
    (pointIncidences : n1 + 3 * n3 + 5 * n5 = 19 * 11)
    (pairIncidences : 3 * n3 + 10 * n5 = 171) :
    n1 = 68 ∧ n3 = 37 ∧ n5 = 6 := by
  omega

#print axioms primitiveWeight19RowCounts

end LeftToSolveOrder10

open scoped BigOperators

namespace LeftToSolveOrder10

/-- If an odd word meets a line in at most five support points, the
intersection size is one of the three sizes used in the primitive case. -/
theorem oddLineSizeAtMostFive
    (incidence : Fin 111 → Fin 111 → Bool)
    (rowSize : ∀ l, (Finset.univ.filter fun p => incidence l p = true).card = 11)
    (uniqueMeet : ∀ l m, l ≠ m →
      ∃! p, incidence l p = true ∧ incidence m p = true)
    (a : Fin 111 → ZMod 2) (ha : (∑ m, a m) = 1) (l : Fin 111) :
    let n := (Finset.univ.filter fun p => incidence l p = true ∧
      binaryCombination incidence a p = 1).card
    n ≤ 5 → n = 1 ∨ n = 3 ∨ n = 5 := by
  let n := (Finset.univ.filter fun p => incidence l p = true ∧
      binaryCombination incidence a p = 1).card
  change n ≤ 5 → n = 1 ∨ n = 3 ∨ n = 5
  intro hn
  have hc : (n : ZMod 2) = 1 := (lineSupportParity incidence rowSize uniqueMeet a l).trans ha
  have hmod : n % 2 = 1 := by
    have h := congrArg ZMod.val hc
    rw [ZMod.val_natCast] at h
    exact h
  omega

#print axioms oddLineSizeAtMostFive

end LeftToSolveOrder10

open scoped BigOperators

namespace LeftToSolveOrder10

theorem supportPointIncidences
    (incidence : Fin 111 → Fin 111 → Bool) (S : Finset (Fin 111))
    (pointDegree : ∀ p, (Finset.univ.filter fun l => incidence l p = true).card = 11) :
    (∑ l : Fin 111, (S.filter fun p => incidence l p = true).card) = 11 * S.card := by
  calc
    _ = ∑ l : Fin 111, ∑ p ∈ S, if incidence l p = true then (1 : ℕ) else 0 := by
      apply Finset.sum_congr rfl
      intro l _
      rw [← Finset.sum_filter]
      simp
    _ = ∑ p ∈ S, ∑ l : Fin 111, if incidence l p = true then (1 : ℕ) else 0 :=
      Finset.sum_comm
    _ = ∑ _p ∈ S, (11 : ℕ) := by
      apply Finset.sum_congr rfl
      intro p _
      rw [← Finset.sum_filter]
      simpa using pointDegree p
    _ = _ := by simp [Nat.mul_comm]

/-- Counting distinct ordered pairs avoids division in the incidence identity. -/
theorem supportOrderedPairIncidences
    (incidence : Fin 111 → Fin 111 → Bool) (S : Finset (Fin 111))
    (uniqueJoin : ∀ p q, p ≠ q →
      ∃! l, incidence l p = true ∧ incidence l q = true) :
    (∑ l : Fin 111, ∑ p ∈ S, ∑ q ∈ S,
      if p ≠ q ∧ incidence l p = true ∧ incidence l q = true then (1 : ℕ) else 0) =
      S.card * (S.card - 1) := by
  calc
    _ = ∑ p ∈ S, ∑ q ∈ S, ∑ l : Fin 111,
        if p ≠ q ∧ incidence l p = true ∧ incidence l q = true then (1 : ℕ) else 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro p _
      exact Finset.sum_comm
    _ = ∑ p ∈ S, ∑ q ∈ S, if p ≠ q then (1 : ℕ) else 0 := by
      apply Finset.sum_congr rfl
      intro p _
      apply Finset.sum_congr rfl
      intro q _
      by_cases hpq : p = q
      · simp [hpq]
      · obtain ⟨l, hl, uniq⟩ := uniqueJoin p q hpq
        simp only [ne_eq, hpq, not_false_eq_true, true_and, if_true]
        rw [← Finset.sum_filter]
        have hs : (Finset.univ.filter fun m => incidence m p = true ∧ incidence m q = true) =
            {l} := by
          ext m
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨uniq m, fun h => h.symm ▸ hl⟩
        rw [hs]
        simp
    _ = ∑ _p ∈ S, (S.card - 1) := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [← Finset.sum_filter]
      have he : (S.filter fun q => p ≠ q) = S.erase p := by
        ext q
        simp [ne_comm, and_comm]
      rw [he]
      simpa using Finset.card_erase_of_mem hp
    _ = _ := by simp

theorem weight19IncidenceTotals
    (incidence : Fin 111 → Fin 111 → Bool) (S : Finset (Fin 111))
    (weight : S.card = 19)
    (pointDegree : ∀ p, (Finset.univ.filter fun l => incidence l p = true).card = 11)
    (uniqueJoin : ∀ p q, p ≠ q →
      ∃! l, incidence l p = true ∧ incidence l q = true) :
    (∑ l : Fin 111, (S.filter fun p => incidence l p = true).card) = 209 ∧
    (∑ l : Fin 111, ∑ p ∈ S, ∑ q ∈ S,
      if p ≠ q ∧ incidence l p = true ∧ incidence l q = true then (1 : ℕ) else 0) / 2 =
       171 := by
  constructor
  · rw [supportPointIncidences incidence S pointDegree, weight]
  · rw [supportOrderedPairIncidences incidence S uniqueJoin, weight]

#print axioms supportPointIncidences
#print axioms supportOrderedPairIncidences
#print axioms weight19IncidenceTotals

end LeftToSolveOrder10

open scoped BigOperators

namespace LeftToSolveOrder10

private theorem sumByThreeSizes (k : Fin 111 → ℕ)
    (hk : ∀ l, k l = 1 ∨ k l = 3 ∨ k l = 5) (f : ℕ → ℕ) :
    (∑ l, f (k l)) =
      (Finset.univ.filter (fun l => k l = 1)).card * f 1 +
      (Finset.univ.filter (fun l => k l = 3)).card * f 3 +
      (Finset.univ.filter (fun l => k l = 5)).card * f 5 := by
  calc
    _ = ∑ l : Fin 111, ((if k l = 1 then f 1 else 0) +
        (if k l = 3 then f 3 else 0) + (if k l = 5 then f 5 else 0)) := by
      apply Finset.sum_congr rfl
      intro l _
      rcases hk l with h | h | h <;> simp [h]
    _ = _ := by
      simp_rw [Finset.sum_add_distrib]
      rw [← Finset.sum_filter, ← Finset.sum_filter, ← Finset.sum_filter]
      simp [smul_eq_mul]

private theorem localOrderedPairs
    (incidence : Fin 111 → Fin 111 → Bool) (S : Finset (Fin 111)) (l : Fin 111) :
    (∑ p ∈ S, ∑ q ∈ S,
      if p ≠ q ∧ incidence l p = true ∧ incidence l q = true then (1 : ℕ) else 0) =
    (S.filter (fun p => incidence l p = true)).card *
      ((S.filter (fun p => incidence l p = true)).card - 1) := by
  let T := S.filter fun p => incidence l p = true
  calc
    _ = ∑ p ∈ T, ∑ q ∈ T, if p ≠ q then (1 : ℕ) else 0 := by
      unfold T
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro p _
      by_cases hp : incidence l p = true
      · simp only [hp, true_and, if_true]
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro q _
        by_cases hq : incidence l q = true <;> simp [hq]
      · simp [hp]
    _ = ∑ _p ∈ T, (T.card - 1) := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [← Finset.sum_filter]
      have he : (T.filter fun q => p ≠ q) = T.erase p := by
        ext q
        simp [ne_comm, and_comm]
      rw [he]
      simpa using Finset.card_erase_of_mem hp
    _ = _ := by
      change (∑ _p ∈ T, (T.card - 1)) = T.card * (T.card - 1)
      simp

/-- The geometric incidence hypotheses and a weight-19 support with
intersection sizes 1, 3, 5 force the three line counts. -/
theorem weight19RowCountsFromIncidence
    (incidence : Fin 111 → Fin 111 → Bool) (S : Finset (Fin 111))
    (weight : S.card = 19)
    (pointDegree : ∀ p, (Finset.univ.filter fun l => incidence l p = true).card = 11)
    (uniqueJoin : ∀ p q, p ≠ q →
      ∃! l, incidence l p = true ∧ incidence l q = true) :
    let k := fun l => (S.filter fun p => incidence l p = true).card
    (∀ l, k l = 1 ∨ k l = 3 ∨ k l = 5) →
      (Finset.univ.filter (fun l => k l = 1)).card = 68 ∧
      (Finset.univ.filter (fun l => k l = 3)).card = 37 ∧
      (Finset.univ.filter (fun l => k l = 5)).card = 6 := by
  let k := fun l => (S.filter fun p => incidence l p = true).card
  change (∀ l, k l = 1 ∨ k l = 3 ∨ k l = 5) → _
  intro hclass
  let n1 := (Finset.univ.filter fun l => k l = 1).card
  let n3 := (Finset.univ.filter fun l => k l = 3).card
  let n5 := (Finset.univ.filter fun l => k l = 5).card
  change n1 = 68 ∧ n3 = 37 ∧ n5 = 6
  have h1 : n1 + n3 + n5 = 111 := by
    have h := sumByThreeSizes k hclass (fun _ => 1)
    simpa [n1, n3, n5] using h.symm
  have h2 : n1 + 3 * n3 + 5 * n5 = 19 * 11 := by
    have h := sumByThreeSizes k hclass id
    change (∑ l : Fin 111, k l) = n1 * 1 + n3 * 3 + n5 * 5 at h
    have hh := supportPointIncidences incidence S pointDegree
    change (∑ l : Fin 111, k l) = 11 * S.card at hh
    rw [weight, h] at hh
    omega
  have hpairs : (∑ l : Fin 111, k l * (k l - 1)) = 342 := by
    have h := supportOrderedPairIncidences incidence S uniqueJoin
    rw [weight] at h
    calc
      _ = ∑ l : Fin 111, ∑ p ∈ S, ∑ q ∈ S,
          if p ≠ q ∧ incidence l p = true ∧ incidence l q = true then (1 : ℕ) else 0 := by
        apply Finset.sum_congr rfl
        intro l _
        exact (localOrderedPairs incidence S l).symm
      _ = 342 := h
  have h3 : 3 * n3 + 10 * n5 = 171 := by
    have h := sumByThreeSizes k hclass (fun t => t * (t - 1))
    change (∑ l : Fin 111, k l * (k l - 1)) =
      n1 * (1 * (1 - 1)) + n3 * (3 * (3 - 1)) + n5 * (5 * (5 - 1)) at h
    rw [hpairs] at h
    omega
  exact primitiveWeight19RowCounts n1 n3 n5 h1 h2 h3

#print axioms weight19RowCountsFromIncidence

end LeftToSolveOrder10

open scoped BigOperators

namespace LeftToSolveOrder10

def toggleLine (a : Fin 111 → ZMod 2) (l : Fin 111) : Fin 111 → ZMod 2 :=
  fun m => a m + if m = l then 1 else 0

theorem toggleLineWord
    (incidence : Fin 111 → Fin 111 → Bool)
    (a : Fin 111 → ZMod 2) (l p : Fin 111) :
    binaryCombination incidence (toggleLine a l) p =
      binaryCombination incidence a p + binaryRow incidence l p := by
  unfold toggleLine
  rw [binaryCombinationAdd]
  apply congrArg (fun x : ZMod 2 => binaryCombination incidence a p + x)
  unfold binaryCombination
  rw [Finset.sum_eq_single l]
  · simp
  · intro m _ hm
    simp [hm]
  · simp

private theorem cardFilterEqIndicatorSum
    (P : Fin 111 → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card = ∑ p : Fin 111, if P p then (1 : ℕ) else 0 := by
  rw [← Finset.sum_filter]
  simp

/-- Adding a line word toggles exactly the points on that line. -/
theorem toggleLineWeight
    (incidence : Fin 111 → Fin 111 → Bool)
    (rowSize : ∀ l, (Finset.univ.filter fun p => incidence l p = true).card = 11)
    (a : Fin 111 → ZMod 2) (l : Fin 111) :
    supportSize incidence (toggleLine a l) + 2 *
      (Finset.univ.filter fun p => incidence l p = true ∧
        binaryCombination incidence a p = 1).card = supportSize incidence a + 11 := by
  have hb : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have h (p : Fin 111) :
      (if binaryCombination incidence (toggleLine a l) p = 1 then (1 : ℕ) else 0) +
       2 * (if incidence l p = true ∧ binaryCombination incidence a p = 1 then 1 else 0) =
      (if binaryCombination incidence a p = 1 then 1 else 0) +
       (if incidence l p = true then 1 else 0) := by
    rw [toggleLineWord]
    rcases hb (binaryCombination incidence a p) with ha | ha <;>
      cases hl : incidence l p <;> simp [ha, hl, binaryRow, h11]
  have hs := congrArg (fun f : Fin 111 → ℕ => ∑ p, f p) (funext h)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← cardFilterEqIndicatorSum] at hs
  simpa [supportSize, rowSize l] using hs

/-- Conditional five-point ceiling. The three excluded weights are
separate obligations, not consequences of this lemma. -/
theorem weight19LineCeilingFromExclusions
    (incidence : Fin 111 → Fin 111 → Bool)
    (rowSize : ∀ l, (Finset.univ.filter fun p => incidence l p = true).card = 11)
    (uniqueMeet : ∀ l m, l ≠ m →
      ∃! p, incidence l p = true ∧ incidence m p = true)
    (a : Fin 111 → ZMod 2) (ha : (∑ m, a m) = 1)
    (weight : supportSize incidence a = 19) (l : Fin 111)
    (h8 : supportSize incidence (toggleLine a l) ≠ 8)
    (h12 : supportSize incidence (toggleLine a l) ≠ 12)
    (h16 : supportSize incidence (toggleLine a l) ≠ 16) :
    (Finset.univ.filter fun p => incidence l p = true ∧
      binaryCombination incidence a p = 1).card ≤ 5 := by
  let k := (Finset.univ.filter fun p => incidence l p = true ∧
      binaryCombination incidence a p = 1).card
  change k ≤ 5
  have hk : k ≤ 11 := by
    unfold k
    rw [← rowSize l]
    exact Finset.card_le_card (fun p hp =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ p, (Finset.mem_filter.mp hp).2.1⟩)
  have hodd : k % 2 = 1 := by
    have hc : (k : ZMod 2) = 1 := (lineSupportParity incidence rowSize uniqueMeet a l).trans ha
    have h := congrArg ZMod.val hc
    rw [ZMod.val_natCast] at h
    exact h
  have ht := toggleLineWeight incidence rowSize a l
  change supportSize incidence (toggleLine a l) + 2 * k = supportSize incidence a + 11 at ht
  rw [weight] at ht
  omega

#print axioms toggleLineWord
#print axioms toggleLineWeight
#print axioms weight19LineCeilingFromExclusions

end LeftToSolveOrder10

namespace LeftToSolveOrder10

/-- Through a support point, the eleven lines each need a distinct second
support point: parity gives existence, and unique join gives distinctness. -/
theorem nonzeroEvenSupportLowerBound
    (incidence : Fin 111 → Fin 111 → Bool)
    (rowSize : ∀ l, (Finset.univ.filter fun p => incidence l p = true).card = 11)
    (uniqueMeet : ∀ l m, l ≠ m →
      ∃! p, incidence l p = true ∧ incidence m p = true)
    (pointDegree : ∀ p, (Finset.univ.filter fun l => incidence l p = true).card = 11)
    (uniqueJoin : ∀ p q, p ≠ q →
      ∃! l, incidence l p = true ∧ incidence l q = true)
    (a : Fin 111 → ZMod 2) (ha : (∑ m, a m) = 0)
    (hpos : 0 < supportSize incidence a) :
    12 ≤ supportSize incidence a := by
  classical
  let S := Finset.univ.filter fun p => binaryCombination incidence a p = 1
  change 0 < S.card at hpos
  change 12 ≤ S.card
  obtain ⟨p, hp⟩ := Finset.card_pos.mp hpos
  let L := Finset.univ.filter fun l => incidence l p = true
  have lineP {l : Fin 111} (hl : l ∈ L) : incidence l p = true :=
    (Finset.mem_filter.mp hl).2
  have second (l : {l // l ∈ L}) :
      ∃ q : {q // q ∈ S.erase p}, incidence l.val q.val = true := by
    let T := Finset.univ.filter fun q => incidence l.val q = true ∧
      binaryCombination incidence a q = 1
    have hpT : p ∈ T :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, lineP l.property, (Finset.mem_filter.mp hp).2⟩
    have hc : (T.card : ZMod 2) = 0 :=
      (lineSupportParity incidence rowSize uniqueMeet a l.val).trans ha
    have hmod := congrArg ZMod.val hc
    rw [ZMod.val_natCast] at hmod
    change T.card % 2 = 0 at hmod
    have hT := Finset.card_pos.mpr ⟨p, hpT⟩
    have hE := Finset.card_erase_of_mem hpT
    have hposE : 0 < (T.erase p).card := by omega
    obtain ⟨q, hq⟩ := Finset.card_pos.mp hposE
    obtain ⟨hne, hqT⟩ := Finset.mem_erase.mp hq
    have hqT' := (Finset.mem_filter.mp hqT).2
    exact ⟨⟨q, Finset.mem_erase.mpr ⟨hne, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hqT'.2⟩⟩⟩, hqT'.1⟩
  let g : {l // l ∈ L} → {q // q ∈ S.erase p} := fun l => Classical.choose (second l)
  have hg (l : {l // l ∈ L}) : incidence l.val (g l).val = true :=
    Classical.choose_spec (second l)
  have hinj : Function.Injective g := by
    intro l m heq
    apply Subtype.ext
    have hne : p ≠ (g l).val := ((Finset.mem_erase.mp (g l).property).1).symm
    obtain ⟨_, _, hu⟩ := uniqueJoin p (g l).val hne
    exact (hu l.val ⟨lineP l.property, hg l⟩).trans
      (hu m.val ⟨lineP m.property, by rw [heq]; exact hg m⟩).symm
  have hcards : L.card ≤ (S.erase p).card := by
    have hf := Fintype.card_le_of_injective g hinj
    rw [Fintype.card_coe, Fintype.card_coe] at hf
    exact hf
  have hL : L.card = 11 := pointDegree p
  have hS := Finset.card_erase_of_mem hp
  omega

theorem toggleLineCoefficientSum (a : Fin 111 → ZMod 2) (l : Fin 111) :
    (∑ m, toggleLine a l m) = (∑ m, a m) + 1 := by
  simp [toggleLine, Finset.sum_add_distrib]

/-- In particular, toggling any line on an odd row combination cannot give
weight eight. This removes one premise of the conditional five-point ceiling. -/
theorem oddToggleLineNotWeightEight
    (incidence : Fin 111 → Fin 111 → Bool)
    (rowSize : ∀ l, (Finset.univ.filter fun p => incidence l p = true).card = 11)
    (uniqueMeet : ∀ l m, l ≠ m →
      ∃! p, incidence l p = true ∧ incidence m p = true)
    (pointDegree : ∀ p, (Finset.univ.filter fun l => incidence l p = true).card = 11)
    (uniqueJoin : ∀ p q, p ≠ q →
      ∃! l, incidence l p = true ∧ incidence l q = true)
    (a : Fin 111 → ZMod 2) (ha : (∑ m, a m) = 1) (l : Fin 111) :
    supportSize incidence (toggleLine a l) ≠ 8 := by
  intro hw
  have he : (∑ m, toggleLine a l m) = 0 := by
    rw [toggleLineCoefficientSum, ha]
    decide
  have hh := nonzeroEvenSupportLowerBound incidence rowSize uniqueMeet pointDegree
    uniqueJoin (toggleLine a l) he (by omega)
  omega

#print axioms nonzeroEvenSupportLowerBound
#print axioms toggleLineCoefficientSum
#print axioms oddToggleLineNotWeightEight

end LeftToSolveOrder10

namespace LeftToSolveOrder10

def catalogWord (I : Fin 111 → Fin 111 → Bool)
    (a : Fin 111 → ZMod 2) : Fin 112 → ZMod 2 :=
  Fin.cons (∑ l, a l) (fun p : Fin 111 => ∑ l, a l *
    (if I l p = true then 1 else 0))

theorem catalogWordTail (I : Fin 111 → Fin 111 → Bool)
    (a : Fin 111 → ZMod 2) (p : Fin 111) :
    catalogWord I a p.succ = binaryCombination I a p := by
  simp only [catalogWord, Fin.cons_succ, binaryCombination, binaryRow]

theorem catalogWeightEqSupport (I : Fin 111 → Fin 111 → Bool)
    (a : Fin 111 → ZMod 2) :
    hammingNorm (fun p : Fin 111 => catalogWord I a p.succ) = supportSize I a := by
  have hb : ∀ z : ZMod 2, z ≠ 0 ↔ z = 1 := by decide
  simp only [hammingNorm, catalogWordTail, supportSize, hb]


#print axioms catalogWordTail
#print axioms catalogWeightEqSupport

end LeftToSolveOrder10


namespace LeftToSolveOrder10

/-- The unsorted A1 block, retaining its original row and column addresses.
Lexicographic normalization and the later SAT blocks are separate obligations. -/
theorem weight19ProfileSuppliesA1
    (I : Fin 111 → Fin 111 → Bool) (S : Finset (Fin 111))
    (hS : S.card = 19)
    (hL : (Finset.univ.filter fun l => (S.filter fun p => I l p = true).card = 5).card = 6)
    (hMeet : ∀ l m, l ≠ m → ∃! p, I l p = true ∧ I m p = true) :
    ∃ row : Fin 6 ↪ Fin 111, ∃ col : Fin 19 ↪ Fin 111,
      (∀ p, p ∈ S ↔ ∃ j, col j = p) ∧
      (∀ i, (S.filter fun p => I (row i) p = true).card = 5) ∧
      (∀ i, (Finset.univ.filter fun j => I (row i) (col j) = true).card = 5) ∧
      (∀ i k, i ≠ k → ∀ j m, j ≠ m →
        ¬ (I (row i) (col j) = true ∧ I (row k) (col j) = true ∧
           I (row i) (col m) = true ∧ I (row k) (col m) = true)) := by
  classical
  let L := Finset.univ.filter fun l => (S.filter fun p => I l p = true).card = 5
  have hcL : Fintype.card {l // l ∈ L} = 6 := by
    rw [Fintype.card_coe]
    exact hL
  have hcS : Fintype.card {p // p ∈ S} = 19 := by
    rw [Fintype.card_coe]
    exact hS
  let er : Fin 6 ≃ {l // l ∈ L} := (Fintype.equivFinOfCardEq hcL).symm
  let ec : Fin 19 ≃ {p // p ∈ S} := (Fintype.equivFinOfCardEq hcS).symm
  let r : Fin 6 ↪ Fin 111 := ⟨fun i => (er i).val,
    fun _ _ h => er.injective (Subtype.ext h)⟩
  let c : Fin 19 ↪ Fin 111 := ⟨fun j => (ec j).val,
    fun _ _ h => ec.injective (Subtype.ext h)⟩
  have rowFive (i : Fin 6) : (S.filter fun p => I (r i) p = true).card = 5 :=
    (Finset.mem_filter.mp (er i).property).2
  refine ⟨r, c, ?_, rowFive, ?_, ?_⟩
  · intro p
    constructor
    · intro hp
      let q : {p // p ∈ S} := ⟨p, hp⟩
      exact ⟨ec.symm q, congrArg Subtype.val (ec.apply_symm_apply q)⟩
    · rintro ⟨j, hj⟩
      rw [← hj]
      exact (ec j).property
  · intro i
    rw [← rowFive i]
    apply Finset.card_bij (fun j _ => c j)
    · intro j hj
      exact Finset.mem_filter.mpr ⟨(ec j).property, (Finset.mem_filter.mp hj).2⟩
    · intro j _ m _ heq
      exact c.injective heq
    · intro p hp
      let q : {p // p ∈ S} := ⟨p, (Finset.mem_filter.mp hp).1⟩
      have heq : c (ec.symm q) = p := congrArg Subtype.val (ec.apply_symm_apply q)
      refine ⟨ec.symm q, ?_, heq⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [heq]
        exact (Finset.mem_filter.mp hp).2⟩
  · intro i k hik j m hjm h
    obtain ⟨_, _, hu⟩ := hMeet (r i) (r k) (fun he => hik (r.injective he))
    exact hjm (c.injective ((hu (c j) ⟨h.1, h.2.1⟩).trans
      (hu (c m) ⟨h.2.2.1, h.2.2.2⟩).symm))

#print axioms weight19ProfileSuppliesA1

end LeftToSolveOrder10


namespace LeftToSolveOrder10

def profileLineDegree (I : Fin 111 → Fin 111 → Bool)
    (S : Finset (Fin 111)) (p : Fin 111) (j : Nat) : Nat :=
  (Finset.univ.filter fun l =>
    (S.filter fun q => I l q = true).card = j ∧ I l p = true).card

/-- The degree identity from the accepted profile bounds the size of each
outside column in the same five-point rows used by A1. -/
theorem outsideFivePointDegreeLeTwo
    (I : Fin 111 → Fin 111 → Bool) (S : Finset (Fin 111))
    (hD : ∀ p, profileLineDegree I S p 3 + 2 * profileLineDegree I S p 5 =
      if p ∈ S then 9 else 4)
    (p : Fin 111) (hp : p ∉ S) :
    profileLineDegree I S p 5 ≤ 2 := by
  have h := hD p
  rw [if_neg hp] at h
  omega

theorem outsideNoThreeFivePointLines
    (I : Fin 111 → Fin 111 → Bool) (S : Finset (Fin 111))
    (hD : ∀ p, profileLineDegree I S p 3 + 2 * profileLineDegree I S p 5 =
      if p ∈ S then 9 else 4)
    (p : Fin 111) (hp : p ∉ S)
    (i j k : Fin 111) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hi : (S.filter fun q => I i q = true).card = 5 ∧ I i p = true)
    (hj : (S.filter fun q => I j q = true).card = 5 ∧ I j p = true)
    (hk : (S.filter fun q => I k q = true).card = 5 ∧ I k p = true) : False := by
  let U : Finset (Fin 111) := {i, j, k}
  have hU : U.card = 3 := by simp [U, hij, hik, hjk]
  have hSub : U ⊆ Finset.univ.filter (fun l =>
      (S.filter fun q => I l q = true).card = 5 ∧ I l p = true) := by
    intro l hl
    have hm : l = i ∨ l = j ∨ l = k := by simpa [U] using hl
    rcases hm with rfl | rfl | rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩
  have hLo := Finset.card_le_card hSub
  change U.card ≤ profileLineDegree I S p 5 at hLo
  have hHi := outsideFivePointDegreeLeTwo I S hD p hp
  omega

/-- A pair of distinct rows needs an outside intersection exactly when the
pair has no intersection in the support. This keeps the source point. -/
theorem outsidePairIntersectionIff
    (I : Fin 111 → Fin 111 → Bool) (S : Finset (Fin 111))
    (hMeet : ∀ l m, l ≠ m → ∃! p, I l p = true ∧ I m p = true)
    (i j : Fin 111) (hij : i ≠ j) :
    (∃! p, p ∉ S ∧ I i p = true ∧ I j p = true) ↔
      ¬ ∃ p ∈ S, I i p = true ∧ I j p = true := by
  obtain ⟨p, hpm, huniq⟩ := hMeet i j hij
  constructor
  · rintro ⟨q, ⟨hq, hqm⟩, _⟩ ⟨r, hr, hrm⟩
    have heq : r = q := (huniq r hrm).trans (huniq q hqm).symm
    exact hq (heq ▸ hr)
  · intro h
    refine ⟨p, ⟨fun hp => h ⟨p, hp, hpm⟩, hpm⟩, ?_⟩
    intro q hq
    exact huniq q hq.2

#print axioms outsideFivePointDegreeLeTwo
#print axioms outsideNoThreeFivePointLines
#print axioms outsidePairIntersectionIff

end LeftToSolveOrder10


namespace LeftToSolveOrder10

def fivePointRows (I : Fin 111 → Fin 111 → Bool) (S : Finset (Fin 111)) :
    Finset (Fin 111) :=
  Finset.univ.filter fun l => (S.filter fun q => I l q = true).card = 5

def outsideColumn (I : Fin 111 → Fin 111 → Bool) (S : Finset (Fin 111))
    (p : Fin 111) : Finset (Fin 111) :=
  (fivePointRows I S).filter fun l => I l p = true

theorem outsideColumnCardLeTwo
    (I : Fin 111 → Fin 111 → Bool) (S : Finset (Fin 111))
    (hD : ∀ p, profileLineDegree I S p 3 + 2 * profileLineDegree I S p 5 =
      if p ∈ S then 9 else 4)
    (p : Fin 111) (hp : p ∉ S) : (outsideColumn I S p).card ≤ 2 := by
  simpa [outsideColumn, fivePointRows, profileLineDegree, Finset.filter_filter, and_comm]
    using outsideFivePointDegreeLeTwo I S hD p hp

/-- An A4 column with two ones is the unique outside intersection of those rows.
It occurs precisely when the same pair did not meet in A1. -/
theorem outsidePairColumnIff
    (I : Fin 111 → Fin 111 → Bool) (S : Finset (Fin 111))
    (hD : ∀ p, profileLineDegree I S p 3 + 2 * profileLineDegree I S p 5 =
      if p ∈ S then 9 else 4)
    (hMeet : ∀ l m, l ≠ m → ∃! p, I l p = true ∧ I m p = true)
    (i j : Fin 111) (hi : i ∈ fivePointRows I S) (hj : j ∈ fivePointRows I S)
    (hij : i ≠ j) :
    (∃! p, p ∉ S ∧ outsideColumn I S p = {i, j}) ↔
      ¬ ∃ p ∈ S, I i p = true ∧ I j p = true := by
  have same (p : Fin 111) (hp : p ∉ S) :
      outsideColumn I S p = {i, j} ↔ I i p = true ∧ I j p = true := by
    constructor
    · intro h
      have h1 : i ∈ outsideColumn I S p := by rw [h]; simp
      have h2 : j ∈ outsideColumn I S p := by rw [h]; simp
      exact ⟨(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2⟩
    · intro h
      symm
      apply Finset.eq_of_subset_of_card_le
      · intro l hl
        simp only [Finset.mem_insert, Finset.mem_singleton] at hl
        rcases hl with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨hi, h.1⟩
        · exact Finset.mem_filter.mpr ⟨hj, h.2⟩
      · have hc : ({i, j} : Finset (Fin 111)).card = 2 := by simp [hij]
        rw [hc]
        exact outsideColumnCardLeTwo I S hD p hp
  rw [← outsidePairIntersectionIff I S hMeet i j hij]
  apply existsUnique_congr
  intro p
  exact ⟨fun h => ⟨h.1, (same p h.1).mp h.2⟩,
    fun h => ⟨h.1, (same p h.1).mpr h.2⟩⟩

/-- The number of singleton columns on a row is its total number of outside
incidences minus the number of pair columns on that same row. -/
theorem singletonAndPairColumnsOnRow {R C : Type*} [DecidableEq R]
    (W : Finset C) (P : C → Finset R) (i : R)
    (hcap : ∀ p ∈ W, (P p).card ≤ 2) :
    (W.filter fun p => P p = {i}).card +
    (W.filter fun p => i ∈ P p ∧ (P p).card = 2).card =
    (W.filter fun p => i ∈ P p).card := by
  classical
  simp only [Finset.card_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p hp
  by_cases hm : i ∈ P p
  · by_cases h2 : (P p).card = 2
    · have hne : P p ≠ {i} := by intro h; rw [h] at h2; simp at h2
      simp [hm, h2, hne]
    · have hsame : {i} = P p := by
        apply Finset.eq_of_subset_of_card_le
        · simpa using hm
        · rw [Finset.card_singleton]
          have := hcap p hp
          omega
      simp [hsame.symm]
  · have hne : P p ≠ {i} := by intro h; exact hm (by rw [h]; simp)
    simp [hm, hne]

/-- Once the number of paired columns is known, the total incidences fix
the singleton count and the total number of columns fixes the empty count. -/
theorem outsideColumnClassCounts {R C : Type*}
    (W : Finset C) (P : C → Finset R)
    (hcap : ∀ p ∈ W, (P p).card ≤ 2)
    (hcols : W.card = 92) (hmarks : (∑ p ∈ W, (P p).card) = 36) :
    let n0 := (W.filter fun p => (P p).card = 0).card
    let n1 := (W.filter fun p => (P p).card = 1).card
    let n2 := (W.filter fun p => (P p).card = 2).card
    n1 = 36 - 2*n2 ∧ n0 = 56 + n2 := by
  let n0 := (W.filter fun p => (P p).card = 0).card
  let n1 := (W.filter fun p => (P p).card = 1).card
  let n2 := (W.filter fun p => (P p).card = 2).card
  change n1 = 36 - 2*n2 ∧ n0 = 56 + n2
  have hc : n0 + n1 + n2 = W.card := by
    simp only [n0, n1, n2, Finset.card_filter, ← Finset.sum_add_distrib]
    have hw : (∑ _p ∈ W, (1 : Nat)) = W.card := by simp
    rw [← hw]
    apply Finset.sum_congr rfl
    intro p hp
    have hh := hcap p hp
    have casesCard : (P p).card = 0 ∨ (P p).card = 1 ∨ (P p).card = 2 := by omega
    rcases casesCard with h | h | h <;> simp [h]
  have hm : n1 + 2*n2 = ∑ p ∈ W, (P p).card := by
    simp only [n1, n2, Finset.card_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p hp
    have hh := hcap p hp
    have casesCard : (P p).card = 0 ∨ (P p).card = 1 ∨ (P p).card = 2 := by omega
    rcases casesCard with h | h | h <;> simp [h]
  rw [hcols] at hc
  rw [hmarks] at hm
  omega

#print axioms outsideColumnCardLeTwo
#print axioms outsidePairColumnIff
#print axioms singletonAndPairColumnsOnRow
#print axioms outsideColumnClassCounts

end LeftToSolveOrder10


namespace LeftToSolveOrder10

/-- The six five-point rows each have six further points outside the support. -/
theorem fivePointRowOutsideCount
    (I : Fin 111 → Fin 111 → Bool) (S : Finset (Fin 111))
    (hRow : ∀ l, (Finset.univ.filter fun p => I l p = true).card = 11)
    (l : Fin 111) (hl : l ∈ fivePointRows I S) :
    ((Finset.univ \ S).filter fun p => I l p = true).card = 6 := by
  classical
  let T := Finset.univ.filter fun p => I l p = true
  have ht : (T.filter fun p => p ∈ S) = S.filter fun p => I l p = true := by
    ext p
    simp [T, and_comm]
  have ho : (T.filter fun p => p ∉ S) = (Finset.univ \ S).filter fun p => I l p = true := by
    ext p
    simp [T, and_comm]
  have hf : (S.filter fun p => I l p = true).card = 5 := (Finset.mem_filter.mp hl).2
  have h : (T.filter fun p => p ∈ S).card + (T.filter fun p => p ∉ S).card = T.card := by
    simp only [Finset.card_filter, ← Finset.sum_add_distrib]
    have hs : (∑ _p ∈ T, (1 : Nat)) = T.card := by simp
    rw [← hs]
    apply Finset.sum_congr rfl
    intro p _
    by_cases hh : p ∈ S <;> simp [hh]
  rw [ht, ho, hf] at h
  have hT : T.card = 11 := hRow l
  omega

theorem a4ColumnClassCounts
    (I : Fin 111 → Fin 111 → Bool) (S : Finset (Fin 111))
    (hS : S.card = 19) (hL : (fivePointRows I S).card = 6)
    (hRow : ∀ l, (Finset.univ.filter fun p => I l p = true).card = 11)
    (hD : ∀ p, profileLineDegree I S p 3 + 2 * profileLineDegree I S p 5 =
      if p ∈ S then 9 else 4) :
    let W : Finset (Fin 111) := Finset.univ \ S
    let n0 := (W.filter fun p => (outsideColumn I S p).card = 0).card
    let n1 := (W.filter fun p => (outsideColumn I S p).card = 1).card
    let n2 := (W.filter fun p => (outsideColumn I S p).card = 2).card
    n1 = 36 - 2*n2 ∧ n0 = 56 + n2 := by
  classical
  let W : Finset (Fin 111) := Finset.univ \ S
  have hw : W.card = 92 := by
    dsimp [W]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), hS]
    simp
  have ht : (∑ p ∈ W, (outsideColumn I S p).card) = 36 := by
    calc
      _ = ∑ p ∈ W, ∑ l ∈ fivePointRows I S, if I l p = true then (1 : Nat) else 0 := by
        apply Finset.sum_congr rfl
        intro p _
        rw [outsideColumn, Finset.card_filter]
      _ = ∑ l ∈ fivePointRows I S, ∑ p ∈ W, if I l p = true then (1 : Nat) else 0 :=
        Finset.sum_comm
      _ = ∑ _l ∈ fivePointRows I S, (6 : Nat) := by
        apply Finset.sum_congr rfl
        intro l hl
        rw [← Finset.card_filter]
        exact fivePointRowOutsideCount I S hRow l hl
      _ = 36 := by simp [hL]
  exact outsideColumnClassCounts W (outsideColumn I S)
    (fun p hp => outsideColumnCardLeTwo I S hD p (Finset.mem_sdiff.mp hp).2) hw ht

#print axioms fivePointRowOutsideCount
#print axioms a4ColumnClassCounts

end LeftToSolveOrder10


namespace LeftToSolveOrder10

private theorem fiberCardEqFilter {C T : Type*} [Fintype C] [DecidableEq T]
    (pattern : C → T) (s : T) :
    Fintype.card {c // pattern c = s} =
      (Finset.univ.filter fun c => pattern c = s).card := by
  classical
  let e : {c // pattern c = s} ≃ {c // c ∈ Finset.univ.filter (fun c => pattern c = s)} :=
    { toFun := fun c => ⟨c.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, c.property⟩⟩
      invFun := fun c => ⟨c.val, (Finset.mem_filter.mp c.property).2⟩
      left_inv := fun c => Subtype.ext rfl
      right_inv := fun c => Subtype.ext rfl }
  rw [Fintype.card_congr e, Fintype.card_coe]

/-- Equal multiplicities give an actual bijection that preserves the entire
column pattern, not just its number of ones. -/
theorem columnPatternBijection {C D T : Type*}
    [Fintype C] [Fintype D] [DecidableEq T]
    (P : C → T) (Q : D → T)
    (h : ∀ t, (Finset.univ.filter fun c => P c = t).card =
              (Finset.univ.filter fun d => Q d = t).card) :
    ∃ e : C ≃ D, ∀ c, P c = Q (e c) := by
  classical
  let m (t : T) : {c // P c = t} ≃ {d // Q d = t} :=
    Fintype.equivOfCardEq ((fiberCardEqFilter P t).trans
      ((h t).trans (fiberCardEqFilter Q t).symm))
  let align : (Σ t : T, {c // P c = t}) ≃ (Σ t : T, {d // Q d = t}) :=
    Equiv.sigmaCongrRight m
  let e : C ≃ D := (Equiv.sigmaFiberEquiv P).symm.trans
    (align.trans (Equiv.sigmaFiberEquiv Q))
  refine ⟨e, ?_⟩
  intro c
  exact (m (P c) ⟨c, rfl⟩).property.symm

def a4ColumnPattern (A : Fin 6 → Fin 92 → Bool) (j : Fin 92) :
    Finset (Fin 6) :=
  Finset.univ.filter fun i => A i j = true

/-- Permute only the 92 columns; every indexed row stays fixed. -/
theorem a4PatternCountsGiveColumnPermutation
    (A B : Fin 6 → Fin 92 → Bool)
    (h : ∀ s : Finset (Fin 6),
      (Finset.univ.filter fun j => a4ColumnPattern A j = s).card =
      (Finset.univ.filter fun j => a4ColumnPattern B j = s).card) :
    ∃ e : Equiv.Perm (Fin 92), ∀ i j, A i j = B i (e j) := by
  obtain ⟨e, he⟩ := columnPatternBijection (a4ColumnPattern A) (a4ColumnPattern B) h
  refine ⟨e, ?_⟩
  intro i j
  have hi : i ∈ a4ColumnPattern A j ↔ i ∈ a4ColumnPattern B (e j) := by rw [he j]
  simp only [a4ColumnPattern, Finset.mem_filter, Finset.mem_univ, true_and] at hi
  cases ha : A i j <;> cases hb : B i (e j) <;> simp_all

#print axioms columnPatternBijection
#print axioms a4PatternCountsGiveColumnPermutation

end LeftToSolveOrder10


namespace LeftToSolveOrder10

def a4Count (A : Fin 6 → Fin 92 → Bool) (s : Finset (Fin 6)) : Nat :=
  (Finset.univ.filter fun p => a4ColumnPattern A p = s).card

/-- Count columns by summing the multiplicities of the patterns selected by W. -/
private theorem a4CountOnPatterns
    (A : Fin 6 → Fin 92 → Bool) (W : Finset (Finset (Fin 6))) :
    (∑ s ∈ W, a4Count A s) =
      (Finset.univ.filter fun p => a4ColumnPattern A p ∈ W).card := by
  classical
  simp only [a4Count, Finset.card_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  by_cases hp : a4ColumnPattern A p ∈ W
  · rw [if_pos hp, Finset.sum_eq_single (a4ColumnPattern A p)]
    · simp
    · intro s _ hne
      simp [Ne.symm hne]
    · exact fun hn => (hn hp).elim
  · rw [if_neg hp, Finset.sum_eq_zero]
    intro s hs
    have hn : a4ColumnPattern A p ≠ s := by
      intro h
      apply hp
      rw [h]
      exact hs
    simp [hn]

private theorem a4CountZeroOfLarge
    (A : Fin 6 → Fin 92 → Bool) (s : Finset (Fin 6))
    (cap : ∀ p, (a4ColumnPattern A p).card ≤ 2) (hl : 2 < s.card) :
    a4Count A s = 0 := by
  have he : (Finset.univ.filter fun p => a4ColumnPattern A p = s) = ∅ := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    intro hp
    have h := cap p
    rw [hp] at h
    omega
  simp [a4Count, he]

private theorem cardTwoIsPair (s : Finset (Fin 6)) (h : s.card = 2) :
    ∃ i j, i ≠ j ∧ s = {i, j} := by
  have hpos : 0 < s.card := by omega
  obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
  have hc := Finset.card_erase_of_mem hi
  have hh : 0 < (s.erase i).card := by omega
  obtain ⟨j, hj⟩ := Finset.card_pos.mp hh
  obtain ⟨hne, hjs⟩ := Finset.mem_erase.mp hj
  refine ⟨i, j, hne.symm, ?_⟩
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl
    · exact hi
    · exact hjs
  · rw [h]
    simp [hne.symm]

/-- Two-ones multiplicities and row totals determine all pattern counts,
when larger patterns are forbidden and both blocks have 92 columns. -/
theorem a4PatternCountsFromPairCounts
    (A B : Fin 6 → Fin 92 → Bool)
    (capA : ∀ p, (a4ColumnPattern A p).card ≤ 2)
    (capB : ∀ p, (a4ColumnPattern B p).card ≤ 2)
    (rows : ∀ i : Fin 6, (Finset.univ.filter fun p => A i p = true).card =
      (Finset.univ.filter fun p => B i p = true).card)
    (pairs : ∀ i j : Fin 6, i ≠ j → a4Count A {i, j} = a4Count B {i, j}) :
    ∀ s, a4Count A s = a4Count B s := by
  classical
  have multi (s : Finset (Fin 6)) (h : 2 ≤ s.card) : a4Count A s = a4Count B s := by
    by_cases he : s.card = 2
    · obtain ⟨i, j, hne, rfl⟩ := cardTwoIsPair s he
      exact pairs i j hne
    · rw [a4CountZeroOfLarge A s capA (by omega), a4CountZeroOfLarge B s capB (by omega)]
  have single (i : Fin 6) : a4Count A {i} = a4Count B {i} := by
    let W : Finset (Finset (Fin 6)) := Finset.univ.filter fun s => i ∈ s
    have hmem : ({i} : Finset (Fin 6)) ∈ W := by simp [W]
    have ha := a4CountOnPatterns A W
    have hb := a4CountOnPatterns B W
    simp only [W, Finset.mem_filter, Finset.mem_univ, true_and, a4ColumnPattern] at ha hb
    change (∑ s ∈ W, a4Count A s) = (Finset.univ.filter fun p => A i p = true).card at ha
    change (∑ s ∈ W, a4Count B s) = (Finset.univ.filter fun p => B i p = true).card at hb
    rw [← Finset.add_sum_erase W _ hmem] at ha hb
    have hrest : (∑ s ∈ W.erase {i}, a4Count A s) =
        ∑ s ∈ W.erase {i}, a4Count B s := by
      apply Finset.sum_congr rfl
      intro s hs
      obtain ⟨hn, hm⟩ := Finset.mem_erase.mp hs
      have hi : i ∈ s := (Finset.mem_filter.mp hm).2
      apply multi s
      by_contra hlt
      apply hn
      symm
      apply Finset.eq_of_subset_of_card_le
      · simpa using hi
      · rw [Finset.card_singleton]
        omega
    have hr := rows i
    omega
  have nonempty (s : Finset (Fin 6)) (hs : s ≠ ∅) : a4Count A s = a4Count B s := by
    by_cases h : 2 ≤ s.card
    · exact multi s h
    · have hh : s.card = 1 := by
        have hp := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hs)
        omega
      obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hh
      exact single i
  have empty : a4Count A ∅ = a4Count B ∅ := by
    let W : Finset (Finset (Fin 6)) := Finset.univ
    have hmem : (∅ : Finset (Fin 6)) ∈ W := Finset.mem_univ _
    have ha : (∑ s ∈ W, a4Count A s) = 92 := by
      simpa [W] using a4CountOnPatterns A W
    have hb : (∑ s ∈ W, a4Count B s) = 92 := by
      simpa [W] using a4CountOnPatterns B W
    rw [← Finset.add_sum_erase W _ hmem] at ha hb
    have hrest : (∑ s ∈ W.erase ∅, a4Count A s) = ∑ s ∈ W.erase ∅, a4Count B s := by
      apply Finset.sum_congr rfl
      intro s hs
      exact nonempty s (Finset.mem_erase.mp hs).1
    omega
  intro s
  by_cases h : s = ∅
  · simpa [h] using empty
  · exact nonempty s h

/-- Two outside blocks with the same inside block are equal up to column
reordering, under the stated degree and pair-pattern conditions. -/
theorem sameA1GivesA4Permutation
    (X : Fin 6 → Fin 19 → Bool) (A B : Fin 6 → Fin 92 → Bool)
    (capA : ∀ p, (a4ColumnPattern A p).card ≤ 2)
    (capB : ∀ p, (a4ColumnPattern B p).card ≤ 2)
    (rowsA : ∀ i, (Finset.univ.filter fun p => A i p = true).card = 6)
    (rowsB : ∀ i, (Finset.univ.filter fun p => B i p = true).card = 6)
    (pairsA : ∀ i j : Fin 6, i ≠ j → a4Count A {i, j} =
      if ∃ p : Fin 19, X i p = true ∧ X j p = true then 0 else 1)
    (pairsB : ∀ i j : Fin 6, i ≠ j → a4Count B {i, j} =
      if ∃ p : Fin 19, X i p = true ∧ X j p = true then 0 else 1) :
    ∃ e : Equiv.Perm (Fin 92), ∀ i j, A i j = B i (e j) := by
  exact a4PatternCountsGiveColumnPermutation A B
    (a4PatternCountsFromPairCounts A B capA capB
      (fun i => (rowsA i).trans (rowsB i).symm)
      (fun i j h => (pairsA i j h).trans (pairsB i j h).symm))

#print axioms a4PatternCountsFromPairCounts
#print axioms sameA1GivesA4Permutation

end LeftToSolveOrder10


namespace LeftToSolveOrder10

def threePointRows (I : Fin 111 → Fin 111 → Bool) (S : Finset (Fin 111)) :
    Finset (Fin 111) :=
  Finset.univ.filter fun l => (S.filter fun q => I l q = true).card = 3

/-- Extract A2 without changing the support-point indexing already used in A1.
There is no repeated line across A1 and A2, and no two-by-two all-one
submatrix can use two A2 rows or one row from each block. -/
theorem weight19ProfileSuppliesA2
    (I : Fin 111 → Fin 111 → Bool) (S : Finset (Fin 111))
    (hThree : (threePointRows I S).card = 37)
    (a1 : Fin 6 ↪ Fin 111)
    (hA1 : ∀ i, (S.filter fun p => I (a1 i) p = true).card = 5)
    (col : Fin 19 ↪ Fin 111) (hCol : ∀ p, p ∈ S ↔ ∃ j, col j = p)
    (hMeet : ∀ l m, l ≠ m → ∃! p, I l p = true ∧ I m p = true) :
    ∃ a2 : Fin 37 ↪ Fin 111,
      (∀ l, l ∈ threePointRows I S ↔ ∃ i, a2 i = l) ∧
      (∀ i, (Finset.univ.filter fun j => I (a2 i) (col j) = true).card = 3) ∧
      (∀ i k, a1 i ≠ a2 k) ∧
      (∀ i k, i ≠ k → ∀ j m, j ≠ m →
        ¬ (I (a2 i) (col j) = true ∧ I (a2 k) (col j) = true ∧
           I (a2 i) (col m) = true ∧ I (a2 k) (col m) = true)) ∧
      (∀ i k j m, j ≠ m →
        ¬ (I (a1 i) (col j) = true ∧ I (a2 k) (col j) = true ∧
           I (a1 i) (col m) = true ∧ I (a2 k) (col m) = true)) := by
  classical
  let L := threePointRows I S
  have hc : Fintype.card {l // l ∈ L} = 37 := by
    rw [Fintype.card_coe]
    exact hThree
  let e : Fin 37 ≃ {l // l ∈ L} := (Fintype.equivFinOfCardEq hc).symm
  let r : Fin 37 ↪ Fin 111 := ⟨fun i => (e i).val, fun _ _ h => e.injective (Subtype.ext h)⟩
  have hcolIn (j : Fin 19) : col j ∈ S := (hCol (col j)).mpr ⟨j, rfl⟩
  have rowThree (i : Fin 37) : (S.filter fun p => I (r i) p = true).card = 3 :=
    (Finset.mem_filter.mp (e i).property).2
  have separate (i : Fin 6) (k : Fin 37) : a1 i ≠ r k := by
    intro h
    have hh := hA1 i
    rw [h, rowThree k] at hh
    omega
  have noTwo (l m : Fin 111) (hlm : l ≠ m) (j k : Fin 19) (hjk : j ≠ k) :
      ¬ (I l (col j) = true ∧ I m (col j) = true ∧
        I l (col k) = true ∧ I m (col k) = true) := by
    intro h
    obtain ⟨_, _, hu⟩ := hMeet l m hlm
    exact hjk (col.injective ((hu (col j) ⟨h.1, h.2.1⟩).trans
      (hu (col k) ⟨h.2.2.1, h.2.2.2⟩).symm))
  refine ⟨r, ?_, ?_, separate, ?_, ?_⟩
  · intro l
    constructor
    · intro hl
      let q : {l // l ∈ L} := ⟨l, hl⟩
      exact ⟨e.symm q, congrArg Subtype.val (e.apply_symm_apply q)⟩
    · rintro ⟨i, hi⟩
      rw [← hi]
      exact (e i).property
  · intro i
    rw [← rowThree i]
    apply Finset.card_bij (fun j _ => col j)
    · intro j hj
      exact Finset.mem_filter.mpr ⟨hcolIn j, (Finset.mem_filter.mp hj).2⟩
    · intro j _ m _ heq
      exact col.injective heq
    · intro p hp
      obtain ⟨j, hj⟩ := (hCol p).mp (Finset.mem_filter.mp hp).1
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [hj]
        exact (Finset.mem_filter.mp hp).2⟩, hj⟩
  · intro i k hik j m hjm
    exact noTwo (r i) (r k) (fun h => hik (r.injective h)) j m hjm
  · intro i k j m hjm
    exact noTwo (a1 i) (r k) (separate i k) j m hjm

#print axioms weight19ProfileSuppliesA2

end LeftToSolveOrder10


namespace LeftToSolveOrder10

/-- An injective row list of the right length gives all and only the rows
of its specified intersection class. -/
theorem completeProfileRowAddresses
    (I : Fin 111 → Fin 111 → Bool) (S : Finset (Fin 111))
    (k n : Nat) (r : Fin n ↪ Fin 111)
    (hn : (Finset.univ.filter fun l => (S.filter fun p => I l p = true).card = k).card = n)
    (hr : ∀ i, (S.filter fun p => I (r i) p = true).card = k) :
    ∀ l, (S.filter fun p => I l p = true).card = k ↔ ∃ i, r i = l := by
  classical
  let L := Finset.univ.filter fun l => (S.filter fun p => I l p = true).card = k
  let R := Finset.univ.image (fun i => r i)
  have hR : R.card = n := by
    dsimp [R]
    rw [Finset.card_image_of_injective _ r.injective]
    simp
  have hRL : R = L := by
    apply Finset.eq_of_subset_of_card_le
    · intro l hl
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hl
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr i⟩
    · rw [hR]
      exact Nat.le_of_eq hn
  intro l
  constructor
  · intro h
    have hL : l ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (hRL.symm ▸ hL)
    exact ⟨i, hi⟩
  · rintro ⟨i, rfl⟩
    exact hr i

theorem addressedColumnDegree
    (I : Fin 111 → Fin 111 → Bool) (S : Finset (Fin 111))
    (k n : Nat) (r : Fin n ↪ Fin 111)
    (h : ∀ l, (S.filter fun p => I l p = true).card = k ↔ ∃ i, r i = l)
    (p : Fin 111) :
    (Finset.univ.filter fun i => I (r i) p = true).card =
      profileLineDegree I S p k := by
  classical
  unfold profileLineDegree
  apply Finset.card_bij (fun i _ => r i)
  · intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (h (r i)).mpr ⟨i, rfl⟩,
      (Finset.mem_filter.mp hi).2⟩
  · intro i _ j _ hij
    exact r.injective hij
  · intro l hl
    obtain ⟨hc, hI⟩ := (Finset.mem_filter.mp hl).2
    obtain ⟨i, hi⟩ := (h l).mp hc
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [hi]⟩, hi⟩

/-- The accepted per-point identity becomes the column equation for A1 and A2
under the same nineteen original column addresses. -/
theorem weight19A2ColumnCount
    (I : Fin 111 → Fin 111 → Bool) (S : Finset (Fin 111))
    (hFive : (fivePointRows I S).card = 6)
    (hThree : (threePointRows I S).card = 37)
    (hD : ∀ p, profileLineDegree I S p 3 + 2 * profileLineDegree I S p 5 =
      if p ∈ S then 9 else 4)
    (r1 : Fin 6 ↪ Fin 111) (r2 : Fin 37 ↪ Fin 111)
    (hr1 : ∀ i, (S.filter fun p => I (r1 i) p = true).card = 5)
    (hr2 : ∀ i, (S.filter fun p => I (r2 i) p = true).card = 3)
    (c : Fin 19 ↪ Fin 111) (hc : ∀ j, c j ∈ S) (j : Fin 19) :
    let a1 := (Finset.univ.filter fun i => I (r1 i) (c j) = true).card
    let a2 := (Finset.univ.filter fun i => I (r2 i) (c j) = true).card
    a2 + 2*a1 = 9 ∧ a2 = 9 - 2*a1 ∧ a1 ≤ 4 := by
  dsimp only
  have h1 := addressedColumnDegree I S 5 6 r1
    (completeProfileRowAddresses I S 5 6 r1 hFive hr1) (c j)
  have h2 := addressedColumnDegree I S 3 37 r2
    (completeProfileRowAddresses I S 3 37 r2 hThree hr2) (c j)
  have hd := hD (c j)
  rw [if_pos (hc j)] at hd
  rw [h1, h2]
  omega

#print axioms completeProfileRowAddresses
#print axioms addressedColumnDegree
#print axioms weight19A2ColumnCount

end LeftToSolveOrder10


namespace LeftToSolveOrder10

def onePointRows (I : Fin 111 → Fin 111 → Bool) (S : Finset (Fin 111)) :
    Finset (Fin 111) :=
  Finset.univ.filter fun l => (S.filter fun q => I l q = true).card = 1

/-- The 68 one-point lines on the original support indexing. -/
theorem weight19ProfileSuppliesA3
    (I : Fin 111 → Fin 111 → Bool) (S : Finset (Fin 111))
    (hOne : (onePointRows I S).card = 68)
    (col : Fin 19 ↪ Fin 111) (hCol : ∀ p, p ∈ S ↔ ∃ j, col j = p) :
    ∃ a3 : Fin 68 ↪ Fin 111,
      (∀ l, l ∈ onePointRows I S ↔ ∃ i, a3 i = l) ∧
      (∀ i, (S.filter fun p => I (a3 i) p = true).card = 1) ∧
      (∀ i, (Finset.univ.filter fun j => I (a3 i) (col j) = true).card = 1) := by
  classical
  let L := onePointRows I S
  have hL : Fintype.card {l // l ∈ L} = 68 := by
    rw [Fintype.card_coe]
    exact hOne
  let e : Fin 68 ≃ {l // l ∈ L} := (Fintype.equivFinOfCardEq hL).symm
  let r : Fin 68 ↪ Fin 111 := ⟨fun i => (e i).val, fun _ _ h => e.injective (Subtype.ext h)⟩
  have hRow (i : Fin 68) : (S.filter fun p => I (r i) p = true).card = 1 :=
    (Finset.mem_filter.mp (e i).property).2
  refine ⟨r, ?_, hRow, ?_⟩
  · intro l
    constructor
    · intro hl
      let q : {l // l ∈ L} := ⟨l, hl⟩
      exact ⟨e.symm q, congrArg Subtype.val (e.apply_symm_apply q)⟩
    · rintro ⟨i, hi⟩
      rw [← hi]
      exact (e i).property
  · intro i
    rw [← hRow i]
    apply Finset.card_bij (fun j _ => col j)
    · intro j hj
      exact Finset.mem_filter.mpr ⟨(hCol (col j)).mpr ⟨j, rfl⟩, (Finset.mem_filter.mp hj).2⟩
    · intro j _ k _ h
      exact col.injective h
    · intro p hp
      obtain ⟨j, hj⟩ := (hCol p).mp (Finset.mem_filter.mp hp).1
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [hj]
        exact (Finset.mem_filter.mp hp).2⟩, hj⟩

/-- Classifying lines by intersection size partitions all eleven lines
through any point, whether or not the point is in the support. -/
theorem weight19ProfilePointDegree
    (I : Fin 111 → Fin 111 → Bool) (S : Finset (Fin 111))
    (hClass : ∀ l, (S.filter fun q => I l q = true).card = 1 ∨
      (S.filter fun q => I l q = true).card = 3 ∨ (S.filter fun q => I l q = true).card = 5)
    (pointDegree : ∀ p, (Finset.univ.filter fun l => I l p = true).card = 11)
    (p : Fin 111) :
    profileLineDegree I S p 1 + profileLineDegree I S p 3 + profileLineDegree I S p 5 = 11 := by
  rw [← pointDegree p]
  simp only [profileLineDegree, Finset.card_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro l _
  rcases hClass l with h | h | h <;> by_cases hi : I l p = true <;> simp [h, hi]

/-- On the pinned support, the A3 column count is the A1 count plus two. -/
theorem weight19A3ColumnCount
    (I : Fin 111 → Fin 111 → Bool) (S : Finset (Fin 111))
    (hFive : (fivePointRows I S).card = 6)
    (hOne : (onePointRows I S).card = 68)
    (hClass : ∀ l, (S.filter fun q => I l q = true).card = 1 ∨
      (S.filter fun q => I l q = true).card = 3 ∨ (S.filter fun q => I l q = true).card = 5)
    (pointDegree : ∀ p, (Finset.univ.filter fun l => I l p = true).card = 11)
    (hD : ∀ p, profileLineDegree I S p 3 + 2 * profileLineDegree I S p 5 =
      if p ∈ S then 9 else 4)
    (r1 : Fin 6 ↪ Fin 111) (r3 : Fin 68 ↪ Fin 111)
    (hr1 : ∀ i, (S.filter fun p => I (r1 i) p = true).card = 5)
    (hr3 : ∀ i, (S.filter fun p => I (r3 i) p = true).card = 1)
    (c : Fin 19 ↪ Fin 111) (hc : ∀ j, c j ∈ S) (j : Fin 19) :
    (Finset.univ.filter fun i => I (r3 i) (c j) = true).card =
      (Finset.univ.filter fun i => I (r1 i) (c j) = true).card + 2 := by
  have h1 := addressedColumnDegree I S 5 6 r1
    (completeProfileRowAddresses I S 5 6 r1 hFive hr1) (c j)
  have h3 := addressedColumnDegree I S 1 68 r3
    (completeProfileRowAddresses I S 1 68 r3 hOne hr3) (c j)
  have hd := hD (c j)
  rw [if_pos (hc j)] at hd
  have hp := weight19ProfilePointDegree I S hClass pointDegree (c j)
  rw [h1, h3]
  omega

#print axioms weight19ProfileSuppliesA3
#print axioms weight19ProfilePointDegree
#print axioms weight19A3ColumnCount

end LeftToSolveOrder10

namespace LeftToSolveOrder10

private theorem a3SingletonMask {s : Finset (Fin 19)} (h : s.card = 1)
    (j : Fin 19) : s = {j} ↔ j ∈ s := by
  constructor
  · rintro rfl
    simp
  · intro hj
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro k hk
      have hk' : k = j := by simpa using hk
      simpa [hk'] using hj
    · simp [h]

/-- Equal column totals determine the one-point rows up to row permutation. -/
theorem onePointRowsUnique
    (A B : Fin 68 → Fin 19 → Bool)
    (hA : ∀ i, (Finset.univ.filter fun j => A i j = true).card = 1)
    (hB : ∀ i, (Finset.univ.filter fun j => B i j = true).card = 1)
    (hcol : ∀ j, (Finset.univ.filter fun i => A i j = true).card =
      (Finset.univ.filter fun i => B i j = true).card) :
    ∃ e : Equiv.Perm (Fin 68), ∀ i j, A i j = B (e i) j := by
  classical
  let P : Fin 68 → Finset (Fin 19) := fun i => Finset.univ.filter fun j => A i j = true
  let Q : Fin 68 → Finset (Fin 19) := fun i => Finset.univ.filter fun j => B i j = true
  have ha (j : Fin 19) : (Finset.univ.filter fun i => P i = {j}) =
      (Finset.univ.filter fun i => A i j = true) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [a3SingletonMask (hA i)]
    simp [P]
  have hb (j : Fin 19) : (Finset.univ.filter fun i => Q i = {j}) =
      (Finset.univ.filter fun i => B i j = true) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [a3SingletonMask (hB i)]
    simp [Q]
  have hfiber : ∀ s : Finset (Fin 19),
      (Finset.univ.filter fun i => P i = s).card =
      (Finset.univ.filter fun i => Q i = s).card := by
    intro s
    by_cases hs : s.card = 1
    · obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp hs
      rw [ha j, hb j]
      exact hcol j
    · have hp (i : Fin 68) : P i ≠ s := fun h => hs ((congrArg Finset.card h).symm.trans (hA i))
      have hq (i : Fin 68) : Q i ≠ s := fun h => hs ((congrArg Finset.card h).symm.trans (hB i))
      simp [hp, hq]
  obtain ⟨e, he⟩ := columnPatternBijection P Q hfiber
  refine ⟨e, fun i j => ?_⟩
  have hi : j ∈ P i ↔ j ∈ Q (e i) := by rw [he i]
  simp only [P, Q, Finset.mem_filter, Finset.mem_univ, true_and] at hi
  cases ha' : A i j <;> cases hb' : B (e i) j <;> simp_all

/-- The same addressed A1 fixes the A3 multiplicities, without a column permutation. -/
theorem weight19A3Unique
    (X : Fin 6 → Fin 19 → Bool) (A B : Fin 68 → Fin 19 → Bool)
    (hA : ∀ i, (Finset.univ.filter fun j => A i j = true).card = 1)
    (hB : ∀ i, (Finset.univ.filter fun j => B i j = true).card = 1)
    (hAc : ∀ j, (Finset.univ.filter fun i => A i j = true).card =
      (Finset.univ.filter fun i => X i j = true).card + 2)
    (hBc : ∀ j, (Finset.univ.filter fun i => B i j = true).card =
      (Finset.univ.filter fun i => X i j = true).card + 2) :
    ∃ e : Equiv.Perm (Fin 68), ∀ i j, A i j = B (e i) j :=
  onePointRowsUnique A B hA hB fun j => (hAc j).trans (hBc j).symm

#print axioms onePointRowsUnique
#print axioms weight19A3Unique

end LeftToSolveOrder10


namespace LeftToSolveOrder10

/-- The outside columns enumerate the original point addresses off the support. -/
theorem weight19OutsidePointAddresses (S : Finset (Fin 111)) (hS : S.card = 19) :
    ∃ c : Fin 92 ↪ Fin 111, ∀ p, p ∉ S ↔ ∃ j, c j = p := by
  classical
  let C : Finset (Fin 111) := Finset.univ \ S
  have hc : Fintype.card {p // p ∈ C} = 92 := by
    rw [Fintype.card_coe]
    change (Finset.univ \ S).card = 92
    simp [Finset.card_sdiff, hS]
  let e : Fin 92 ≃ {p // p ∈ C} := (Fintype.equivFinOfCardEq hc).symm
  let c : Fin 92 ↪ Fin 111 := ⟨fun j => (e j).val, fun _ _ h => e.injective (Subtype.ext h)⟩
  refine ⟨c, fun p => ⟨?_, ?_⟩⟩
  · intro hp
    have hm : p ∈ C := by simp [C, hp]
    exact ⟨e.symm ⟨p, hm⟩, congrArg Subtype.val (e.apply_symm_apply ⟨p, hm⟩)⟩
  · rintro ⟨j, rfl⟩
    exact (Finset.mem_sdiff.mp (e j).property).2

/-- The A5 column counts use the same outside points and row addresses as A4 and A2. -/
theorem weight19A5ColumnCount
    (I : Fin 111 → Fin 111 → Bool) (S : Finset (Fin 111))
    (hFive : (fivePointRows I S).card = 6)
    (hThree : (threePointRows I S).card = 37)
    (hD : ∀ p, profileLineDegree I S p 3 + 2 * profileLineDegree I S p 5 =
      if p ∈ S then 9 else 4)
    (r1 : Fin 6 ↪ Fin 111) (r2 : Fin 37 ↪ Fin 111)
    (hr1 : ∀ i, (S.filter fun p => I (r1 i) p = true).card = 5)
    (hr2 : ∀ i, (S.filter fun p => I (r2 i) p = true).card = 3)
    (c : Fin 92 ↪ Fin 111) (hc : ∀ j, c j ∉ S) (j : Fin 92) :
    let a4 := (Finset.univ.filter fun i => I (r1 i) (c j) = true).card
    let a5 := (Finset.univ.filter fun i => I (r2 i) (c j) = true).card
    a5 + 2*a4 = 4 ∧ a5 = 4 - 2*a4 ∧ a4 ≤ 2 ∧ (a5 = 0 ∨ a5 = 2 ∨ a5 = 4) := by
  dsimp only
  have h4 := addressedColumnDegree I S 5 6 r1
    (completeProfileRowAddresses I S 5 6 r1 hFive hr1) (c j)
  have h5 := addressedColumnDegree I S 3 37 r2
    (completeProfileRowAddresses I S 3 37 r2 hThree hr2) (c j)
  have hd := hD (c j)
  rw [if_neg (hc j)] at hd
  rw [h4, h5]
  omega

#print axioms weight19OutsidePointAddresses
#print axioms weight19A5ColumnCount
end LeftToSolveOrder10


namespace LeftToSolveOrder10

/-- At the same outside address, eleven lines split across A4, A5 and A6. -/
theorem weight19A6ColumnCount
    (I : Fin 111 → Fin 111 → Bool) (S : Finset (Fin 111))
    (hFive : (fivePointRows I S).card = 6)
    (hThree : (threePointRows I S).card = 37)
    (hOne : (onePointRows I S).card = 68)
    (hClass : ∀ l, (S.filter fun q => I l q = true).card = 1 ∨
      (S.filter fun q => I l q = true).card = 3 ∨ (S.filter fun q => I l q = true).card = 5)
    (pointDegree : ∀ p, (Finset.univ.filter fun l => I l p = true).card = 11)
    (hD : ∀ p, profileLineDegree I S p 3 + 2 * profileLineDegree I S p 5 =
      if p ∈ S then 9 else 4)
    (r1 : Fin 6 ↪ Fin 111) (r2 : Fin 37 ↪ Fin 111) (r3 : Fin 68 ↪ Fin 111)
    (hr1 : ∀ i, (S.filter fun p => I (r1 i) p = true).card = 5)
    (hr2 : ∀ i, (S.filter fun p => I (r2 i) p = true).card = 3)
    (hr3 : ∀ i, (S.filter fun p => I (r3 i) p = true).card = 1)
    (c : Fin 92 ↪ Fin 111) (hc : ∀ j, c j ∉ S) (j : Fin 92) :
    let a4 := (Finset.univ.filter fun i => I (r1 i) (c j) = true).card
    let a5 := (Finset.univ.filter fun i => I (r2 i) (c j) = true).card
    let a6 := (Finset.univ.filter fun i => I (r3 i) (c j) = true).card
    a4 + a5 + a6 = 11 ∧ a6 = a4 + 7 ∧ (a6 = 7 ∨ a6 = 8 ∨ a6 = 9) := by
  dsimp only
  have h4 := addressedColumnDegree I S 5 6 r1
    (completeProfileRowAddresses I S 5 6 r1 hFive hr1) (c j)
  have h5 := addressedColumnDegree I S 3 37 r2
    (completeProfileRowAddresses I S 3 37 r2 hThree hr2) (c j)
  have h6 := addressedColumnDegree I S 1 68 r3
    (completeProfileRowAddresses I S 1 68 r3 hOne hr3) (c j)
  have ha5 := weight19A5ColumnCount I S hFive hThree hD r1 r2 hr1 hr2 c hc j
  dsimp only at ha5
  have ht := weight19ProfilePointDegree I S hClass pointDegree (c j)
  omega

#print axioms weight19A6ColumnCount
end LeftToSolveOrder10


namespace LeftToSolveOrder10

/-- Count the outside entries at the retained addresses of a single original line. -/
theorem addressedOutsideRowCount
    (I : Fin 111 → Fin 111 → Bool) (S : Finset (Fin 111))
    (c : Fin 92 ↪ Fin 111) (hc : ∀ p, p ∉ S ↔ ∃ j, c j = p)
    (l : Fin 111) :
    (Finset.univ.filter fun j => I l (c j) = true).card +
        (S.filter fun p => I l p = true).card =
      (Finset.univ.filter fun p => I l p = true).card := by
  classical
  let T := Finset.univ.filter fun p => I l p = true
  have ht : (T.filter fun p => p ∈ S) = S.filter fun p => I l p = true := by
    ext p
    simp [T, and_comm]
  have ho : (Finset.univ.filter fun j => I l (c j) = true).card =
      (T.filter fun p => p ∉ S).card := by
    apply Finset.card_bij (fun j _ => c j)
    · intro j hj
      refine Finset.mem_filter.mpr ⟨?_, (hc (c j)).mpr ⟨j, rfl⟩⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
    · intro j _ k _ h
      exact c.injective h
    · intro p hp
      obtain ⟨j, hj⟩ := (hc p).mp (Finset.mem_filter.mp hp).2
      have hI := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [hj]⟩, hj⟩
  have h : (T.filter fun p => p ∈ S).card + (T.filter fun p => p ∉ S).card = T.card := by
    simp only [Finset.card_filter, ← Finset.sum_add_distrib]
    have hs : (∑ _p ∈ T, (1 : Nat)) = T.card := by simp
    rw [← hs]
    apply Finset.sum_congr rfl
    intro p _
    by_cases hh : p ∈ S <;> simp [hh]
  rw [ho, ← ht]
  exact (Nat.add_comm _ _).trans h

/-- The rows of A4/A5/A6 use the original lines of A1/A2/A3, respectively. -/
theorem weight19PairedOutsideRowCounts
    (I : Fin 111 → Fin 111 → Bool) (S : Finset (Fin 111))
    (hRow : ∀ l, (Finset.univ.filter fun p => I l p = true).card = 11)
    (r1 : Fin 6 ↪ Fin 111) (r2 : Fin 37 ↪ Fin 111) (r3 : Fin 68 ↪ Fin 111)
    (hr1 : ∀ i, (S.filter fun p => I (r1 i) p = true).card = 5)
    (hr2 : ∀ i, (S.filter fun p => I (r2 i) p = true).card = 3)
    (hr3 : ∀ i, (S.filter fun p => I (r3 i) p = true).card = 1)
    (c : Fin 92 ↪ Fin 111) (hc : ∀ p, p ∉ S ↔ ∃ j, c j = p) :
    (∀ i, (Finset.univ.filter fun j => I (r1 i) (c j) = true).card = 6) ∧
    (∀ i, (Finset.univ.filter fun j => I (r2 i) (c j) = true).card = 8) ∧
    (∀ i, (Finset.univ.filter fun j => I (r3 i) (c j) = true).card = 10) := by
  have step (l : Fin 111) := addressedOutsideRowCount I S c hc l
  refine ⟨fun i => ?_, fun i => ?_, fun i => ?_⟩
  · have h := step (r1 i)
    rw [hr1 i, hRow] at h
    omega
  · have h := step (r2 i)
    rw [hr2 i, hRow] at h
    omega
  · have h := step (r3 i)
    rw [hr3 i, hRow] at h
    omega

#print axioms addressedOutsideRowCount
#print axioms weight19PairedOutsideRowCounts
end LeftToSolveOrder10


namespace LeftToSolveOrder10

private def joinDisjointAddresses {A B C : Type*} (a : A ↪ C) (b : B ↪ C)
    (hab : ∀ i j, a i ≠ b j) : (A ⊕ B) ↪ C where
  toFun := Sum.elim a b
  inj' := by
    intro x y h
    rcases x with x | x <;> rcases y with y | y
    · exact congrArg Sum.inl (a.injective h)
    · exact (hab x y h).elim
    · exact (hab y x h.symm).elim
    · exact congrArg Sum.inr (b.injective h)

/-- Reindex incidence through injective line and point addresses. -/
theorem addressedNoRectangle {R P : Type*}
    (I : Fin 111 → Fin 111 → Bool)
    (r : R ↪ Fin 111) (c : P ↪ Fin 111)
    (hMeet : ∀ l m, l ≠ m → ∃! p, I l p = true ∧ I m p = true)
    (i m : R) (hi : i ≠ m) (j n : P) (hj : j ≠ n) :
    ¬ (I (r i) (c j) = true ∧ I (r m) (c j) = true ∧
       I (r i) (c n) = true ∧ I (r m) (c n) = true) := by
  rintro ⟨hij, hmj, hin, hmn⟩
  have hline : r i ≠ r m := fun h => hi (r.injective h)
  obtain ⟨p, _, hunique⟩ := hMeet (r i) (r m) hline
  exact hj (c.injective ((hunique (c j) ⟨hij, hmj⟩).trans
    (hunique (c n) ⟨hin, hmn⟩).symm))

/-- The six blocks, read through the original lines and points. -/
def weight19JoinedEntry
    (I : Fin 111 → Fin 111 → Bool)
    (r1 : Fin 6 ↪ Fin 111) (r2 : Fin 37 ↪ Fin 111) (r3 : Fin 68 ↪ Fin 111)
    (cIn : Fin 19 ↪ Fin 111) (cOut : Fin 92 ↪ Fin 111)
    (i : Fin 6 ⊕ (Fin 37 ⊕ Fin 68)) (j : Fin 19 ⊕ Fin 92) : Bool :=
  I (Sum.elim r1 (Sum.elim r2 r3) i) (Sum.elim cIn cOut j)

/-- All original rows and columns occur exactly once, and the joined blocks forbid rectangles. -/
theorem weight19JoinedNoRectangle
    (I : Fin 111 → Fin 111 → Bool) (S : Finset (Fin 111))
    (r1 : Fin 6 ↪ Fin 111) (r2 : Fin 37 ↪ Fin 111) (r3 : Fin 68 ↪ Fin 111)
    (h1 : ∀ l, (S.filter fun p => I l p = true).card = 5 ↔ ∃ i, r1 i = l)
    (h2 : ∀ l, (S.filter fun p => I l p = true).card = 3 ↔ ∃ i, r2 i = l)
    (h3 : ∀ l, (S.filter fun p => I l p = true).card = 1 ↔ ∃ i, r3 i = l)
    (hClass : ∀ l, (S.filter fun q => I l q = true).card = 1 ∨
      (S.filter fun q => I l q = true).card = 3 ∨ (S.filter fun q => I l q = true).card = 5)
    (cIn : Fin 19 ↪ Fin 111) (cOut : Fin 92 ↪ Fin 111)
    (hcIn : ∀ p, p ∈ S ↔ ∃ j, cIn j = p)
    (hcOut : ∀ p, p ∉ S ↔ ∃ j, cOut j = p)
    (hMeet : ∀ l m, l ≠ m → ∃! p, I l p = true ∧ I m p = true) :
    Function.Bijective (Sum.elim r1 (Sum.elim r2 r3)) ∧
    Function.Bijective (Sum.elim cIn cOut) ∧
    (∀ i m, i ≠ m → ∀ j n, j ≠ n →
      ¬ (weight19JoinedEntry I r1 r2 r3 cIn cOut i j = true ∧
         weight19JoinedEntry I r1 r2 r3 cIn cOut m j = true ∧
         weight19JoinedEntry I r1 r2 r3 cIn cOut i n = true ∧
         weight19JoinedEntry I r1 r2 r3 cIn cOut m n = true)) := by
  classical
  have d23 (i : Fin 37) (j : Fin 68) : r2 i ≠ r3 j := by
    intro h
    have a := (h2 (r2 i)).mpr ⟨i, rfl⟩
    have b := (h3 (r2 i)).mpr ⟨j, h.symm⟩
    omega
  let r23 := joinDisjointAddresses r2 r3 d23
  have d123 (i : Fin 6) (j : Fin 37 ⊕ Fin 68) : r1 i ≠ r23 j := by
    intro h
    have a := (h1 (r1 i)).mpr ⟨i, rfl⟩
    rcases j with j | j
    · have b := (h2 (r1 i)).mpr ⟨j, h.symm⟩
      omega
    · have b := (h3 (r1 i)).mpr ⟨j, h.symm⟩
      omega
  have dc (i : Fin 19) (j : Fin 92) : cIn i ≠ cOut j := by
    intro h
    exact ((hcOut (cIn i)).mpr ⟨j, h.symm⟩) ((hcIn (cIn i)).mpr ⟨i, rfl⟩)
  let r := joinDisjointAddresses r1 r23 d123
  let c := joinDisjointAddresses cIn cOut dc
  refine ⟨⟨r.injective, ?_⟩, ⟨c.injective, ?_⟩, ?_⟩
  · intro l
    rcases hClass l with h | h | h
    · obtain ⟨i, hi⟩ := (h3 l).mp h
      exact ⟨Sum.inr (Sum.inr i), hi⟩
    · obtain ⟨i, hi⟩ := (h2 l).mp h
      exact ⟨Sum.inr (Sum.inl i), hi⟩
    · obtain ⟨i, hi⟩ := (h1 l).mp h
      exact ⟨Sum.inl i, hi⟩
  · intro p
    by_cases hp : p ∈ S
    · obtain ⟨j, hj⟩ := (hcIn p).mp hp
      exact ⟨Sum.inl j, hj⟩
    · obtain ⟨j, hj⟩ := (hcOut p).mp hp
      exact ⟨Sum.inr j, hj⟩
  · exact fun i m hi j n hj => addressedNoRectangle I r c hMeet i m hi j n hj

#print axioms addressedNoRectangle
#print axioms weight19JoinedNoRectangle
end LeftToSolveOrder10


namespace LeftToSolveOrder10

/-- Six-bit column key, with row zero most significant. -/
def a1ColumnKey (A : Fin 6 → Fin 19 → Bool) (j : Fin 19) : Nat :=
  (if A 0 j then 32 else 0) + (if A 1 j then 16 else 0) +
  (if A 2 j then 8 else 0) + (if A 3 j then 4 else 0) +
  (if A 4 j then 2 else 0) + (if A 5 j then 1 else 0)

/-- An inside relabeling extends to all columns by fixing the outside addresses. -/
def weight19InsidePermutation (e : Equiv.Perm (Fin 19)) :
    Equiv.Perm (Fin 19 ⊕ Fin 92) :=
  Equiv.sumCongr e (Equiv.refl _)

/-- A renamed inside column still has the same incidence in every row. -/
theorem weight19InsideRelabeling
    (I : Fin 111 → Fin 111 → Bool)
    (r1 : Fin 6 ↪ Fin 111) (r2 : Fin 37 ↪ Fin 111) (r3 : Fin 68 ↪ Fin 111)
    (cIn : Fin 19 ↪ Fin 111) (cOut : Fin 92 ↪ Fin 111)
    (e : Equiv.Perm (Fin 19)) (i : Fin 6 ⊕ (Fin 37 ⊕ Fin 68))
    (j : Fin 19 ⊕ Fin 92) :
    weight19JoinedEntry I r1 r2 r3 (e.toEmbedding.trans cIn) cOut i j =
      weight19JoinedEntry I r1 r2 r3 cIn cOut i (weight19InsidePermutation e j) := by
  cases j <;> rfl

/-- Sort the inside columns with ones first at the first differing A1 row.
The inverse permutation recovers the entire original six-block matrix entry by entry. -/
theorem weight19SortA1Columns
    (I : Fin 111 → Fin 111 → Bool)
    (r1 : Fin 6 ↪ Fin 111) (r2 : Fin 37 ↪ Fin 111) (r3 : Fin 68 ↪ Fin 111)
    (cIn : Fin 19 ↪ Fin 111) (cOut : Fin 92 ↪ Fin 111) :
    ∃ e : Equiv.Perm (Fin 19),
      Antitone (a1ColumnKey (fun i j => I (r1 i) ((e.toEmbedding.trans cIn) j))) ∧
      (∀ i j, weight19JoinedEntry I r1 r2 r3 (e.toEmbedding.trans cIn) cOut i
          ((weight19InsidePermutation e).symm j) =
        weight19JoinedEntry I r1 r2 r3 cIn cOut i j) := by
  let f : Fin 19 → Natᵒᵈ := fun j => a1ColumnKey (fun i j => I (r1 i) (cIn j)) j
  let e := Tuple.sort f
  refine ⟨e, ?_, ?_⟩
  · intro i j h
    exact Tuple.monotone_sort f h
  · intro i j
    rw [weight19InsideRelabeling, Equiv.apply_symm_apply]

/-- Any column permutation preserves the number of ones in each row. -/
theorem addressedRowCountUnderPermutation {n : Nat}
    (f : Fin n → Bool) (e : Equiv.Perm (Fin n)) :
    (Finset.univ.filter fun j => f (e j) = true).card =
      (Finset.univ.filter fun j => f j = true).card := by
  apply Finset.card_bij (fun j _ => e j)
  · intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
  · intro i _ j _ h
    exact e.injective h
  · intro j hj
    refine ⟨e.symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply j⟩
    rw [Equiv.apply_symm_apply]
    exact (Finset.mem_filter.mp hj).2

#print axioms weight19InsideRelabeling
#print axioms weight19SortA1Columns
#print axioms addressedRowCountUnderPermutation
end LeftToSolveOrder10


namespace LeftToSolveOrder10

/-- The most significant bit alone determines whether a column key exceeds 31. -/
theorem a1ColumnKeyAbove31 (A : Fin 6 → Fin 19 → Bool) (j : Fin 19) :
    31 < a1ColumnKey A j ↔ A 0 j = true := by
  have bit (b : Bool) (w : Nat) : (if b then w else 0) ≤ w := by
    cases b <;> simp
  have h1 := bit (A 1 j) 16
  have h2 := bit (A 2 j) 8
  have h3 := bit (A 3 j) 4
  have h4 := bit (A 4 j) 2
  have h5 := bit (A 5 j) 1
  unfold a1ColumnKey
  cases h : A 0 j <;> simp only [h, Bool.false_eq_true, if_false, if_true, iff_false, iff_true] <;> omega

/-- A sorted A1 with five ones in its first row has the prefix of exactly five ones. -/
theorem weight19SortedA1FirstFive
    (A : Fin 6 → Fin 19 → Bool)
    (hsort : Antitone (a1ColumnKey A))
    (hrow : (Finset.univ.filter fun j => A 0 j = true).card = 5) (j : Fin 19) :
    A 0 j = true ↔ j.val < 5 := by
  have hcount : (Finset.univ.filter fun j => 31 < a1ColumnKey A j).card = 5 := by
    simpa only [a1ColumnKeyAbove31] using hrow
  have hcut := Tuple.lt_card_gt_iff_apply_gt_of_antitone (j := j) (a := 31) hsort
  rw [hcount] at hcut
  exact (a1ColumnKeyAbove31 A j).symm.trans hcut.symm

/-- An A2 row can hit at most one of the five leading columns of a sorted A1. -/
theorem weight19A2NoTwoInFirstFive
    (I : Fin 111 → Fin 111 → Bool)
    (r1 : Fin 6 ↪ Fin 111) (r2 : Fin 37 ↪ Fin 111) (c : Fin 19 ↪ Fin 111)
    (hSep : ∀ i, r1 0 ≠ r2 i)
    (hMeet : ∀ l m, l ≠ m → ∃! p, I l p = true ∧ I m p = true)
    (hsort : Antitone (a1ColumnKey (fun i j => I (r1 i) (c j))))
    (hrow : (Finset.univ.filter fun j => I (r1 0) (c j) = true).card = 5)
    (i : Fin 37) (j k : Fin 19) (hj : j.val < 5) (hk : k.val < 5) (hjk : j ≠ k) :
    ¬ (I (r2 i) (c j) = true ∧ I (r2 i) (c k) = true) := by
  rintro ⟨hij, hik⟩
  have a := (weight19SortedA1FirstFive (fun i j => I (r1 i) (c j)) hsort hrow j).mpr hj
  have b := (weight19SortedA1FirstFive (fun i j => I (r1 i) (c j)) hsort hrow k).mpr hk
  obtain ⟨p, _, huniq⟩ := hMeet (r1 0) (r2 i) (hSep i)
  exact hjk (c.injective ((huniq (c j) ⟨a, hij⟩).trans (huniq (c k) ⟨b, hik⟩).symm))

#print axioms a1ColumnKeyAbove31
#print axioms weight19SortedA1FirstFive
#print axioms weight19A2NoTwoInFirstFive
end LeftToSolveOrder10


namespace LeftToSolveOrder10

def a2PrefixPoint (j : Fin 5) : Fin 19 := ⟨j.val, by omega⟩

def a2PrefixMask (B : Fin 37 → Fin 5 → Bool) (i : Fin 37) : Finset (Fin 5) :=
  Finset.univ.filter fun j => B i j = true

/-- A row hits at most one prefix column: each column total counts its singleton pattern. -/
theorem a2PrefixPatternCounts
    (B : Fin 37 → Fin 5 → Bool)
    (hNo : ∀ i j k, j ≠ k → ¬ (B i j = true ∧ B i k = true)) :
    (∀ j, (Finset.univ.filter fun i => a2PrefixMask B i = {j}).card =
      (Finset.univ.filter fun i => B i j = true).card) ∧
    (Finset.univ.filter fun i => a2PrefixMask B i = ∅).card +
      (∑ j : Fin 5, (Finset.univ.filter fun i => B i j = true).card) = 37 := by
  classical
  have hle (i : Fin 37) : (a2PrefixMask B i).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro j hj k hk
    by_contra h
    exact hNo i j k h ⟨(Finset.mem_filter.mp hj).2, (Finset.mem_filter.mp hk).2⟩
  have single (i : Fin 37) (j : Fin 5) : a2PrefixMask B i = {j} ↔ B i j = true := by
    constructor
    · intro h
      have hj : j ∈ a2PrefixMask B i := by rw [h]; simp
      exact (Finset.mem_filter.mp hj).2
    · intro hj
      symm
      apply Finset.eq_of_subset_of_card_le
      · intro k hk
        have eq : k = j := by simpa using hk
        subst k
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
      · simpa using hle i
  refine ⟨fun j => ?_, ?_⟩
  · simp only [single]
  · have hsum : (∑ i : Fin 37, (a2PrefixMask B i).card) =
        ∑ j : Fin 5, (Finset.univ.filter fun i => B i j = true).card := by
      simp only [a2PrefixMask, Finset.card_filter]
      exact Finset.sum_comm
    rw [← hsum, Finset.card_filter, ← Finset.sum_add_distrib]
    calc
      _ = ∑ _ : Fin 37, (1 : Nat) := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases h : a2PrefixMask B i = ∅
        · simp [h]
        · have hp : 0 < (a2PrefixMask B i).card :=
            Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h)
          have hone : (a2PrefixMask B i).card = 1 := by have h' := hle i; omega
          simp [h, hone]
      _ = 37 := by simp

/-- Recover the six A2 prefix-level sizes from the addressed A1 column counts. -/
theorem weight19A2PrefixLevelSizes
    (I : Fin 111 → Fin 111 → Bool) (S : Finset (Fin 111))
    (hFive : (fivePointRows I S).card = 6)
    (hThree : (threePointRows I S).card = 37)
    (hD : ∀ p, profileLineDegree I S p 3 + 2 * profileLineDegree I S p 5 =
      if p ∈ S then 9 else 4)
    (r1 : Fin 6 ↪ Fin 111) (r2 : Fin 37 ↪ Fin 111) (c : Fin 19 ↪ Fin 111)
    (hr1 : ∀ i, (S.filter fun p => I (r1 i) p = true).card = 5)
    (hr2 : ∀ i, (S.filter fun p => I (r2 i) p = true).card = 3)
    (hc : ∀ j, c j ∈ S)
    (hSep : ∀ i, r1 0 ≠ r2 i)
    (hMeet : ∀ l m, l ≠ m → ∃! p, I l p = true ∧ I m p = true)
    (hsort : Antitone (a1ColumnKey (fun i j => I (r1 i) (c j))))
    (hrow : (Finset.univ.filter fun j => I (r1 0) (c j) = true).card = 5) :
    let B := fun (i : Fin 37) (j : Fin 5) => I (r2 i) (c (a2PrefixPoint j))
    let k := fun j => (Finset.univ.filter fun i => I (r1 i) (c (a2PrefixPoint j)) = true).card
    (∀ j, (Finset.univ.filter fun i => a2PrefixMask B i = {j}).card = 9 - 2 * k j) ∧
    (Finset.univ.filter fun i => a2PrefixMask B i = ∅).card =
      37 - ∑ j : Fin 5, (9 - 2 * k j) := by
  dsimp only
  let B := fun (i : Fin 37) (j : Fin 5) => I (r2 i) (c (a2PrefixPoint j))
  have hNo (i : Fin 37) (j k : Fin 5) (hjk : j ≠ k) : ¬ (B i j = true ∧ B i k = true) := by
    apply weight19A2NoTwoInFirstFive I r1 r2 c hSep hMeet hsort hrow i
      (a2PrefixPoint j) (a2PrefixPoint k) j.isLt k.isLt
    intro h
    have hv := congrArg (fun x : Fin 19 => x.val) h
    exact hjk (Fin.ext hv)
  have col (j : Fin 5) : (Finset.univ.filter fun i => B i j = true).card =
      9 - 2 * (Finset.univ.filter fun i => I (r1 i) (c (a2PrefixPoint j)) = true).card :=
    (weight19A2ColumnCount I S hFive hThree hD r1 r2 hr1 hr2 c hc (a2PrefixPoint j)).2.1
  obtain ⟨hs, he⟩ := a2PrefixPatternCounts B hNo
  refine ⟨fun j => (hs j).trans (col j), ?_⟩
  have hcSum : (∑ j : Fin 5, (Finset.univ.filter fun i => B i j = true).card) =
      ∑ j : Fin 5, (9 - 2 * (Finset.univ.filter fun i =>
        I (r1 i) (c (a2PrefixPoint j)) = true).card) :=
    Finset.sum_congr rfl fun j _ => col j
  rw [hcSum] at he
  change (Finset.univ.filter fun i => a2PrefixMask B i = ∅).card = _
  omega

#print axioms a2PrefixPatternCounts
#print axioms weight19A2PrefixLevelSizes
end LeftToSolveOrder10


namespace LeftToSolveOrder10

/-- Orders the five single marks before the empty prefix, leftmost mark first. -/
def a2PrefixLevelKey (s : Finset (Fin 5)) : Nat :=
  ∑ j ∈ s, (5 - j.val)

private theorem a2PrefixLevelKey_inj {s t : Finset (Fin 5)}
    (hs : s.card ≤ 1) (ht : t.card ≤ 1)
    (h : a2PrefixLevelKey s = a2PrefixLevelKey t) : s = t := by
  have shape (u : Finset (Fin 5)) (hu : u.card ≤ 1) :
      u = ∅ ∨ ∃ j : Fin 5, u = {j} := by
    have hc : u.card = 0 ∨ u.card = 1 := by omega
    exact hc.imp Finset.card_eq_zero.mp Finset.card_eq_one.mp
  rcases shape s hs with rfl | ⟨i, rfl⟩ <;> rcases shape t ht with rfl | ⟨j, rfl⟩
  · rfl
  · simp [a2PrefixLevelKey] at h
    have hj := j.isLt
    omega
  · simp [a2PrefixLevelKey] at h
    have hi := i.isLt
    omega
  · simp [a2PrefixLevelKey] at h
    have hi := i.isLt
    have hj := j.isLt
    have hv : i.val = j.val := by omega
    rw [Fin.ext hv]

/-- A2 rows with the same prefix occupy a contiguous interval after sorting by level. -/
theorem a2GroupPrefixRows (B : Fin 37 → Fin 5 → Bool)
    (hNo : ∀ i j k, j ≠ k → ¬ (B i j = true ∧ B i k = true)) :
    ∃ e : Equiv.Perm (Fin 37),
      Antitone (fun i => a2PrefixLevelKey (a2PrefixMask B (e i))) ∧
      (∀ i j k : Fin 37, i ≤ j → j ≤ k →
        a2PrefixMask B (e i) = a2PrefixMask B (e k) →
        a2PrefixMask B (e j) = a2PrefixMask B (e i)) := by
  classical
  have hle (i : Fin 37) : (a2PrefixMask B i).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro j hj k hk
    by_contra h
    exact hNo i j k h ⟨(Finset.mem_filter.mp hj).2, (Finset.mem_filter.mp hk).2⟩
  let f : Fin 37 → Natᵒᵈ := fun i => a2PrefixLevelKey (a2PrefixMask B i)
  let e := Tuple.sort f
  have hs : Antitone (fun i => a2PrefixLevelKey (a2PrefixMask B (e i))) :=
    fun _ _ h => Tuple.monotone_sort f h
  refine ⟨e, hs, fun i j k hij hjk h => ?_⟩
  apply a2PrefixLevelKey_inj (hle _) (hle _)
  exact le_antisymm (hs hij) ((congrArg a2PrefixLevelKey h).le.trans (hs hjk))

/-- Extend the middle row permutation to all three line classes. -/
def weight19MiddleRowPermutation (e : Equiv.Perm (Fin 37)) :
    Equiv.Perm (Fin 6 ⊕ (Fin 37 ⊕ Fin 68)) :=
  Equiv.sumCongr (Equiv.refl _) (Equiv.sumCongr e (Equiv.refl _))

/-- A2 and A5 are relabeled together; the first and last row groups stay fixed. -/
theorem weight19MiddleRowRelabeling
    (I : Fin 111 → Fin 111 → Bool)
    (r1 : Fin 6 ↪ Fin 111) (r2 : Fin 37 ↪ Fin 111) (r3 : Fin 68 ↪ Fin 111)
    (cIn : Fin 19 ↪ Fin 111) (cOut : Fin 92 ↪ Fin 111)
    (e : Equiv.Perm (Fin 37)) (i : Fin 6 ⊕ (Fin 37 ⊕ Fin 68))
    (j : Fin 19 ⊕ Fin 92) :
    weight19JoinedEntry I r1 (e.toEmbedding.trans r2) r3 cIn cOut i j =
      weight19JoinedEntry I r1 r2 r3 cIn cOut (weight19MiddleRowPermutation e i) j := by
  rcases i with i | i
  · rfl
  · cases i <;> rfl

/-- Group the addressed A2 rows, preserving the full matrix under the inverse relabeling. -/
theorem weight19A2RowsGrouped
    (I : Fin 111 → Fin 111 → Bool)
    (r1 : Fin 6 ↪ Fin 111) (r2 : Fin 37 ↪ Fin 111) (r3 : Fin 68 ↪ Fin 111)
    (cIn : Fin 19 ↪ Fin 111) (cOut : Fin 92 ↪ Fin 111)
    (hSep : ∀ i, r1 0 ≠ r2 i)
    (hMeet : ∀ l m, l ≠ m → ∃! p, I l p = true ∧ I m p = true)
    (hsort : Antitone (a1ColumnKey (fun i j => I (r1 i) (cIn j))))
    (hrow : (Finset.univ.filter fun j => I (r1 0) (cIn j) = true).card = 5) :
    let B := fun (i : Fin 37) (j : Fin 5) => I (r2 i) (cIn (a2PrefixPoint j))
    ∃ e : Equiv.Perm (Fin 37),
      Antitone (fun i => a2PrefixLevelKey (a2PrefixMask B (e i))) ∧
      (∀ i j k : Fin 37, i ≤ j → j ≤ k →
        a2PrefixMask B (e i) = a2PrefixMask B (e k) →
        a2PrefixMask B (e j) = a2PrefixMask B (e i)) ∧
      (∀ i j, weight19JoinedEntry I r1 (e.toEmbedding.trans r2) r3 cIn cOut
          ((weight19MiddleRowPermutation e).symm i) j =
        weight19JoinedEntry I r1 r2 r3 cIn cOut i j) := by
  dsimp only
  let B := fun (i : Fin 37) (j : Fin 5) => I (r2 i) (cIn (a2PrefixPoint j))
  have hNo (i : Fin 37) (j k : Fin 5) (hjk : j ≠ k) : ¬ (B i j = true ∧ B i k = true) := by
    apply weight19A2NoTwoInFirstFive I r1 r2 cIn hSep hMeet hsort hrow i
      (a2PrefixPoint j) (a2PrefixPoint k) j.isLt k.isLt
    intro h
    have hv := congrArg (fun x : Fin 19 => x.val) h
    exact hjk (Fin.ext hv)
  obtain ⟨e, hs, hg⟩ := a2GroupPrefixRows B hNo
  refine ⟨e, hs, hg, ?_⟩
  intro i j
  rw [weight19MiddleRowRelabeling, Equiv.apply_symm_apply]

#print axioms a2GroupPrefixRows
#print axioms weight19MiddleRowRelabeling
#print axioms weight19A2RowsGrouped
end LeftToSolveOrder10


namespace LeftToSolveOrder10

/-- The suffix keeps the original inside offsets: 5 through 18, zero-based. -/
def a2SuffixPoint (j : Fin 14) : Fin 19 := ⟨5 + j.val, by omega⟩

private theorem addressedSliceCount {m n : Nat} (f : Fin n → Bool)
    (c : Fin m ↪ Fin n) (P : Fin n → Prop) [DecidablePred P]
    (hc : ∀ p, P p ↔ ∃ j, c j = p) :
    (Finset.univ.filter fun j => f (c j) = true).card =
      (Finset.univ.filter fun p => f p = true ∧ P p).card := by
  apply Finset.card_bij (fun j _ => c j)
  · intro j hj
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2, (hc (c j)).mpr ⟨j, rfl⟩⟩
  · intro j _ k _ h
    exact c.injective h
  · intro p hp
    obtain ⟨hf, hP⟩ := (Finset.mem_filter.mp hp).2
    obtain ⟨j, hj⟩ := (hc p).mp hP
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [hj]⟩, hj⟩

/-- The prefix and suffix counts recover the full row total on unchanged addresses. -/
theorem a2SplitRowCount (f : Fin 19 → Bool) :
    (Finset.univ.filter fun j => f (a2PrefixPoint j) = true).card +
      (Finset.univ.filter fun j => f (a2SuffixPoint j) = true).card =
      (Finset.univ.filter fun p => f p = true).card := by
  let pre : Fin 5 ↪ Fin 19 := ⟨a2PrefixPoint, by
    intro j k h
    have hv := congrArg (fun x : Fin 19 => x.val) h
    exact Fin.ext hv⟩
  let suf : Fin 14 ↪ Fin 19 := ⟨a2SuffixPoint, by
    intro j k h
    have hv := congrArg (fun x : Fin 19 => x.val) h
    change 5 + j.val = 5 + k.val at hv
    exact Fin.ext (by omega)⟩
  have hp (p : Fin 19) : p.val < 5 ↔ ∃ j, pre j = p := by
    constructor
    · intro h
      exact ⟨⟨p.val, h⟩, Fin.ext rfl⟩
    · rintro ⟨j, rfl⟩
      exact j.isLt
  have hs (p : Fin 19) : ¬ p.val < 5 ↔ ∃ j, suf j = p := by
    constructor
    · intro h
      have hp := p.isLt
      refine ⟨⟨p.val - 5, by omega⟩, Fin.ext ?_⟩
      change 5 + (p.val - 5) = p.val
      omega
    · rintro ⟨j, rfl⟩
      change ¬ 5 + j.val < 5
      omega
  have hpre := addressedSliceCount f pre (fun p => p.val < 5) hp
  have hsuf := addressedSliceCount f suf (fun p => ¬ p.val < 5) hs
  change (Finset.univ.filter fun j => f (pre j) = true).card +
    (Finset.univ.filter fun j => f (suf j) = true).card = _
  rw [hpre, hsuf]
  simp only [Finset.card_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  by_cases hh : p.val < 5 <;> simp [hh]

/-- A2's remaining fourteen columns must carry two or three marks per row. -/
theorem weight19A2SuffixRowCount
    (B : Fin 37 → Fin 19 → Bool)
    (hRow : ∀ i, (Finset.univ.filter fun p => B i p = true).card = 3)
    (hNo : ∀ (i : Fin 37) (j k : Fin 5), j ≠ k →
      ¬ (B i (a2PrefixPoint j) = true ∧ B i (a2PrefixPoint k) = true))
    (i : Fin 37) :
    (Finset.univ.filter fun j => B i (a2SuffixPoint j) = true).card =
      if a2PrefixMask (fun i j => B i (a2PrefixPoint j)) i = ∅ then 3 else 2 := by
  classical
  let M := a2PrefixMask (fun i j => B i (a2PrefixPoint j)) i
  have hM : M.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro j hj k hk
    by_contra h
    exact hNo i j k h ⟨(Finset.mem_filter.mp hj).2, (Finset.mem_filter.mp hk).2⟩
  have h := a2SplitRowCount (B i)
  rw [hRow] at h
  change M.card + (Finset.univ.filter fun j => B i (a2SuffixPoint j) = true).card = 3 at h
  change _ = if M = ∅ then 3 else 2
  by_cases he : M = ∅
  · simp [he] at h ⊢
    exact h
  · have hp : 0 < M.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr he)
    rw [if_neg he]
    omega

#print axioms a2SplitRowCount
#print axioms weight19A2SuffixRowCount
end LeftToSolveOrder10


namespace LeftToSolveOrder10

/-- Join the five fixed columns and fourteen unknown columns at their original offsets. -/
def a2JoinPrefixSuffix (P : Fin 37 → Fin 5 → Bool) (T : Fin 37 → Fin 14 → Bool)
    (i : Fin 37) (j : Fin 19) : Bool :=
  if h : j.val < 5 then P i ⟨j.val, h⟩
  else T i ⟨j.val - 5, by have hj := j.isLt; omega⟩

theorem a2JoinPrefixEntry (P : Fin 37 → Fin 5 → Bool) (T : Fin 37 → Fin 14 → Bool)
    (i : Fin 37) (j : Fin 5) :
    a2JoinPrefixSuffix P T i (a2PrefixPoint j) = P i j := by
  have hj : (a2PrefixPoint j).val < 5 := j.isLt
  rw [a2JoinPrefixSuffix, dif_pos hj]
  rfl

theorem a2JoinSuffixEntry (P : Fin 37 → Fin 5 → Bool) (T : Fin 37 → Fin 14 → Bool)
    (i : Fin 37) (j : Fin 14) :
    a2JoinPrefixSuffix P T i (a2SuffixPoint j) = T i j := by
  have hj : ¬ (a2SuffixPoint j).val < 5 := by change ¬ 5 + j.val < 5; omega
  rw [a2JoinPrefixSuffix, dif_neg hj]
  congr 1
  apply Fin.ext
  change 5 + j.val - 5 = j.val
  omega

theorem a2JoinExtractedParts (B : Fin 37 → Fin 19 → Bool) :
    a2JoinPrefixSuffix (fun i j => B i (a2PrefixPoint j))
      (fun i j => B i (a2SuffixPoint j)) = B := by
  funext i j
  by_cases h : j.val < 5
  · let p : Fin 5 := ⟨j.val, h⟩
    have hj : a2PrefixPoint p = j := Fin.ext rfl
    rw [← hj, a2JoinPrefixEntry]
  · have hj := j.isLt
    let p : Fin 14 := ⟨j.val - 5, by omega⟩
    have he : a2SuffixPoint p = j := by
      apply Fin.ext
      change 5 + (j.val - 5) = j.val
      omega
    rw [← he, a2JoinSuffixEntry]

def a2ColumnMarks {r n : Nat} (M : Fin r → Fin n → Bool) (j : Fin n) : Nat :=
  (Finset.univ.filter fun i => M i j = true).card

def a2NoCommonPair {r s : Nat} (A : Fin r → Fin 19 → Bool) (B : Fin s → Fin 19 → Bool)
    (different : Fin r → Fin s → Prop) : Prop :=
  ∀ i m, different i m → ∀ j k, j ≠ k →
    ¬ (A i j = true ∧ B m j = true ∧ A i k = true ∧ B m k = true)

/-- Local A2 constraints for the fixed A1; not a completed plane. -/
structure A2FullConstraints (A : Fin 6 → Fin 19 → Bool) (B : Fin 37 → Fin 19 → Bool) : Prop where
  row : ∀ i, (Finset.univ.filter fun j => B i j = true).card = 3
  col : ∀ j, a2ColumnMarks B j = 9 - 2 * a2ColumnMarks A j
  within : a2NoCommonPair B B (· ≠ ·)
  across : a2NoCommonPair A B (fun _ _ => True)

/-- Local constraints on the 518 unknown bits after fixing the five-column prefix. -/
structure A2SuffixConstraints (A : Fin 6 → Fin 19 → Bool)
    (P : Fin 37 → Fin 5 → Bool) (T : Fin 37 → Fin 14 → Bool) : Prop where
  row : ∀ i, (Finset.univ.filter fun j => P i j = true).card +
    (Finset.univ.filter fun j => T i j = true).card = 3
  prefixCol : ∀ j, a2ColumnMarks P j = 9 - 2 * a2ColumnMarks A (a2PrefixPoint j)
  suffixCol : ∀ j, a2ColumnMarks T j = 9 - 2 * a2ColumnMarks A (a2SuffixPoint j)
  within : a2NoCommonPair (a2JoinPrefixSuffix P T) (a2JoinPrefixSuffix P T) (· ≠ ·)
  across : a2NoCommonPair A (a2JoinPrefixSuffix P T) (fun _ _ => True)

theorem a2SuffixConstraints_iff (A : Fin 6 → Fin 19 → Bool)
    (P : Fin 37 → Fin 5 → Bool) (T : Fin 37 → Fin 14 → Bool) :
    A2SuffixConstraints A P T ↔ A2FullConstraints A (a2JoinPrefixSuffix P T) := by
  have hsum (i : Fin 37) := a2SplitRowCount (a2JoinPrefixSuffix P T i)
  simp only [a2JoinPrefixEntry, a2JoinSuffixEntry] at hsum
  constructor
  · intro h
    refine ⟨fun i => (hsum i).symm.trans (h.row i), ?_, h.within, h.across⟩
    intro j
    by_cases hj : j.val < 5
    · let u : Fin 5 := ⟨j.val, hj⟩
      have he : a2PrefixPoint u = j := Fin.ext rfl
      rw [← he]
      simpa only [a2ColumnMarks, a2JoinPrefixEntry] using h.prefixCol u
    · have hlt := j.isLt
      let u : Fin 14 := ⟨j.val - 5, by omega⟩
      have he : a2SuffixPoint u = j := by
        apply Fin.ext
        change 5 + (j.val - 5) = j.val
        omega
      rw [← he]
      simpa only [a2ColumnMarks, a2JoinSuffixEntry] using h.suffixCol u
  · intro h
    refine ⟨fun i => (hsum i).trans (h.row i), ?_, ?_, h.within, h.across⟩
    · intro j
      simpa only [a2ColumnMarks, a2JoinPrefixEntry] using h.col (a2PrefixPoint j)
    · intro j
      simpa only [a2ColumnMarks, a2JoinSuffixEntry] using h.col (a2SuffixPoint j)

theorem weight19A2CompletionIff (A : Fin 6 → Fin 19 → Bool) (P : Fin 37 → Fin 5 → Bool) :
    (∃ T, A2SuffixConstraints A P T) ↔
      ∃ B, (∀ i j, B i (a2PrefixPoint j) = P i j) ∧ A2FullConstraints A B := by
  constructor
  · rintro ⟨T, hT⟩
    exact ⟨a2JoinPrefixSuffix P T, a2JoinPrefixEntry P T, (a2SuffixConstraints_iff A P T).mp hT⟩
  · rintro ⟨B, hP, hB⟩
    let T := fun i j => B i (a2SuffixPoint j)
    have he : P = fun i j => B i (a2PrefixPoint j) := by
      funext i j
      exact (hP i j).symm
    have hr : a2JoinPrefixSuffix P T = B := by rw [he]; exact a2JoinExtractedParts B
    exact ⟨T, (a2SuffixConstraints_iff A P T).mpr (hr.symm ▸ hB)⟩

#print axioms a2JoinPrefixEntry
#print axioms a2JoinSuffixEntry
#print axioms a2JoinExtractedParts
#print axioms a2SuffixConstraints_iff
#print axioms weight19A2CompletionIff
end LeftToSolveOrder10


namespace LeftToSolveOrder10

abbrev A2SuffixVar := Fin 37 × Fin 14

inductive A2ClauseCell where
  | fixed (value : Bool)
  | free (address : A2SuffixVar)

def a2ReadClauseCell (T : Fin 37 → Fin 14 → Bool) : A2ClauseCell → Bool
  | .fixed b => b
  | .free v => T v.1 v.2

/-- The all-marked pattern is forbidden. A fixed zero makes its clause unnecessary. -/
def a2ReduceNegativeClause : List A2ClauseCell → Option (List A2SuffixVar)
  | [] => some []
  | .fixed false :: _ => none
  | .fixed true :: tail => a2ReduceNegativeClause tail
  | .free v :: tail => (a2ReduceNegativeClause tail).map (v :: ·)

/-- A negative clause holds if at least one listed variable is zero.
An omitted clause is true; an empty emitted clause is false. -/
def a2NegativeClauseHolds (T : Fin 37 → Fin 14 → Bool) :
    Option (List A2SuffixVar) → Prop
  | none => True
  | some vars => ∃ v ∈ vars, T v.1 v.2 = false

theorem a2ReduceNegativeClauseCorrect (T : Fin 37 → Fin 14 → Bool)
    (cells : List A2ClauseCell) :
    a2NegativeClauseHolds T (a2ReduceNegativeClause cells) ↔
      ¬ (∀ c ∈ cells, a2ReadClauseCell T c = true) := by
  induction cells with
  | nil => simp [a2ReduceNegativeClause, a2NegativeClauseHolds]
  | cons cell tail ih =>
    cases cell with
    | fixed b =>
      cases b with
      | false => simp [a2ReduceNegativeClause, a2NegativeClauseHolds, a2ReadClauseCell]
      | true => simpa [a2ReduceNegativeClause, a2ReadClauseCell] using ih
    | free v =>
      cases h : a2ReduceNegativeClause tail with
      | none =>
        have hnot := ih.mp (by simp [h, a2NegativeClauseHolds])
        rw [show a2ReduceNegativeClause (.free v :: tail) = none by simp [a2ReduceNegativeClause, h]]
        exact ⟨fun _ hall => hnot (fun c hc => hall c (List.mem_cons_of_mem _ hc)), fun _ => trivial⟩
      | some vs =>
        have hrest : (∃ w ∈ vs, T w.1 w.2 = false) ↔
            ¬ (∀ c ∈ tail, a2ReadClauseCell T c = true) := by
          simpa [h, a2NegativeClauseHolds] using ih
        cases hv : T v.1 v.2 <;>
          simp [a2ReduceNegativeClause, h, a2NegativeClauseHolds, a2ReadClauseCell,
            hv, hrest, List.mem_cons, exists_eq_or_imp]

def a2ClauseCellAt (P : Fin 37 → Fin 5 → Bool) (i : Fin 37) (j : Fin 19) :
    A2ClauseCell :=
  if h : j.val < 5 then .fixed (P i ⟨j.val, h⟩)
  else .free (i, ⟨j.val - 5, by have hj := j.isLt; omega⟩)

theorem a2ClauseCellAtRead (P : Fin 37 → Fin 5 → Bool) (T : Fin 37 → Fin 14 → Bool)
    (i : Fin 37) (j : Fin 19) :
    a2ReadClauseCell T (a2ClauseCellAt P i j) = a2JoinPrefixSuffix P T i j := by
  by_cases hj : j.val < 5 <;> simp [a2ClauseCellAt, a2JoinPrefixSuffix, hj, a2ReadClauseCell]

def a2WithinClause (P : Fin 37 → Fin 5 → Bool) (i m : Fin 37) (j k : Fin 19) :
    Option (List A2SuffixVar) :=
  a2ReduceNegativeClause
    [a2ClauseCellAt P i j, a2ClauseCellAt P m j, a2ClauseCellAt P i k, a2ClauseCellAt P m k]

def a2AcrossClause (A : Fin 6 → Fin 19 → Bool) (P : Fin 37 → Fin 5 → Bool)
    (i : Fin 6) (m : Fin 37) (j k : Fin 19) : Option (List A2SuffixVar) :=
  a2ReduceNegativeClause
    [.fixed (A i j), a2ClauseCellAt P m j, .fixed (A i k), a2ClauseCellAt P m k]

theorem a2WithinClauseCorrect (P : Fin 37 → Fin 5 → Bool) (T : Fin 37 → Fin 14 → Bool) :
    (∀ i m : Fin 37, i ≠ m → ∀ j k : Fin 19, j ≠ k →
      a2NegativeClauseHolds T (a2WithinClause P i m j k)) ↔
    a2NoCommonPair (a2JoinPrefixSuffix P T) (a2JoinPrefixSuffix P T) (· ≠ ·) := by
  have h (i m : Fin 37) (j k : Fin 19) :
      a2NegativeClauseHolds T (a2WithinClause P i m j k) ↔
        ¬ (a2JoinPrefixSuffix P T i j = true ∧ a2JoinPrefixSuffix P T m j = true ∧
           a2JoinPrefixSuffix P T i k = true ∧ a2JoinPrefixSuffix P T m k = true) := by
    rw [a2WithinClause, a2ReduceNegativeClauseCorrect]
    simp [a2ClauseCellAtRead]
  unfold a2NoCommonPair
  exact ⟨fun q i m hm j k hk => (h i m j k).mp (q i m hm j k hk),
    fun q i m hm j k hk => (h i m j k).mpr (q i m hm j k hk)⟩

theorem a2AcrossClauseCorrect (A : Fin 6 → Fin 19 → Bool) (P : Fin 37 → Fin 5 → Bool)
    (T : Fin 37 → Fin 14 → Bool) :
    (∀ (i : Fin 6) (m : Fin 37) (j k : Fin 19), j ≠ k →
      a2NegativeClauseHolds T (a2AcrossClause A P i m j k)) ↔
    a2NoCommonPair A (a2JoinPrefixSuffix P T) (fun _ _ => True) := by
  have h (i : Fin 6) (m : Fin 37) (j k : Fin 19) :
      a2NegativeClauseHolds T (a2AcrossClause A P i m j k) ↔
        ¬ (A i j = true ∧ a2JoinPrefixSuffix P T m j = true ∧
           A i k = true ∧ a2JoinPrefixSuffix P T m k = true) := by
    rw [a2AcrossClause, a2ReduceNegativeClauseCorrect]
    have fixed (b : Bool) : a2ReadClauseCell T (.fixed b) = b := rfl
    simp [fixed, a2ClauseCellAtRead]
  unfold a2NoCommonPair
  exact ⟨fun q i m _ j k hk => (h i m j k).mp (q i m j k hk),
    fun q i m j k hk => (h i m j k).mpr (q i m trivial j k hk)⟩

#print axioms a2ReduceNegativeClauseCorrect
#print axioms a2ClauseCellAtRead
#print axioms a2WithinClauseCorrect
#print axioms a2AcrossClauseCorrect
end LeftToSolveOrder10


namespace LeftToSolveOrder10

def a2CountBits : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + a2CountBits bs

/-- Threshold test with no numerical approximation or auxiliary witness. -/
def a2AtLeastBits : List Bool → Nat → Bool
  | _, 0 => true
  | [], _ + 1 => false
  | true :: bs, k + 1 => a2AtLeastBits bs k
  | false :: bs, k + 1 => a2AtLeastBits bs (k + 1)

def a2ExactlyBits (bs : List Bool) (k : Nat) : Bool :=
  a2AtLeastBits bs k && !(a2AtLeastBits bs (k + 1))

theorem a2AtLeastBitsCorrect (bs : List Bool) (k : Nat) :
    a2AtLeastBits bs k = true ↔ k ≤ a2CountBits bs := by
  induction bs generalizing k with
  | nil => cases k <;> simp [a2AtLeastBits, a2CountBits]
  | cons b bs ih =>
    cases k with
    | zero => simp [a2AtLeastBits]
    | succ k =>
      cases b <;> simp [a2AtLeastBits, a2CountBits, ih, Nat.add_comm]

theorem a2ExactlyBitsCorrect (bs : List Bool) (k : Nat) :
    a2ExactlyBits bs k = true ↔ a2CountBits bs = k := by
  have hn : (!(a2AtLeastBits bs (k + 1))) = true ↔ ¬ k + 1 ≤ a2CountBits bs := by
    rw [← a2AtLeastBitsCorrect]
    cases a2AtLeastBits bs (k + 1) <;> simp
  simp only [a2ExactlyBits, Bool.and_eq_true, a2AtLeastBitsCorrect, hn]
  omega

private theorem a2CountBitsAppend (a b : List Bool) :
    a2CountBits (a ++ b) = a2CountBits a + a2CountBits b := by
  induction a with
  | nil => simp [a2CountBits]
  | cons x xs ih => simp [a2CountBits, ih, Nat.add_assoc]

private theorem a2ListFinsetCount {X : Type*} [DecidableEq X] (f : X → Bool)
    (xs : List X) (hxs : xs.Nodup) :
    a2CountBits (xs.map f) = (xs.toFinset.filter fun x => f x = true).card := by
  induction xs with
  | nil => simp [a2CountBits]
  | cons x xs ih =>
    obtain ⟨hx, htail⟩ := List.nodup_cons.mp hxs
    have hnot : x ∉ xs.toFinset.filter fun x => f x = true := by
      intro h
      exact hx (by simpa using (Finset.mem_filter.mp h).1)
    cases hf : f x <;> simp [a2CountBits, Finset.filter_insert, hf, hnot, ih htail, Nat.add_comm]

def a2Bits {n : Nat} (f : Fin n → Bool) : List Bool := (List.finRange n).map f

theorem a2AddressedBitsCount {n : Nat} (f : Fin n → Bool) :
    a2CountBits (a2Bits f) = (Finset.univ.filter fun j => f j = true).card := by
  have h : (List.finRange n).toFinset = (Finset.univ : Finset (Fin n)) := by
    ext j
    simp
  simpa only [a2Bits, h] using a2ListFinsetCount f (List.finRange n) (List.nodup_finRange n)

def a2RowTotalCheck (P : Fin 37 → Fin 5 → Bool) (T : Fin 37 → Fin 14 → Bool)
    (i : Fin 37) : Bool := a2ExactlyBits (a2Bits (P i) ++ a2Bits (T i)) 3

theorem a2RowTotalCheckCorrect
    (P : Fin 37 → Fin 5 → Bool) (T : Fin 37 → Fin 14 → Bool) (i : Fin 37) :
    a2RowTotalCheck P T i = true ↔
      (Finset.univ.filter fun j => P i j = true).card +
      (Finset.univ.filter fun j => T i j = true).card = 3 := by
  rw [a2RowTotalCheck, a2ExactlyBitsCorrect, a2CountBitsAppend,
    a2AddressedBitsCount, a2AddressedBitsCount]

def a2ColumnTotalCheck {n : Nat} (M : Fin 37 → Fin n → Bool) (j : Fin n) (k : Nat) : Bool :=
  a2ExactlyBits (a2Bits fun i => M i j) k

theorem a2ColumnTotalCheckCorrect {n : Nat}
    (M : Fin 37 → Fin n → Bool) (j : Fin n) (k : Nat) :
    a2ColumnTotalCheck M j k = true ↔ a2ColumnMarks M j = k := by
  rw [a2ColumnTotalCheck, a2ExactlyBitsCorrect, a2AddressedBitsCount, a2ColumnMarks]

/-- Boolean counts plus the verified negative clauses enforce the local completion. -/
theorem a2BooleanChecksIffSuffixConstraints (A : Fin 6 → Fin 19 → Bool)
    (P : Fin 37 → Fin 5 → Bool) (T : Fin 37 → Fin 14 → Bool) :
    ((∀ i, a2RowTotalCheck P T i = true) ∧
     (∀ j, a2ColumnTotalCheck P j (9 - 2 * a2ColumnMarks A (a2PrefixPoint j)) = true) ∧
     (∀ j, a2ColumnTotalCheck T j (9 - 2 * a2ColumnMarks A (a2SuffixPoint j)) = true) ∧
     (∀ i m : Fin 37, i ≠ m → ∀ j k : Fin 19, j ≠ k →
       a2NegativeClauseHolds T (a2WithinClause P i m j k)) ∧
     (∀ (i : Fin 6) (m : Fin 37) (j k : Fin 19), j ≠ k →
       a2NegativeClauseHolds T (a2AcrossClause A P i m j k))) ↔ A2SuffixConstraints A P T := by
  constructor
  · rintro ⟨hr, hp, ht, hw, ha⟩
    exact ⟨fun i => (a2RowTotalCheckCorrect P T i).mp (hr i),
      fun j => (a2ColumnTotalCheckCorrect P j _).mp (hp j),
      fun j => (a2ColumnTotalCheckCorrect T j _).mp (ht j),
      (a2WithinClauseCorrect P T).mp hw, (a2AcrossClauseCorrect A P T).mp ha⟩
  · intro h
    exact ⟨fun i => (a2RowTotalCheckCorrect P T i).mpr (h.row i),
      fun j => (a2ColumnTotalCheckCorrect P j _).mpr (h.prefixCol j),
      fun j => (a2ColumnTotalCheckCorrect T j _).mpr (h.suffixCol j),
      (a2WithinClauseCorrect P T).mpr h.within, (a2AcrossClauseCorrect A P T).mpr h.across⟩

#print axioms a2AtLeastBitsCorrect
#print axioms a2ExactlyBitsCorrect
#print axioms a2AddressedBitsCount
#print axioms a2RowTotalCheckCorrect
#print axioms a2ColumnTotalCheckCorrect
#print axioms a2BooleanChecksIffSuffixConstraints
end LeftToSolveOrder10


namespace LeftToSolveOrder10

/-- Four SAT clauses for o = if b then l else r. -/
def a2CounterMuxClauses (b l r o : Bool) : Bool :=
  (!b || !l || o) && (!b || l || !o) &&
  (b || !r || o) && (b || r || !o)

theorem a2CounterMuxClausesCorrect (b l r o : Bool) :
    a2CounterMuxClauses b l r o = true ↔ o = (if b then l else r) := by
  cases b <;> cases l <;> cases r <;> cases o <;> decide

/-- Finite gate conditions for one counter. Only rows 0 through bs.length and
thresholds 0 through cap are read from the wire assignment. -/
def a2CounterGridClauses : List Bool → Nat → (Nat → Nat → Bool) → Prop
  | [], cap, wire =>
      wire 0 0 = true ∧ ∀ q < cap, wire 0 (q + 1) = false
  | b :: bs, cap, wire =>
      wire 0 0 = true ∧
      (∀ q < cap, a2CounterMuxClauses b (wire 1 q) (wire 1 (q + 1)) (wire 0 (q + 1)) = true) ∧
      a2CounterGridClauses bs cap (fun i q => wire (i + 1) q)

theorem a2CounterGridHeadCorrect (bs : List Bool) (cap : Nat) (wire : Nat → Nat → Bool)
    (h : a2CounterGridClauses bs cap wire) (q : Nat) (hq : q ≤ cap) :
    wire 0 q = a2AtLeastBits bs q := by
  induction bs generalizing wire q with
  | nil =>
    change wire 0 0 = true ∧ (∀ k < cap, wire 0 (k + 1) = false) at h
    cases q with
    | zero => exact h.1
    | succ k => exact h.2 k (by omega)
  | cons b bs ih =>
    change wire 0 0 = true ∧
      (∀ k < cap, a2CounterMuxClauses b (wire 1 k) (wire 1 (k + 1)) (wire 0 (k + 1)) = true) ∧
      a2CounterGridClauses bs cap (fun i k => wire (i + 1) k) at h
    cases q with
    | zero => exact h.1
    | succ k =>
      have hg := (a2CounterMuxClausesCorrect _ _ _ _).mp (h.2.1 k (by omega))
      have hl := ih (fun i q => wire (i + 1) q) h.2.2 k (by omega)
      have hr := ih (fun i q => wire (i + 1) q) h.2.2 (k + 1) hq
      change wire 1 k = a2AtLeastBits bs k at hl
      change wire 1 (k + 1) = a2AtLeastBits bs (k + 1) at hr
      rw [hg, hl, hr]
      cases b <;> rfl

theorem a2CounterGridHasCanonicalWires (bs : List Bool) (cap : Nat) :
    a2CounterGridClauses bs cap (fun i q => a2AtLeastBits (bs.drop i) q) := by
  induction bs with
  | nil =>
    change true = true ∧ (∀ q < cap, false = false)
    exact ⟨rfl, fun _ _ => rfl⟩
  | cons b bs ih =>
    unfold a2CounterGridClauses
    refine ⟨rfl, fun q _ => ?_, ?_⟩
    · apply (a2CounterMuxClausesCorrect _ _ _ _).mpr
      cases b <;> rfl
    · simpa using ih

/-- Boundary unit clauses assert threshold k and reject threshold k+1. -/
def a2ExactCounterClauses (bs : List Bool) (k : Nat) (wire : Nat → Nat → Bool) : Prop :=
  a2CounterGridClauses bs (k + 1) wire ∧ wire 0 k = true ∧ wire 0 (k + 1) = false

theorem a2ExactCounterSATIff (bs : List Bool) (k : Nat) :
    (∃ wire, a2ExactCounterClauses bs k wire) ↔ a2CountBits bs = k := by
  constructor
  · rintro ⟨wire, h, hk, hk1⟩
    have hyes := a2CounterGridHeadCorrect bs (k + 1) wire h k (by omega)
    have hno := a2CounterGridHeadCorrect bs (k + 1) wire h (k + 1) (by omega)
    have hc : a2ExactlyBits bs k = true := by
      unfold a2ExactlyBits
      rw [← hyes, ← hno, hk, hk1]
      rfl
    exact (a2ExactlyBitsCorrect bs k).mp hc
  · intro h
    have hc := (a2ExactlyBitsCorrect bs k).mpr h
    have hbit : a2AtLeastBits bs k = true ∧ a2AtLeastBits bs (k + 1) = false := by
      simpa [a2ExactlyBits] using hc
    exact ⟨fun i q => a2AtLeastBits (bs.drop i) q,
      a2CounterGridHasCanonicalWires bs (k + 1), hbit.1, hbit.2⟩

theorem a2RowCounterSATIff
    (P : Fin 37 → Fin 5 → Bool) (T : Fin 37 → Fin 14 → Bool) (i : Fin 37) :
    (∃ wire, a2ExactCounterClauses (a2Bits (P i) ++ a2Bits (T i)) 3 wire) ↔
      (Finset.univ.filter fun j => P i j = true).card +
        (Finset.univ.filter fun j => T i j = true).card = 3 := by
  rw [a2ExactCounterSATIff, a2CountBitsAppend, a2AddressedBitsCount, a2AddressedBitsCount]

theorem a2ColumnCounterSATIff {n : Nat}
    (M : Fin 37 → Fin n → Bool) (j : Fin n) (k : Nat) :
    (∃ wire, a2ExactCounterClauses (a2Bits fun i => M i j) k wire) ↔
      a2ColumnMarks M j = k := by
  rw [a2ExactCounterSATIff, a2AddressedBitsCount, a2ColumnMarks]

#print axioms a2CounterMuxClausesCorrect
#print axioms a2CounterGridHeadCorrect
#print axioms a2CounterGridHasCanonicalWires
#print axioms a2ExactCounterSATIff
#print axioms a2RowCounterSATIff
#print axioms a2ColumnCounterSATIff
end LeftToSolveOrder10


namespace LeftToSolveOrder10

/-- Separate original bits, row counters, and column counters by address type. -/
inductive A2SatAddr where
  | input (row : Fin 37) (col : Fin 14)
  | rowCount (row : Fin 37) (position : Fin 20) (threshold : Fin 5)
  | colCount (col : Fin 19) (position : Fin 38) (threshold : Fin 11)

def a2SatNumber : A2SatAddr → Nat
  | .input i j => 1 + 14 * i.val + j.val
  | .rowCount i p q => 519 + 100 * i.val + 5 * p.val + q.val
  | .colCount j p q => 4219 + 418 * j.val + 11 * p.val + q.val

def a2SatDecode (n : Nat) : Option A2SatAddr :=
  if n = 0 then none
  else if h : n ≤ 518 then
    some (.input ⟨(n - 1) / 14, by omega⟩ ⟨(n - 1) % 14, by omega⟩)
  else if h : n ≤ 4218 then
    some (.rowCount ⟨(n - 519) / 100, by omega⟩
      ⟨((n - 519) % 100) / 5, by omega⟩ ⟨(n - 519) % 5, by omega⟩)
  else if h : n ≤ 12160 then
    some (.colCount ⟨(n - 4219) / 418, by omega⟩
      ⟨((n - 4219) % 418) / 11, by omega⟩ ⟨(n - 4219) % 11, by omega⟩)
  else none

theorem a2SatNumberBounds (a : A2SatAddr) : 1 ≤ a2SatNumber a ∧ a2SatNumber a ≤ 12160 := by
  cases a with
  | input i j =>
    have hi := i.isLt
    have hj := j.isLt
    simp only [a2SatNumber]
    omega
  | rowCount i p q =>
    have hi := i.isLt
    have hp := p.isLt
    have hq := q.isLt
    simp only [a2SatNumber]
    omega
  | colCount j p q =>
    have hj := j.isLt
    have hp := p.isLt
    have hq := q.isLt
    simp only [a2SatNumber]
    omega

set_option maxRecDepth 8000 in
theorem a2SatDecodeNumber (a : A2SatAddr) : a2SatDecode (a2SatNumber a) = some a := by
  cases a with
  | input i j =>
    have hi := i.isLt
    have hj := j.isLt
    let n : Nat := 1 + 14 * i.val + j.val
    have hn : n ≠ 0 := by dsimp [n]; omega
    have h1 : n ≤ 518 := by dsimp [n]; omega
    change a2SatDecode n = some (.input i j)
    rw [a2SatDecode, if_neg hn, dif_pos h1]
    have hI (h : (n - 1) / 14 < 37) : (⟨(n - 1) / 14, h⟩ : Fin 37) = i := by
      apply Fin.ext
      change (n - 1) / 14 = i.val
      dsimp [n]
      omega
    have hJ (h : (n - 1) % 14 < 14) : (⟨(n - 1) % 14, h⟩ : Fin 14) = j := by
      apply Fin.ext
      change (n - 1) % 14 = j.val
      dsimp [n]
      omega
    rw [hI, hJ]
  | rowCount i p q =>
    have hi := i.isLt
    have hp := p.isLt
    have hq := q.isLt
    let n := 519 + 100 * i.val + 5 * p.val + q.val
    have hn : n ≠ 0 := by dsimp [n]; omega
    have h1 : ¬ n ≤ 518 := by dsimp [n]; omega
    have h2 : n ≤ 4218 := by dsimp [n]; omega
    change a2SatDecode n = some (.rowCount i p q)
    rw [a2SatDecode, if_neg hn, dif_neg h1, dif_pos h2]
    have hI (h : (n - 519) / 100 < 37) : (⟨(n - 519) / 100, h⟩ : Fin 37) = i := by
      apply Fin.ext
      change (n - 519) / 100 = i.val
      dsimp [n]
      omega
    have hP (h : ((n - 519) % 100) / 5 < 20) :
        (⟨((n - 519) % 100) / 5, h⟩ : Fin 20) = p := by
      apply Fin.ext
      change ((n - 519) % 100) / 5 = p.val
      dsimp [n]
      omega
    have hQ (h : (n - 519) % 5 < 5) : (⟨(n - 519) % 5, h⟩ : Fin 5) = q := by
      apply Fin.ext
      change (n - 519) % 5 = q.val
      dsimp [n]
      omega
    rw [hI, hP, hQ]
  | colCount j p q =>
    have hj := j.isLt
    have hp := p.isLt
    have hq := q.isLt
    let n := 4219 + 418 * j.val + 11 * p.val + q.val
    have hn : n ≠ 0 := by dsimp [n]; omega
    have h1 : ¬ n ≤ 518 := by dsimp [n]; omega
    have h2 : ¬ n ≤ 4218 := by dsimp [n]; omega
    have h3 : n ≤ 12160 := by dsimp [n]; omega
    change a2SatDecode n = some (.colCount j p q)
    rw [a2SatDecode, if_neg hn, dif_neg h1, dif_neg h2, dif_pos h3]
    have hJ (h : (n - 4219) / 418 < 19) : (⟨(n - 4219) / 418, h⟩ : Fin 19) = j := by
      apply Fin.ext
      change (n - 4219) / 418 = j.val
      dsimp [n]
      omega
    have hP (h : ((n - 4219) % 418) / 11 < 38) :
        (⟨((n - 4219) % 418) / 11, h⟩ : Fin 38) = p := by
      apply Fin.ext
      change ((n - 4219) % 418) / 11 = p.val
      dsimp [n]
      omega
    have hQ (h : (n - 4219) % 11 < 11) : (⟨(n - 4219) % 11, h⟩ : Fin 11) = q := by
      apply Fin.ext
      change (n - 4219) % 11 = q.val
      dsimp [n]
      omega
    rw [hJ, hP, hQ]

theorem a2SatNumberInjective : Function.Injective a2SatNumber := by
  intro a b h
  exact Option.some.inj ((a2SatDecodeNumber a).symm.trans
    ((congrArg a2SatDecode h).trans (a2SatDecodeNumber b)))

theorem a2SatNumberDecode (n : Nat) (h0 : 1 ≤ n) (hmax : n ≤ 12160) :
    (a2SatDecode n).map a2SatNumber = some n := by
  have hn : n ≠ 0 := by omega
  by_cases h1 : n ≤ 518
  · simp only [a2SatDecode, if_neg hn, dif_pos h1, if_pos h1,
      Option.map_some, a2SatNumber, Option.some.injEq]
    omega
  · by_cases h2 : n ≤ 4218
    · simp only [a2SatDecode, if_neg hn, dif_neg h1, if_neg h1, dif_pos h2, if_pos h2,
        Option.map_some, a2SatNumber, Option.some.injEq]
      omega
    · simp only [a2SatDecode, if_neg hn, dif_neg h1, if_neg h1, dif_neg h2, if_neg h2,
        dif_pos hmax, if_pos hmax, Option.map_some, a2SatNumber, Option.some.injEq]
      omega

/-- Row totals use 19 inputs and target three; a column uses 37 inputs and a target at most nine. -/
theorem a2CounterNumberingFits (A : Fin 6 → Fin 19 → Bool) (j : Fin 19) :
    9 - 2 * a2ColumnMarks A j + 1 < 11 := by omega

#print axioms a2SatNumberBounds
#print axioms a2SatDecodeNumber
#print axioms a2SatNumberInjective
#print axioms a2SatNumberDecode
#print axioms a2CounterNumberingFits
end LeftToSolveOrder10


namespace LeftToSolveOrder10

/-- DIMACS uses the sign as polarity and the magnitude as the reversible address. -/
def a2SignedLiteral (positive : Bool) (a : A2SatAddr) : Int :=
  if positive then Int.ofNat (a2SatNumber a) else -(Int.ofNat (a2SatNumber a))

def a2ReadSignedLiteral (v : Int) : Option (Bool × A2SatAddr) :=
  (a2SatDecode v.natAbs).map fun addr => (decide (0 < v), addr)

theorem a2SignedLiteralRoundTrip (positive : Bool) (a : A2SatAddr) :
    a2ReadSignedLiteral (a2SignedLiteral positive a) = some (positive, a) := by
  have h := (a2SatNumberBounds a).1
  cases positive
  · simp [a2ReadSignedLiteral, a2SignedLiteral, a2SatDecodeNumber] <;> omega
  · simp [a2ReadSignedLiteral, a2SignedLiteral, a2SatDecodeNumber] <;> omega

#print axioms a2SignedLiteralRoundTrip
end LeftToSolveOrder10

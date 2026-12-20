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

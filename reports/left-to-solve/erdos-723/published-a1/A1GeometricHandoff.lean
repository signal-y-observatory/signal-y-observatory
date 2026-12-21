import Lean.Elab.Tactic.Omega

import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic.Ring


open scoped BigOperators

namespace LeftToSolveOrder10.A1Normalization

private theorem weightedSwapIncrease {n : Nat} (w f : Fin n → Int) (i j : Fin n)
    (hne : i ≠ j) (hw : w j < w i) (hf : f i < f j) :
    (∑ a, w a * f a) < ∑ a, w a * f (Equiv.swap i j a) := by
  classical
  let delta : Fin n → Int := fun a => w a * f (Equiv.swap i j a) - w a * f a
  have hsmall : (∑ a ∈ ({i,j} : Finset (Fin n)), delta a) = ∑ a, delta a := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro a _ hnot
    have hi : a ≠ i := fun h => hnot (by simp [h])
    have hj : a ≠ j := fun h => hnot (by simp [h])
    simp [delta, Equiv.swap_apply_of_ne_of_ne hi hj]
  have hd : (∑ a, delta a) = (w i - w j) * (f j - f i) := by
    rw [← hsmall]
    simp [delta, hne]
    ring
  have hpos : 0 < (w i - w j) * (f j - f i) := mul_pos (sub_pos.mpr hw) (sub_pos.mpr hf)
  rw [← hd] at hpos
  simp only [delta, Finset.sum_sub_distrib] at hpos
  exact sub_pos.mp hpos

def binaryWeight {n : Nat} (i : Fin n) : Int := 2 ^ (n - 1 - i.val)

theorem binaryWeight_strictAnti (n : Nat) : StrictAnti (binaryWeight : Fin n → Int) := by
  intro i j h
  have hi := i.isLt
  have hj := j.isLt
  have hij : i.val < j.val := h
  have he : n - 1 - j.val < n - 1 - i.val := by omega
  exact pow_lt_pow_right₀ (by decide : (1 : Int) < 2) he

def bit (b : Bool) : Int := if b then 1 else 0

def rowKey {r c : Nat} (M : Fin r → Fin c → Bool) (i : Fin r) : Int :=
  ∑ j, binaryWeight j * bit (M i j)

def colKey {r c : Nat} (M : Fin r → Fin c → Bool) (j : Fin c) : Int :=
  ∑ i, binaryWeight i * bit (M i j)

private def score {r c : Nat} (M : Fin r → Fin c → Bool) : Int :=
  ∑ i, binaryWeight i * rowKey M i

private theorem scoreByColumns {r c : Nat} (M : Fin r → Fin c → Bool) :
    score M = ∑ j, binaryWeight j * colKey M j := by
  unfold score rowKey colKey
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- A single maximization sorts both row and column keys, preserving every incidence. -/
theorem simultaneousKeySorting {r c : Nat} (A : Fin r → Fin c → Bool) :
    ∃ e : Equiv.Perm (Fin r), ∃ f : Equiv.Perm (Fin c),
      Antitone (rowKey (fun i j => A (e i) (f j))) ∧
      Antitone (colKey (fun i j => A (e i) (f j))) := by
  classical
  let ofPerm (p : Equiv.Perm (Fin r) × Equiv.Perm (Fin c)) := fun i j => A (p.1 i) (p.2 j)
  obtain ⟨⟨e, f⟩, _, hmax⟩ :=
    Finset.exists_max_image (Finset.univ : Finset (Equiv.Perm (Fin r) × Equiv.Perm (Fin c)))
      (fun p => score (ofPerm p)) Finset.univ_nonempty
  let M := ofPerm (e,f)
  change ∀ p ∈ Finset.univ, score (ofPerm p) ≤ score M at hmax
  refine ⟨e, f, ?_, ?_⟩
  · change Antitone (rowKey M)
    intro i j hij
    by_contra hbad
    have hf : rowKey M i < rowKey M j := lt_of_not_ge hbad
    have ht : i < j := lt_of_le_of_ne hij (fun h => by subst j; exact (lt_irrefl _ hf))
    have hs := weightedSwapIncrease binaryWeight (rowKey M) i j (ne_of_lt ht)
      (binaryWeight_strictAnti r ht) hf
    have hb := hmax ((Equiv.swap i j).trans e,f) (Finset.mem_univ _)
    change (∑ x, binaryWeight x * rowKey M (Equiv.swap i j x)) ≤ score M at hb
    exact (not_lt_of_ge hb) hs
  · change Antitone (colKey M)
    intro i j hij
    by_contra hbad
    have hf : colKey M i < colKey M j := lt_of_not_ge hbad
    have ht : i < j := lt_of_le_of_ne hij (fun h => by subst j; exact (lt_irrefl _ hf))
    have hs := weightedSwapIncrease binaryWeight (colKey M) i j (ne_of_lt ht)
      (binaryWeight_strictAnti c ht) hf
    have hb := hmax (e,(Equiv.swap i j).trans f) (Finset.mem_univ _)
    rw [scoreByColumns, scoreByColumns] at hb
    change (∑ x, binaryWeight x * colKey M (Equiv.swap i j x)) ≤
      ∑ x, binaryWeight x * colKey M x at hb
    exact (not_lt_of_ge hb) hs

def tupleKey {n : Nat} (f : Fin n → Bool) : Int :=
  ∑ j, binaryWeight j * bit (f j)

theorem tupleKeyHead {n : Nat} (f : Fin (n+1) → Bool) :
    tupleKey f = (2 : Int)^n * bit (f 0) + tupleKey (fun i : Fin n => f i.succ) := by
  unfold tupleKey
  rw [Fin.sum_univ_succ]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have h : binaryWeight i.succ = binaryWeight i := by
    unfold binaryWeight
    congr 1
    change n + 1 - 1 - (i.val + 1) = n - 1 - i.val
    omega
  rw [h]

theorem tupleKeyBounds {n : Nat} (f : Fin n → Bool) :
    0 ≤ tupleKey f ∧ tupleKey f < (2 : Int)^n := by
  induction n with
  | zero => simp [tupleKey]
  | succ n ih =>
    rw [tupleKeyHead, pow_succ]
    have hh := ih (fun i : Fin n => f i.succ)
    have hp : 0 < (2 : Int)^n := pow_pos (by decide) _
    cases h : f 0 <;> simp only [bit, h, Bool.false_eq_true, if_false, if_true, mul_zero, mul_one, zero_add] <;> omega

/-- If the more significant bits agree, a smaller bit cannot precede a larger one. -/
theorem keyOrderImpliesPrefixOrder {n : Nat} (a b : Fin n → Bool)
    (hkey : tupleKey b ≤ tupleKey a) (j : Fin n)
    (hprefix : ∀ i : Fin n, i < j → a i = b i) :
    b j = true → a j = true := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    rw [tupleKeyHead, tupleKeyHead] at hkey
    refine Fin.cases (motive := fun j => (∀ i : Fin (n+1), i < j → a i = b i) →
      b j = true → a j = true) ?_ (fun j => ?_) j hprefix
    · intro _ hb
      have ha := tupleKeyBounds (fun i : Fin n => a i.succ)
      have hc := tupleKeyBounds (fun i : Fin n => b i.succ)
      cases ha0 : a 0
      · simp [bit, hb, ha0] at hkey
        omega
      · rfl
    · intro hp hb
      have hzero : (0 : Fin (n+1)) < j.succ := Fin.succ_pos j
      have hz := hp 0 hzero
      rw [hz] at hkey
      have ht : tupleKey (fun i : Fin n => b i.succ) ≤ tupleKey (fun i : Fin n => a i.succ) := by omega
      exact ih (fun i : Fin n => a i.succ) (fun i : Fin n => b i.succ) ht j
        (fun i hi => hp i.succ (Fin.succ_lt_succ_iff.mpr hi)) hb

/-- The same row and column permutations establish both archived lexical assumptions. -/
theorem a1DoubleLexRelabel (A : Fin 6 → Fin 19 → Bool) :
    ∃ e : Equiv.Perm (Fin 6), ∃ f : Equiv.Perm (Fin 19),
      let M := fun i j => A (e i) (f j)
      (∀ i m, i ≤ m → ∀ j, (∀ k, k < j → M i k = M m k) → M m j = true → M i j = true) ∧
      (∀ j k, j ≤ k → ∀ i, (∀ m, m < i → M m j = M m k) → M i k = true → M i j = true) := by
  obtain ⟨e,f,hr,hc⟩ := simultaneousKeySorting A
  exact ⟨e,f,fun i m h j hp => keyOrderImpliesPrefixOrder _ _ (hr h) j hp,
    fun j k h i hp => keyOrderImpliesPrefixOrder _ _ (hc h) i hp⟩

#print axioms tupleKeyBounds
#print axioms keyOrderImpliesPrefixOrder
#print axioms a1DoubleLexRelabel

#print axioms simultaneousKeySorting
end LeftToSolveOrder10.A1Normalization




namespace LeftToSolveOrder10.A1ArchiveGates

/-- The four implications in the archived fixed-count recurrence. -/
def counterGate (x lower same current : Bool) : Bool :=
  (!same || current) && (!x || !lower || current) &&
  (!current || same || x) && (!current || same || lower)

theorem counterGateThreshold (x : Bool) (count k : Nat) (hk : 0 < k) :
    counterGate x (decide (k-1 ≤ count)) (decide (k ≤ count))
      (decide (k ≤ count + if x then 1 else 0)) = true := by
  cases x <;> simp [counterGate] <;> omega

def prefixCount (b : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => prefixCount b n + if b n then 1 else 0

def countBit (b : Nat → Bool) (n k : Nat) : Bool := decide (k ≤ prefixCount b n)

theorem countBitGate (b : Nat → Bool) (n k : Nat) (hk : 0 < k) :
    counterGate (b n) (countBit b n (k-1)) (countBit b n k) (countBit b (n+1) k) = true :=
  counterGateThreshold (b n) (prefixCount b n) k hk

theorem countBitBoundary (b : Nat → Bool) (n : Nat) (hh : prefixCount b n = 5) :
    (∀ i, countBit b i 0 = true) ∧ (∀ k, 0 < k → countBit b 0 k = false) ∧
      countBit b n 5 = true ∧ countBit b n 6 = false := by
  simp [countBit, prefixCount, hh]
  intro k hk
  omega

/-- A lex gate is active only when all earlier bits were equal. -/
def lexGate (left right prev next : Bool) : Bool :=
  (!prev || !right || left) && (!prev || !right || next) && (!prev || left || next)

theorem lexGateEqualPrefix (left right prev : Bool)
    (h : prev = true → right = true → left = true) :
    lexGate left right prev (prev && (left == right)) = true := by
  cases left <;> cases right <;> cases prev <;> simp_all [lexGate]

def equalPrefix (a b : Nat → Bool) : Nat → Bool
  | 0 => true
  | j+1 => equalPrefix a b j && (a j == b j)

theorem equalPrefixLexGate (a b : Nat → Bool) (j : Nat)
    (h : equalPrefix a b j = true → b j = true → a j = true) :
    lexGate (a j) (b j) (equalPrefix a b j) (equalPrefix a b (j+1)) = true :=
  lexGateEqualPrefix (a j) (b j) (equalPrefix a b j) h

#print axioms counterGateThreshold
#print axioms countBitGate
#print axioms countBitBoundary
#print axioms equalPrefixLexGate
end LeftToSolveOrder10.A1ArchiveGates


namespace LeftToSolveOrder10.A1ArchiveHandoff
open scoped BigOperators
open A1Normalization A1ArchiveGates

def NoRectangle (M : Fin 6 → Fin 19 → Bool) : Prop :=
  ∀ i k, i ≠ k → ∀ j l, j ≠ l →
    ¬ (M i j = true ∧ M i l = true ∧ M k j = true ∧ M k l = true)

def indexedBit {n : Nat} (b : Fin n → Bool) (j : Nat) : Bool :=
  if h : j < n then b ⟨j,h⟩ else false

private theorem prefixCountSum (b : Nat → Bool) (n : Nat) :
    prefixCount b n = ∑ j : Fin n, (if b j.val then 1 else 0) := by
  induction n with
  | zero => simp [prefixCount]
  | succ n ih => rw [prefixCount, ih, Fin.sum_univ_castSucc]; rfl

private theorem equalPrefixAt {a b : Nat → Bool} {j k : Nat}
    (h : equalPrefix a b j = true) (hk : k < j) : a k = b k := by
  induction j with
  | zero => omega
  | succ j ih =>
    have ht : equalPrefix a b j = true ∧ a j = b j := by
      simpa [equalPrefix] using h
    by_cases he : k = j
    · simpa [he] using ht.2
    · exact ih ht.1 (by omega)

/-- Conditions of the four matched archive clause families, at their symbolic addresses. -/
structure ArchivedClauseWitness (M : Fin 6 → Fin 19 → Bool) where
  count : Fin 6 → Nat → Nat → Bool
  rowLex : Fin 5 → Nat → Bool
  colLex : Fin 18 → Nat → Bool
  rectangles : NoRectangle M
  zeroCount : ∀ i n, count i n 0 = true
  emptyCount : ∀ i k, 0 < k → count i 0 k = false
  endCount : ∀ i, count i 19 5 = true ∧ count i 19 6 = false
  countStep : ∀ i j k, 0 < k →
    counterGate (indexedBit (M i) j) (count i j (k-1)) (count i j k) (count i (j+1) k) = true
  rowLexStart : ∀ i, rowLex i 0 = true
  colLexStart : ∀ i, colLex i 0 = true
  rowLexStep : ∀ i j, j < 19 →
    lexGate (indexedBit (M (Fin.castSucc i)) j) (indexedBit (M i.succ) j)
      (rowLex i j) (rowLex i (j+1)) = true
  colLexStep : ∀ j i, i < 6 →
    lexGate (indexedBit (fun k => M k (Fin.castSucc j)) i)
      (indexedBit (fun k => M k j.succ) i) (colLex j i) (colLex j (i+1)) = true

private theorem adjacentLexGates {n : Nat} (a b : Fin n → Bool)
    (h : ∀ j, (∀ k, k < j → a k = b k) → b j = true → a j = true)
    (j : Nat) (hj : j < n) :
    lexGate (indexedBit a j) (indexedBit b j)
      (equalPrefix (indexedBit a) (indexedBit b) j)
      (equalPrefix (indexedBit a) (indexedBit b) (j+1)) = true := by
  apply equalPrefixLexGate
  intro hp hb
  have hpre (k : Fin n) (hk : k < (⟨j,hj⟩ : Fin n)) : a k = b k := by
    have ht := equalPrefixAt hp (show k.val < j from hk)
    simpa [indexedBit, k.isLt] using ht
  have hb' : b ⟨j,hj⟩ = true := by simpa [indexedBit, hj] using hb
  simpa [indexedBit, hj] using h ⟨j,hj⟩ hpre hb'

/-- A geometric A1 admits a single relabeling and witnesses for all four
families of the authors' A1 constraints. -/
theorem geometricA1AdmitsArchiveSchema (A : Fin 6 → Fin 19 → Bool)
    (hRow : ∀ i, (Finset.univ.filter fun j => A i j = true).card = 5)
    (hRect : NoRectangle A) :
    ∃ e : Equiv.Perm (Fin 6), ∃ f : Equiv.Perm (Fin 19),
      Nonempty (ArchivedClauseWitness (fun i j => A (e i) (f j))) := by
  obtain ⟨e,f,hr,hc⟩ := a1DoubleLexRelabel A
  let M := fun i j => A (e i) (f j)
  have hm (i : Fin 6) : (Finset.univ.filter fun j => M i j = true).card = 5 := by
    have h : (Finset.univ.filter fun j => M i j = true).card =
        (Finset.univ.filter fun j => A (e i) j = true).card := by
      apply Finset.card_bij (fun j _ => f j)
      · intro j hj
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
      · intro j _ k _ hj
        exact f.injective hj
      · intro j hj
        refine ⟨f.symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, f.apply_symm_apply j⟩
        change A (e i) (f (f.symm j)) = true
        rw [Equiv.apply_symm_apply]
        exact (Finset.mem_filter.mp hj).2
    exact h.trans (hRow (e i))
  have hct (i : Fin 6) : prefixCount (indexedBit (M i)) 19 = 5 := by
    rw [prefixCountSum]
    have h := hm i
    rw [Finset.card_filter] at h
    simpa [indexedBit] using h
  refine ⟨e, f, ⟨{
    count := fun i => countBit (indexedBit (M i)),
    rowLex := fun i => equalPrefix (indexedBit (M (Fin.castSucc i))) (indexedBit (M i.succ)),
    colLex := fun j => equalPrefix (indexedBit (fun i => M i (Fin.castSucc j)))
      (indexedBit (fun i => M i j.succ)),
    rectangles := fun i k hik j l hjl => hRect (e i) (e k) (fun h => hik (e.injective h))
      (f j) (f l) (fun h => hjl (f.injective h)),
    zeroCount := fun i => (countBitBoundary _ 19 (hct i)).1,
    emptyCount := fun i => (countBitBoundary _ 19 (hct i)).2.1,
    endCount := fun i => (countBitBoundary _ 19 (hct i)).2.2,
    countStep := fun i j k hk => countBitGate (indexedBit (M i)) j k hk,
    rowLexStart := fun _ => rfl,
    colLexStart := fun _ => rfl,
    rowLexStep := fun i j hj =>
      adjacentLexGates (M (Fin.castSucc i)) (M i.succ)
        (hr (Fin.castSucc i) i.succ (by exact Nat.le_succ _)) j hj,
    colLexStep := fun j i hi =>
      adjacentLexGates (fun k => M k (Fin.castSucc j)) (fun k => M k j.succ)
        (hc (Fin.castSucc j) j.succ (by exact Nat.le_succ _)) i hi
  }⟩⟩

#print axioms geometricA1AdmitsArchiveSchema
end LeftToSolveOrder10.A1ArchiveHandoff

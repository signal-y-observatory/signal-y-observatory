import Mathlib.Geometry.Euclidean.Sphere.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Data.Set.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum

/-!
Erdős 506: comparing the numeric classification and the finite-sampling endpoint.

The two external geometric theorems are explicit inputs, not re-proved here.
Both use the exact same attained-count set. The local check compares their
values, preserves attainment, and recovers the threshold count without a search.
-/
namespace SignalY.Erdos506.Comparison
open EuclideanGeometry

abbrev Point2 := EuclideanSpace ℝ (Fin 2)

noncomputable def numCircles (P : Set Point2) : ℕ :=
  Set.ncard {s : Sphere Point2 | 3 ≤ {p ∈ P | p ∈ s}.ncard}

noncomputable def attainable (n : ℕ) : Set ℕ :=
  {k : ℕ | ∃ P : Finset Point2, P.card = n ∧
    ¬ Collinear ℝ (P : Set Point2) ∧ ¬ Cospherical (P : Set Point2) ∧
    numCircles (P : Set Point2) = k}

-- Numerical target in Wrona's pinned Targets.lean.
def uniformTarget (n : ℕ) : ℕ :=
  1 + Nat.choose (n - 1) 2 - (n - 1) / 2

def numericTarget (n : ℕ) : ℕ :=
  if n = 6 then 8 else if n = 7 then 11 else if n = 8 then 17
  else uniformTarget n

-- Finite sampling branch and large-order formula of the landed catalog source.
noncomputable def samplingCount (hits : ℕ → ℕ → ℕ) (n : ℕ) : ℕ :=
  ((Finset.range (n ^ 3)).filter fun k => hits n k = 0).card

noncomputable def catalogAnswer (hits : ℕ → ℕ → ℕ) (n : ℕ) : ℕ :=
  if n ≤ 393 then samplingCount hits n
  else (n - 1) * (n - 1 - 1) / 2 + 1 - (n - 1) / 2

/-- Least-value uniqueness uses original attainment in both directions. -/
theorem same_minimum {n a b : ℕ} (ha : IsLeast (attainable n) a)
    (hb : IsLeast (attainable n) b) : a = b :=
  le_antisymm (ha.2 hb.1) (hb.2 ha.1)

/-- Conditional on the external geometric endpoints, the finite answer is explicit. -/
theorem sampling_eq_numeric (hits : ℕ → ℕ → ℕ)
    (hSampling : ∀ n, 4 ≤ n → IsLeast (attainable n) (samplingCount hits n))
    (hNumeric : ∀ n, 4 ≤ n → IsLeast (attainable n) (numericTarget n))
    {n : ℕ} (hn : 4 ≤ n) :
    samplingCount hits n = numericTarget n :=
  same_minimum (hSampling n hn) (hNumeric n hn)

/-- The finite sampling test has an exact threshold, if its semantic bridge is supplied. -/
theorem zero_hits_iff (hits : ℕ → ℕ → ℕ) {n m : ℕ}
    (hMin : IsLeast (attainable n) m)
    (hHits : ∀ k, 0 < hits n k ↔ ∃ j ∈ attainable n, j ≤ k)
    (k : ℕ) : hits n k = 0 ↔ k < m := by
  constructor
  · intro hz
    by_contra! h
    have hp := (hHits k).mpr ⟨m, hMin.1, h⟩
    omega
  · intro hk
    by_contra! hz
    obtain ⟨j, hj, hjk⟩ := (hHits k).mp (by omega)
    have := hMin.2 hj
    omega

/-- The filtered search thresholds are precisely an initial interval. -/
theorem exact_threshold_set (hits : ℕ → ℕ → ℕ) {n m : ℕ}
    (hMin : IsLeast (attainable n) m) (hCap : m ≤ n ^ 3)
    (hHits : ∀ k, 0 < hits n k ↔ ∃ j ∈ attainable n, j ≤ k) :
    (Finset.range (n ^ 3)).filter (fun k => hits n k = 0) = Finset.range m := by
  ext k
  simp only [Finset.mem_filter, Finset.mem_range, zero_hits_iff hits hMin hHits k]
  omega

theorem threshold_count (hits : ℕ → ℕ → ℕ) {n m : ℕ}
    (hMin : IsLeast (attainable n) m) (hCap : m ≤ n ^ 3)
    (hHits : ∀ k, 0 < hits n k ↔ ∃ j ∈ attainable n, j ≤ k) :
    samplingCount hits n = m := by
  unfold samplingCount
  rw [exact_threshold_set hits hMin hCap hHits, Finset.card_range]

theorem large_branch_eq (n : ℕ) (hn : 393 < n) :
    (n - 1) * (n - 1 - 1) / 2 + 1 - (n - 1) / 2 = numericTarget n := by
  have h6 : n ≠ 6 := by omega
  have h7 : n ≠ 7 := by omega
  have h8 : n ≠ 8 := by omega
  simp only [numericTarget, h6, h7, h8, if_false, uniformTarget, Nat.choose_two_right]
  omega

theorem catalog_eq_numeric (hits : ℕ → ℕ → ℕ)
    (hSampling : ∀ n, 4 ≤ n → IsLeast (attainable n) (samplingCount hits n))
    (hNumeric : ∀ n, 4 ≤ n → IsLeast (attainable n) (numericTarget n))
    {n : ℕ} (hn : 4 ≤ n) : catalogAnswer hits n = numericTarget n := by
  unfold catalogAnswer
  split
  · exact sampling_eq_numeric hits hSampling hNumeric hn
  · exact large_branch_eq n (by omega)

/-- The checked equality never extends to an excluded order by fiat. -/
theorem numeric_small_values :
    [numericTarget 4, numericTarget 5, numericTarget 6,
      numericTarget 7, numericTarget 8, numericTarget 9] = [3,5,8,11,17,25] := by
  decide

/-- The common value is attained by an original admissible configuration. -/
theorem original_attainment (hits : ℕ → ℕ → ℕ)
    (hSampling : ∀ n, 4 ≤ n → IsLeast (attainable n) (samplingCount hits n))
    (hNumeric : ∀ n, 4 ≤ n → IsLeast (attainable n) (numericTarget n))
    {n : ℕ} (hn : 4 ≤ n) :
    ∃ P : Finset Point2, P.card = n ∧
      ¬ Collinear ℝ (P : Set Point2) ∧ ¬ Cospherical (P : Set Point2) ∧
      numCircles (P : Set Point2) = catalogAnswer hits n := by
  rw [catalog_eq_numeric hits hSampling hNumeric hn]
  exact (hNumeric n hn).1

#print axioms same_minimum
#print axioms sampling_eq_numeric
#print axioms zero_hits_iff
#print axioms exact_threshold_set
#print axioms threshold_count
#print axioms large_branch_eq
#print axioms catalog_eq_numeric
#print axioms numeric_small_values
#print axioms original_attainment
end SignalY.Erdos506.Comparison

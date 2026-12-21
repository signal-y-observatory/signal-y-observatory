import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open MeasureTheory
open scoped BigOperators

namespace SignalY.L1Intersection

noncomputable def distOne {n : ℕ} (a b : Fin n → ℝ) : ℝ :=
  ∑ i, |a i - b i|

def openBallOne {n : ℕ} (a : Fin n → ℝ) (R : ℝ) : Set (Fin n → ℝ) :=
  {x | distOne x a < R}

theorem distOne_triangle {n : ℕ} (x y z : Fin n → ℝ) :
    distOne x z ≤ distOne x y + distOne y z := by
  simp only [distOne, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  calc
    |x i - z i| = |(x i - y i) + (y i - z i)| := by
      congr 1
      ring
    _ ≤ |x i - y i| + |y i - z i| := abs_add_le _ _

/-- A uniform positive volume lower bound for the original `ℓ¹` ball question.
The volume is ordinary product Lebesgue measure, not a count of points. -/
theorem volume_inter_openBallOne_lower {n : ℕ} (hn : 0 < n)
    (a b : Fin n → ℝ) (R : ℝ) (hR : distOne a b / 2 < R) :
    ENNReal.ofReal ((2 * ((R - distOne a b / 2) / (n : ℝ))) ^ n) ≤
      volume (openBallOne a R ∩ openBallOne b R) := by
  let m : Fin n → ℝ := fun i => (a i + b i) / 2
  let t : ℝ := (R - distOne a b / 2) / (n : ℝ)
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have ht : 0 < t := div_pos (sub_pos.mpr hR) hnr
  have hta : (n : ℝ) * t = R - distOne a b / 2 := by
    dsimp [t]
    rw [mul_comm, div_mul_cancel₀ _ hnr.ne']
  have hcoordA (i : Fin n) : |m i - a i| = |a i - b i| / 2 := by
    have h : m i - a i = (b i - a i) / 2 := by dsimp [m]; ring
    rw [h, abs_div, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)), abs_sub_comm (b i) (a i)]
  have hcoordB (i : Fin n) : |m i - b i| = |a i - b i| / 2 := by
    have h : m i - b i = (a i - b i) / 2 := by dsimp [m]; ring
    rw [h, abs_div, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
  have ha : distOne m a = distOne a b / 2 := by
    simp only [distOne, hcoordA, Finset.sum_div]
  have hb : distOne m b = distOne a b / 2 := by
    simp only [distOne, hcoordB, Finset.sum_div]
  let Q : Set (Fin n → ℝ) := Set.univ.pi fun i => Set.Ioo (m i - t) (m i + t)
  have hQ : Q ⊆ openBallOne a R ∩ openBallOne b R := by
    intro x hx
    have hx' (i : Fin n) : |x i - m i| < t := by
      have hi := Set.mem_pi.mp hx i (Set.mem_univ i)
      exact abs_lt.mpr ⟨by linarith [hi.1], by linarith [hi.2]⟩
    have hm : distOne x m < (n : ℝ) * t := by
      unfold distOne
      calc
        ∑ i : Fin n, |x i - m i| < ∑ _i : Fin n, t := by
          refine Finset.sum_lt_sum (fun i _ => (hx' i).le) ?_
          exact ⟨⟨0, hn⟩, Finset.mem_univ _, hx' _⟩
        _ = _ := by simp
    have hxa := distOne_triangle x m a
    have hxb := distOne_triangle x m b
    change distOne x a < R ∧ distOne x b < R
    constructor <;> linarith
  have hvol : volume Q = ENNReal.ofReal ((2 * t) ^ n) := by
    dsimp [Q]
    rw [Real.volume_pi_Ioo]
    have side (i : Fin n) : m i + t - (m i - t) = 2 * t := by ring
    simp only [side, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [ENNReal.ofReal_pow (by positivity : (0 : ℝ) ≤ 2 * t)]
  change ENNReal.ofReal ((2 * t) ^ n) ≤ _
  exact hvol.symm.le.trans (measure_mono hQ)

#print axioms volume_inter_openBallOne_lower

end SignalY.L1Intersection

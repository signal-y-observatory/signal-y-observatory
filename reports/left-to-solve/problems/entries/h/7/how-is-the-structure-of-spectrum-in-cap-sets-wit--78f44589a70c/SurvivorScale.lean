import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Finite reading of the lower-bound exponents in Bateman–Katz §8.
With N = t⁶, F and G are the count and magnitude losses,
J the density loss, and Q the span-energy cap loss. -/
namespace SurvivorScale

theorem lower_margin {t ρ F G J Q hi m s : ℝ}
    (ht : 0 < t) (hρ : 0 < ρ) (hF : 1 ≤ F) (hG : 1 ≤ G)
    (hJ : 0 < J) (hQ : 1 ≤ Q) (hhi₀ : 0 ≤ hi) (hhi : hi ≤ 2 * ρ)
    (hm : 0 ≤ m) (hcount : t ^ 10 / F ≤ m)
    (hsize : ρ / (t ^ 6 * G) ≤ s)
    (hdensity : 1 / (t ^ 6 * J) ≤ ρ)
    (hmargin : 8 * J * Q * F ^ 2 * G ^ 4 ≤ t) :
    let E := ρ ^ 2 / (t ^ 2 * F * G ^ 2)
    let C := Q * ρ ^ 2 / t ^ 2
    let q := E / (4 * ρ)
    let η := E / (2 * C)
    0 < q ∧ 0 < η ∧ q * hi < C ∧
      q * hi + η * (C - q * hi) ≤ m * s ^ 2 ∧ 1 / t ^ 9 ≤ η * q := by
  let E := ρ ^ 2 / (t ^ 2 * F * G ^ 2)
  let C := Q * ρ ^ 2 / t ^ 2
  let q := E / (4 * ρ)
  let η := E / (2 * C)
  change 0 < q ∧ 0 < η ∧ q * hi < C ∧
    q * hi + η * (C - q * hi) ≤ m * s ^ 2 ∧ 1 / t ^ 9 ≤ η * q
  have hFp : 0 < F := by linarith
  have hGp : 0 < G := by linarith
  have hQp : 0 < Q := by linarith
  have hE : 0 < E := by dsimp [E]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  have hq : 0 < q := by dsimp [q]; positivity
  have hη : 0 < η := by dsimp [η]; positivity
  have hEC : E ≤ C := by
    have hg2 : (1 : ℝ) ≤ G ^ 2 := by nlinarith [sq_nonneg (G - 1)]
    have hfgg : (1 : ℝ) ≤ F * G ^ 2 := by
      simpa using mul_le_mul hF hg2 (by norm_num : (0 : ℝ) ≤ 1) hFp.le
    calc
      E = (ρ ^ 2 / t ^ 2) / (F * G ^ 2) := by dsimp [E]; field_simp
      _ ≤ (ρ ^ 2 / t ^ 2) / 1 :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) hfgg
      _ ≤ C := by
        dsimp [C]
        rw [div_one]
        apply div_le_div_of_nonneg_right _ (pow_nonneg ht.le _)
        simpa using mul_le_mul_of_nonneg_right hQ (sq_nonneg ρ)
  have hraw : E ≤ m * s ^ 2 := by
    calc
      E = (t ^ 10 / F) * (ρ / (t ^ 6 * G)) ^ 2 := by dsimp [E]; field_simp
      _ ≤ m * s ^ 2 := mul_le_mul hcount
        (pow_le_pow_left₀ (by positivity) hsize 2) (by positivity) hm
  have hqhi : q * hi ≤ E / 2 := by
    calc
      _ ≤ q * (2 * ρ) := mul_le_mul_of_nonneg_left hhi hq.le
      _ = E / 2 := by dsimp [q]; field_simp <;> ring
  have hηC : η * C = E / 2 := by dsimp [η]; field_simp <;> ring
  refine ⟨hq, hη, by linarith, ?_, ?_⟩
  · have hηq : 0 ≤ η * (q * hi) := by positivity
    rw [mul_sub]
    linarith
  · have hiden : η * q = ρ / (8 * Q * t ^ 2 * F ^ 2 * G ^ 4) := by
      dsimp [η, q, E, C]
      field_simp <;> ring
    rw [hiden]
    calc
      1 / t ^ 9 = (1 / (t ^ 6 * J)) / (t ^ 3 / J) := by field_simp
      _ ≤ ρ / (t ^ 3 / J) := div_le_div_of_nonneg_right hdensity (by positivity)
      _ ≤ _ := by
        apply div_le_div_of_nonneg_left hρ.le (by positivity)
        apply (le_div_iff₀ hJ).2
        calc
          _ = (8 * J * Q * F ^ 2 * G ^ 4) * t ^ 2 := by ring
          _ ≤ t * t ^ 2 := mul_le_mul_of_nonneg_right hmargin (sq_nonneg t)
          _ = _ := by ring

#print axioms lower_margin
end SurvivorScale

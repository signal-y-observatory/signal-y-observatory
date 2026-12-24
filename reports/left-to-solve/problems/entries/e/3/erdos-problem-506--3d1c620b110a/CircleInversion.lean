import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
Erdős 506: centered circular inversion. The origin is the fixed selected point.
The lift is a metric operation, not an affine map of the original plane.
-/
namespace SignalY.Erdos506
abbrev Point := ℝ × ℝ

def sqNorm (p : Point) : ℝ := p.1 ^ 2 + p.2 ^ 2

noncomputable def invert (p : Point) : Point :=
  (p.1 / sqNorm p, p.2 / sqNorm p)

def circleThroughOrigin (a b : ℝ) (p : Point) : Prop :=
  sqNorm p = a * p.1 + b * p.2

def lineAwayOrigin (a b : ℝ) (p : Point) : Prop :=
  a * p.1 + b * p.2 = 1

theorem sqNorm_ne_zero {p : Point} (h : p ≠ (0, 0)) : sqNorm p ≠ 0 := by
  intro hz
  have h1 : p.1 = 0 := by unfold sqNorm at hz; nlinarith [sq_nonneg p.2]
  have h2 : p.2 = 0 := by unfold sqNorm at hz; nlinarith [sq_nonneg p.1]
  exact h (Prod.ext h1 h2)

theorem invert_norm {p : Point} (h : p ≠ (0, 0)) :
    sqNorm (invert p) = 1 / sqNorm p := by
  have hn := sqNorm_ne_zero h
  unfold invert
  change (p.1 / sqNorm p)^2 + (p.2 / sqNorm p)^2 = 1 / sqNorm p
  field_simp
  simp [sqNorm]

theorem invert_zero : invert (0, 0) = (0, 0) := by
  simp [invert, sqNorm]

theorem invert_involutive : Function.Involutive invert := by
  intro p
  by_cases h : p = (0, 0)
  · rw [h, invert_zero, invert_zero]
  · have hn := sqNorm_ne_zero h
    apply Prod.ext
    · change (p.1 / sqNorm p) / sqNorm (invert p) = p.1
      rw [invert_norm h]
      field_simp
    · change (p.2 / sqNorm p) / sqNorm (invert p) = p.2
      rw [invert_norm h]
      field_simp

theorem invert_injective : Function.Injective invert := invert_involutive.injective

theorem invert_nonzero {p : Point} (h : p ≠ (0, 0)) : invert p ≠ (0, 0) := by
  intro hz
  apply h
  exact invert_injective (hz.trans invert_zero.symm)

theorem centered_circle_iff_line {p : Point} (h : p ≠ (0, 0)) (a b : ℝ) :
    circleThroughOrigin a b p ↔ lineAwayOrigin a b (invert p) := by
  have hn := sqNorm_ne_zero h
  unfold circleThroughOrigin lineAwayOrigin invert
  change sqNorm p = a * p.1 + b * p.2 ↔
    a * (p.1 / sqNorm p) + b * (p.2 / sqNorm p) = 1
  constructor
  · intro hc
    field_simp
    linarith
  · intro hl
    field_simp at hl
    linarith

theorem centered_line_iff_circle {p : Point} (h : p ≠ (0, 0)) (a b : ℝ) :
    lineAwayOrigin a b p ↔ circleThroughOrigin a b (invert p) := by
  rw [centered_circle_iff_line (invert_nonzero h), invert_involutive p]

theorem circle_metric_equation (a b : ℝ) (p : Point) :
    circleThroughOrigin a b p ↔
    (p.1 - a/2)^2 + (p.2 - b/2)^2 = (a^2+b^2)/4 := by
  unfold circleThroughOrigin sqNorm
  constructor <;> intro h <;> nlinarith

theorem proper_radius_squared {a b : ℝ} (h : a ≠ 0 ∨ b ≠ 0) :
    0 < (a^2+b^2)/4 := by
  rcases h with ha | hb
  · have := sq_pos_of_ne_zero ha
    nlinarith [sq_nonneg b]
  · have := sq_pos_of_ne_zero hb
    nlinarith [sq_nonneg a]

theorem line_avoids_origin (a b : ℝ) : ¬ lineAwayOrigin a b (0,0) := by
  simp [lineAwayOrigin]

/-- A linear equation through the anchor stays a linear equation after inversion. -/
theorem anchor_line_preserved {p : Point} (h : p ≠ (0, 0)) (a b : ℝ) :
    a * p.1 + b * p.2 = 0 ↔
      a * (invert p).1 + b * (invert p).2 = 0 := by
  have hn := sqNorm_ne_zero h
  change a * p.1 + b * p.2 = 0 ↔ a * (p.1 / sqNorm p) + b * (p.2 / sqNorm p) = 0
  constructor
  · intro hl
    field_simp
    linarith
  · intro hl
    field_simp at hl
    linarith

/-- No two selected points are merged and each reading recovers its actual source. -/
theorem exact_trace (S : Set Point) (hS : ∀ p ∈ S, p ≠ (0,0)) (a b : ℝ) :
    invert '' {p ∈ S | circleThroughOrigin a b p} =
      {q ∈ invert '' S | lineAwayOrigin a b q} := by
  ext q
  constructor
  · rintro ⟨p, ⟨hsp, hcp⟩, rfl⟩
    exact ⟨⟨p, hsp, rfl⟩, (centered_circle_iff_line (hS p hsp) a b).mp hcp⟩
  · rintro ⟨⟨p, hsp, rfl⟩, hl⟩
    exact ⟨p, ⟨hsp, (centered_circle_iff_line (hS p hsp) a b).mpr hl⟩, rfl⟩

#print axioms sqNorm_ne_zero
#print axioms invert_norm
#print axioms invert_involutive
#print axioms invert_injective
#print axioms invert_nonzero
#print axioms centered_circle_iff_line
#print axioms centered_line_iff_circle
#print axioms circle_metric_equation
#print axioms proper_radius_squared
#print axioms line_avoids_origin
#print axioms anchor_line_preserved
#print axioms exact_trace
end SignalY.Erdos506

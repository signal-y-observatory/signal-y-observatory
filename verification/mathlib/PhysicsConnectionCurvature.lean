import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Signal Y R130 §8.10: an explicit Euclidean rank-two bundle over the plane.
The connection is d + k*x*dy*J, with J the quarter-turn in the fiber. -/
namespace PhysicsConnectionCurvature

abbrev Fiber := ℝ × ℝ
abbrev Section := ℝ → ℝ → Fiber

noncomputable def dx (v : Section) : Section :=
  fun x y => (deriv (fun t => (v t y).1) x, deriv (fun t => (v t y).2) x)

noncomputable def dy (v : Section) : Section :=
  fun x y => (deriv (fun t => (v x t).1) y, deriv (fun t => (v x t).2) y)

noncomputable def along (u v : Section) : Section :=
  fun x y => ((u x y).1 * (dx v x y).1 + (u x y).2 * (dy v x y).1,
    (u x y).1 * (dx v x y).2 + (u x y).2 * (dy v x y).2)

noncomputable def fieldX : Section := fun _ _ => (1, 0)
noncomputable def fieldY : Section := fun x _ => (0, x)
noncomputable def bracket (u v : Section) : Section :=
  fun x y => along u v x y - along v u x y

noncomputable def connX : Section → Section := dx
noncomputable def connY (k : ℝ) (v : Section) : Section :=
  fun x y => ((dy v x y).1 - k * x * (v x y).2, (dy v x y).2 + k * x * (v x y).1)
noncomputable def connScaledY (k : ℝ) (v : Section) : Section :=
  fun x y => (x * (connY k v x y).1, x * (connY k v x y).2)

noncomputable def observed : Section := fun _ y => (y, 0)

theorem bracket_X_Y : bracket fieldX fieldY = fun _ _ => (0, 1) := by
  funext x y
  ext <;> simp [bracket, along, fieldX, fieldY, dx, dy]

theorem skew_correction (k x : ℝ) (u v : Fiber) :
    -(k * x * u.2) * v.1 + (k * x * u.1) * v.2 +
      (u.1 * -(k * x * v.2) + u.2 * (k * x * v.1)) = 0 := by ring

theorem bracket_transport (k : ℝ) :
    connY k observed = fun x y => (1, k * x * y) := by
  funext x y
  ext <;> simp [connY, dy, observed]

theorem x_after_scaled_y (k : ℝ) :
    connX (connScaledY k observed) = fun x y => (1, 2 * k * x * y) := by
  funext x y
  have h : HasDerivAt (fun t : ℝ => t * (k * t * y))
      (1 * (k * x * y) + x * (k * 1 * y)) x := by
    exact (hasDerivAt_id x).mul (((hasDerivAt_id x).const_mul k).mul_const y)
  ext
  · simp [connX, connScaledY, dx, bracket_transport]
  · simp only [connX, connScaledY, dx, bracket_transport]
    rw [h.deriv]
    ring

theorem scaled_y_after_x (k : ℝ) :
    connScaledY k (connX observed) = fun _ _ => (0, 0) := by
  have h : connX observed = fun _ _ => (0, 0) := by
    funext x y
    ext <;> simp [connX, dx, observed]
  rw [h]
  funext x y
  ext <;> simp [connScaledY, connY, dy]

noncomputable def covariant (k : ℝ) (u v : Section) : Section :=
  fun x y => ((along u v x y).1 - k * x * (u x y).2 * (v x y).2,
    (along u v x y).2 + k * x * (u x y).2 * (v x y).1)

theorem exact_bracket_term (k : ℝ) (v : Section) :
    covariant k (bracket fieldX fieldY) v = connY k v := by
  rw [bracket_X_Y]
  funext x y
  ext <;> simp [covariant, along, connY]

theorem exact_direction_terms (k : ℝ) (v : Section) :
    covariant k fieldX v = connX v ∧ covariant k fieldY v = connScaledY k v := by
  constructor
  · funext x y
    ext <;> simp [covariant, along, fieldX, connX]
  · funext x y
    ext <;> simp [covariant, along, fieldY, connScaledY, connY] <;> ring

noncomputable def corrected (k : ℝ) (x y : ℝ) : Fiber :=
  connX (connScaledY k observed) x y - connScaledY k (connX observed) x y -
    covariant k (bracket fieldX fieldY) observed x y

theorem curvature_value (k x y : ℝ) : corrected k x y = (0, k * x * y) := by
  rw [corrected, exact_bracket_term, x_after_scaled_y, scaled_y_after_x, bracket_transport]
  ext
  · simp
  · simp only [Prod.snd_sub, sub_zero]
    ring

theorem flat_false_positive :
    connX (connScaledY 0 observed) 1 1 - connScaledY 0 (connX observed) 1 1 = (1, 0) ∧
      corrected 0 1 1 = (0, 0) := by
  rw [x_after_scaled_y, scaled_y_after_x, curvature_value]
  constructor <;> (ext <;> norm_num)

theorem curved_nonzero : corrected 1 1 1 = (0, 1) := by
  rw [curvature_value]
  norm_num

#print axioms bracket_X_Y
#print axioms skew_correction
#print axioms bracket_transport
#print axioms x_after_scaled_y
#print axioms scaled_y_after_x
#print axioms exact_bracket_term
#print axioms exact_direction_terms
#print axioms curvature_value
#print axioms flat_false_positive
#print axioms curved_nonzero

end PhysicsConnectionCurvature

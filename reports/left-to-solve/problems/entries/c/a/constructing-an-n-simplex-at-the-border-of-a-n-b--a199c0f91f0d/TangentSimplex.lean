import Mathlib.LinearAlgebra.AffineSpace.Independent
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

namespace TangentSimplex

abbrev Plane := ℝ × ℝ

def dot (p q : Plane) : ℝ := p.1 * q.1 + p.2 * q.2
def UnitCircle (p : Plane) : Prop := dot p p = 1

/-- The tangent to the Euclidean unit circle at p: p · (q − p) = 0. -/
def Tangent (p q : Plane) : Prop :=
  p.1 * (q.1 - p.1) + p.2 * (q.2 - p.2) = 0

lemma tangent_iff_dot_one {p q : Plane} (hp : UnitCircle p) :
    Tangent p q ↔ dot p q = 1 := by
  unfold UnitCircle dot at hp
  unfold Tangent dot
  constructor <;> intro h <;> nlinarith

def endpoints (i : Fin 2) : Plane :=
  ![(1, 0), (-1, 0)] i

lemma endpoints_distinct : endpoints 0 ≠ endpoints 1 := by
  intro h
  have h' := congrArg Prod.fst h
  norm_num [endpoints] at h'

/-- The proposed construction already has a counterexample at n=2:
the base is a genuine segment on the Euclidean unit circle, and the
two required sides do not meet, so there is no third vertex. -/
theorem antipodal_counterexample :
    AffineIndependent ℝ endpoints ∧
    (∀ i, UnitCircle (endpoints i)) ∧
    ¬ ∃ q : Plane, ∀ i, Tangent (endpoints i) q := by
  refine ⟨?_, ?_, ?_⟩
  · exact affineIndependent_of_ne ℝ endpoints_distinct
  · intro i
    fin_cases i <;> norm_num [UnitCircle, dot, endpoints]
  · rintro ⟨q, hq⟩
    have hx := hq 0
    have hy := hq 1
    norm_num [Tangent, endpoints] at hx hy
    linarith

/-- A change of affine coordinates cannot create the missing intersection. -/
theorem still_no_vertex_after_affine_change (e : Plane ≃ᵃ[ℝ] Plane) :
    ¬ ∃ q : Plane, ∀ i, q ∈ e '' {p : Plane | Tangent (endpoints i) p} := by
  rintro ⟨q, hq⟩
  apply antipodal_counterexample.2.2
  refine ⟨e.symm q, ?_⟩
  intro i
  obtain ⟨p, hp, hpeq⟩ := hq i
  rw [← hpeq, e.symm_apply_apply]
  exact hp

/-- Even choosing either side of each tangent and either side of the base
line cannot make a bounded nonempty region. Each feasible point extends
along its vertical direction while leaving both tangent-side tests unchanged. -/
def Region (right left upper : Bool) (q : Plane) : Prop :=
  (if right then 1 ≤ q.1 else q.1 ≤ 1) ∧
  (if left then -1 ≤ q.1 else q.1 ≤ -1) ∧
  (if upper then 0 ≤ q.2 else q.2 ≤ 0)

theorem region_unbounded (right left upper : Bool)
    (h : ∃ q : Plane, Region right left upper q) :
    ∀ M : ℝ, ∃ q : Plane, Region right left upper q ∧ M < |q.2| := by
  rcases h with ⟨p, hp⟩
  intro M
  have h0 : 0 ≤ max 0 M + 1 := by linarith [le_max_left (0:ℝ) M]
  have hM : M < max 0 M + 1 := by linarith [le_max_right (0:ℝ) M]
  cases upper
  · refine ⟨(p.1, -(max 0 M + 1)), ⟨hp.1, hp.2.1, ?_⟩, ?_⟩
    · exact neg_nonpos.mpr h0
    · change M < |-(max 0 M + 1)|
      rw [abs_neg, abs_of_nonneg h0]
      exact hM
  · refine ⟨(p.1, max 0 M + 1), ⟨hp.1, hp.2.1, ?_⟩, ?_⟩
    · exact h0
    · change M < |max 0 M + 1|
      rwa [abs_of_nonneg h0]

def distSq (p q : Plane) : ℝ :=
  (p.1 - q.1)^2 + (p.2 - q.2)^2

/-- Even unique concurrence does not imply the regularity requested
in the author's clarification: the squared side lengths are 2, 1, 1. -/
theorem concurrence_does_not_imply_regularity :
    let a : Plane := (1,0)
    let b : Plane := (0,1)
    let c : Plane := (1,1)
    UnitCircle a ∧ UnitCircle b ∧
    (∀ q, Tangent a q ∧ Tangent b q ↔ q = c) ∧
    distSq a b = 2 ∧ distSq a c = 1 ∧ distSq b c = 1 := by
  dsimp
  refine ⟨by norm_num [UnitCircle, dot], by norm_num [UnitCircle, dot], ?_,
    by norm_num [distSq], by norm_num [distSq], by norm_num [distSq]⟩
  intro q
  constructor
  · rintro ⟨ha, hb⟩
    norm_num [Tangent] at ha hb
    exact Prod.ext (by linarith) (by linarith)
  · rintro rfl
    norm_num [Tangent]

#print axioms antipodal_counterexample
#print axioms still_no_vertex_after_affine_change
#print axioms region_unbounded
#print axioms concurrence_does_not_imply_regularity

end TangentSimplex

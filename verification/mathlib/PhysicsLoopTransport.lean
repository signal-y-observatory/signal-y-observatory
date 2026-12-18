import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! PDF §8.10, p. 344 (printed p. 268). A finite, explicitly supplied
transport model, with an analytic great-circle edge witness. -/
namespace SignalY.PhysicsLoopTransport

abbrev Vec := ℝ × ℝ × ℝ

def dot (v w : Vec) : ℝ := v.1 * w.1 + v.2.1 * w.2.1 + v.2.2 * w.2.2

inductive Site | x | y | z

def base : Site → Vec
  | .x => (1,0,0)
  | .y => (0,1,0)
  | .z => (0,0,1)

/-- The two ports and their held bases are part of the transport record. -/
structure Edge (a b : Site) where
  move : Vec ≃ Vec
  basis : move (base a) = base b
  pair : ∀ v w, dot (move v) (move w) = dot v w

inductive Path : Site → Site → Type
  | nil (a : Site) : Path a a
  | cons {a b c : Site} : Edge a b → Path b c → Path a c

namespace Path

def forward {a b : Site} : Path a b → Vec → Vec
  | .nil _, v => v
  | .cons e p, v => p.forward (e.move v)

def backward {a b : Site} : Path a b → Vec → Vec
  | .nil _, v => v
  | .cons e p, v => e.move.symm (p.backward v)

theorem backward_forward {a b : Site} (p : Path a b) (v : Vec) :
    p.backward (p.forward v) = v := by
  induction p generalizing v with
  | nil => rfl
  | cons e p ih => simp [forward, backward, ih]

theorem forward_backward {a b : Site} (p : Path a b) (v : Vec) :
    p.forward (p.backward v) = v := by
  induction p generalizing v with
  | nil => rfl
  | cons e p ih => simp [forward, backward, ih]

theorem base_forward {a b : Site} (p : Path a b) : p.forward (base a) = base b := by
  induction p with
  | nil => rfl
  | cons e p ih =>
      simp only [forward, e.basis]
      exact ih

theorem pair_forward {a b : Site} (p : Path a b) (v w : Vec) :
    dot (p.forward v) (p.forward w) = dot v w := by
  induction p generalizing v w with
  | nil => rfl
  | cons e p ih => simp only [forward, ih, e.pair]

theorem tangent_forward {a b : Site} (p : Path a b) (v : Vec)
    (tangent : dot (base a) v = 0) : dot (base b) (p.forward v) = 0 := by
  rw [← p.base_forward, p.pair_forward, tangent]

theorem length_forward {a b : Site} (p : Path a b) (v : Vec) :
    Real.sqrt (dot (p.forward v) (p.forward v)) = Real.sqrt (dot v v) := by
  rw [p.pair_forward]

end Path

def xy : Edge .x .y where
  move :=
    { toFun := fun v => (-v.2.1, v.1, v.2.2)
      invFun := fun v => (v.2.1, -v.1, v.2.2)
      left_inv := fun v => by simp
      right_inv := fun v => by simp }
  basis := by norm_num [base]
  pair := by intro v w; simp [dot]; ring

def yz : Edge .y .z where
  move :=
    { toFun := fun v => (v.1, -v.2.2, v.2.1)
      invFun := fun v => (v.1, v.2.2, -v.2.1)
      left_inv := fun v => by simp
      right_inv := fun v => by simp }
  basis := by norm_num [base]
  pair := by intro v w; simp [dot]; ring

def zx : Edge .z .x where
  move :=
    { toFun := fun v => (v.2.2, v.2.1, -v.1)
      invFun := fun v => (-v.2.2, v.2.1, v.1)
      left_inv := fun v => by simp
      right_inv := fun v => by simp }
  basis := by norm_num [base]
  pair := by intro v w; simp [dot]; ring

def triangle : Path .x .x := .cons xy (.cons yz (.cons zx (.nil .x)))

theorem triangle_changes_tangent :
    triangle.forward (0,1,0) = (0,0,1) ∧
      triangle.forward (0,1,0) ≠ (0,1,0) ∧
      triangle.backward (0,0,1) = (0,1,0) := by
  norm_num [triangle, Path.forward, Path.backward, xy, yz, zx]

/-- The same loop also fixes its base normal. One fixed vector is not identity. -/
theorem triangle_fixed_vector_not_identity :
    triangle.forward (1,0,0) = (1,0,0) ∧ triangle.forward ≠ id := by
  refine ⟨triangle.base_forward, ?_⟩
  intro ident
  exact triangle_changes_tangent.2.1 (congrFun ident (0,1,0))

noncomputable def xyArc (t : ℝ) : Vec := (Real.cos t, Real.sin t, 0)

noncomputable def xyTangent (a b t : ℝ) : Vec :=
  (-a * Real.sin t, a * Real.cos t, b)

/-- A tangent vector along the XY great circle stays tangent while its
ambient derivative is purely normal to the unit sphere. -/
theorem xy_great_circle_edge (a b t : ℝ) :
    dot (xyArc t) (xyArc t) = 1 ∧ dot (xyArc t) (xyTangent a b t) = 0 ∧
      HasDerivAt (xyTangent a b) ((-a) • xyArc t) t := by
  refine ⟨?_, ?_, ?_⟩
  · simpa [dot, xyArc, pow_two, add_comm] using Real.sin_sq_add_cos_sq t
  · simp [dot, xyArc, xyTangent]
    ring
  · have h1 : HasDerivAt (fun u => -a * Real.sin u) (-a * Real.cos t) t :=
      (Real.hasDerivAt_sin t).const_mul (-a)
    have h2 : HasDerivAt (fun u => a * Real.cos u) (a * -Real.sin t) t :=
      (Real.hasDerivAt_cos t).const_mul a
    have h3 : HasDerivAt (fun _ : ℝ => b) (0 : ℝ) t := hasDerivAt_const t b
    have d : HasDerivAt (xyTangent a b) (-a * Real.cos t, a * -Real.sin t, 0) t :=
      h1.prodMk (h2.prodMk h3)
    convert d using 1
    simp [xyArc, mul_neg, neg_mul]

theorem xy_endpoint_matches_edge (a b : ℝ) :
    xyArc 0 = base .x ∧ xyArc (Real.pi / 2) = base .y ∧
      xy.move (xyTangent a b 0) = xyTangent a b (Real.pi / 2) := by
  simp [xyArc, xyTangent, xy, base]

def cycle (v : Vec) : Vec := (v.2.2, v.1, v.2.1)

theorem cycle_pair (v w : Vec) : dot (cycle v) (cycle w) = dot v w := by
  unfold cycle dot
  ring

theorem cycle_derivative {f : ℝ → Vec} {v : Vec} {t : ℝ} (h : HasDerivAt f v t) :
    HasDerivAt (fun u => cycle (f u)) (cycle v) t :=
  h.snd.snd.prodMk (h.fst.prodMk h.snd.fst)

theorem cycle_smul (k : ℝ) (v : Vec) : cycle (k • v) = k • cycle v := rfl

/-- The other two arcs are the same verified great-circle transport with cyclic
coordinate relabeling. The derivatives still have no tangent component. -/
theorem cycled_great_circle_edges (a b t : ℝ) :
    dot (cycle (xyArc t)) (cycle (xyArc t)) = 1 ∧
    dot (cycle (xyArc t)) (cycle (xyTangent a b t)) = 0 ∧
    HasDerivAt (fun u => cycle (xyTangent a b u)) ((-a) • cycle (xyArc t)) t ∧
    dot (cycle (cycle (xyArc t))) (cycle (cycle (xyArc t))) = 1 ∧
    dot (cycle (cycle (xyArc t))) (cycle (cycle (xyTangent a b t))) = 0 ∧
    HasDerivAt (fun u => cycle (cycle (xyTangent a b u))) ((-a) • cycle (cycle (xyArc t))) t := by
  obtain ⟨unit, tangent, derivative⟩ := xy_great_circle_edge a b t
  have once := cycle_derivative derivative
  have twice := cycle_derivative once
  rw [cycle_smul] at once
  rw [cycle_smul, cycle_smul] at twice
  exact ⟨by simpa only [cycle_pair] using unit, by simpa only [cycle_pair] using tangent, once,
    by simpa only [cycle_pair] using unit, by simpa only [cycle_pair] using tangent, twice⟩

theorem cycled_endpoints_match_edges (a b : ℝ) :
    cycle (xyArc 0) = base .y ∧ cycle (xyArc (Real.pi / 2)) = base .z ∧
    yz.move (cycle (xyTangent a b 0)) = cycle (xyTangent a b (Real.pi / 2)) ∧
    cycle (cycle (xyArc 0)) = base .z ∧ cycle (cycle (xyArc (Real.pi / 2))) = base .x ∧
    zx.move (cycle (cycle (xyTangent a b 0))) = cycle (cycle (xyTangent a b (Real.pi / 2))) := by
  simp [cycle, xyArc, xyTangent, yz, zx, base]

end SignalY.PhysicsLoopTransport

#print axioms SignalY.PhysicsLoopTransport.Path.backward_forward
#print axioms SignalY.PhysicsLoopTransport.Path.forward_backward
#print axioms SignalY.PhysicsLoopTransport.Path.base_forward
#print axioms SignalY.PhysicsLoopTransport.Path.pair_forward
#print axioms SignalY.PhysicsLoopTransport.Path.tangent_forward
#print axioms SignalY.PhysicsLoopTransport.Path.length_forward
#print axioms SignalY.PhysicsLoopTransport.triangle_changes_tangent
#print axioms SignalY.PhysicsLoopTransport.triangle_fixed_vector_not_identity
#print axioms SignalY.PhysicsLoopTransport.xy_great_circle_edge
#print axioms SignalY.PhysicsLoopTransport.xy_endpoint_matches_edge
#print axioms SignalY.PhysicsLoopTransport.cycled_great_circle_edges
#print axioms SignalY.PhysicsLoopTransport.cycled_endpoints_match_edges

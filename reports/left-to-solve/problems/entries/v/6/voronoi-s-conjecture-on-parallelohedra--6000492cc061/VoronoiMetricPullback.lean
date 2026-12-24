import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Convex.Hull
import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Voronoi's conjecture: pull back the Euclidean metric through a bijective affine
reading. Keep the center, lattice displacement, and the full membership test.
A candidate affine change is not evidence that an arbitrary tile admits it.
-/
namespace SignalY.Voronoi.Metric
open Set

abbrev V (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev B (d : ℕ) := Module.Basis (Fin d) ℝ (V d)
abbrev LChange (d : ℕ) := V d ≃ₗ[ℝ] V d

def lattice {d : ℕ} (b : B d) : Set (V d) :=
  Submodule.span ℤ (range b)

noncomputable def Q {d : ℕ} (L : LChange d) (x y : V d) : ℝ :=
  inner ℝ (L x) (L y)

theorem q_symm {d : ℕ} (L : LChange d) (x y : V d) :
    Q L x y = Q L y x := by
  exact real_inner_comm _ _

theorem q_add_left {d : ℕ} (L : LChange d) (x y z : V d) :
    Q L (x+y) z = Q L x z + Q L y z := by
  simp [Q, inner_add_left]

theorem q_smul_left {d : ℕ} (L : LChange d) (a : ℝ) (x y : V d) :
    Q L (a • x) y = a * Q L x y := by
  simp [Q, inner_smul_left]

theorem q_sub_left {d : ℕ} (L : LChange d) (x y z : V d) :
    Q L (x-y) z = Q L x z - Q L y z := by
  simp [Q, inner_sub_left]

theorem q_positive {d : ℕ} (L : LChange d) {x : V d} (hx : x ≠ 0) :
    0 < Q L x x := by
  have hL : L x ≠ 0 := fun h => hx (L.injective (h.trans (map_zero L).symm))
  unfold Q
  rw [real_inner_self_eq_norm_sq]
  exact sq_pos_of_pos (norm_pos_iff.mpr hL)

theorem centered_affine {d : ℕ} (A : V d ≃ᵃ[ℝ] V d) (x : V d) :
    A x = A.linear (x - A.symm 0) := by
  have h := A.map_vadd (A.symm 0) (x - A.symm 0)
  simpa only [vadd_eq_add, sub_add_cancel, A.apply_symm_apply, add_zero] using h

theorem locked_displacement {d : ℕ} (A : V d ≃ᵃ[ℝ] V d) (a b : V d) :
    A b - A a = A.linear (b-a) := by
  rw [centered_affine A b, centered_affine A a, ← map_sub]
  congr 1
  abel

theorem lattice_map_forward {d : ℕ} (L : LChange d) (b : B d)
    {v : V d} (hv : v ∈ lattice b) : L v ∈ lattice (b.map L) := by
  unfold lattice at hv ⊢
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
  · rintro _ ⟨i,rfl⟩
    exact Submodule.subset_span ⟨i, by simp⟩
  · rw [map_zero]
    exact Submodule.zero_mem _
  · intro x y _ _ hx hy
    rw [map_add]
    exact Submodule.add_mem _ hx hy
  · intro n x _ hx
    rw [map_zsmul]
    exact Submodule.smul_mem _ n hx

theorem basis_map_back {d : ℕ} (L : LChange d) (b : B d) :
    (b.map L).map L.symm = b := by
  ext i
  simp

theorem lattice_image {d : ℕ} (L : LChange d) (b : B d) :
    L '' lattice b = lattice (b.map L) := by
  ext w
  constructor
  · rintro ⟨v,hv,rfl⟩
    exact lattice_map_forward L b hv
  · intro hw
    have hv := lattice_map_forward L.symm (b.map L) hw
    rw [basis_map_back] at hv
    exact ⟨L.symm w,hv,L.apply_symm_apply w⟩

theorem norm_test {d : ℕ} (x v : V d) :
    ‖x‖ ≤ ‖x-v‖ ↔ 2 * inner ℝ x v ≤ ‖v‖ ^ 2 := by
  rw [← sq_le_sq₀ (norm_nonneg x) (norm_nonneg (x-v)), norm_sub_sq_real]
  constructor <;> intro h <;> linarith

theorem pullback_reading {d : ℕ} (A : V d ≃ᵃ[ℝ] V d) (c x v : V d)
    (hc : ∀ y, A y = A.linear (y-c)) :
    ‖A x‖ ≤ ‖A x - A.linear v‖ ↔
      2 * Q A.linear (x-c) v ≤ Q A.linear v v := by
  rw [norm_test, hc x, Q, Q, real_inner_self_eq_norm_sq]

def voronoiCell {d : ℕ} (b : B d) : Set (V d) :=
  {x | ∀ v ∈ lattice b, ‖x‖ ≤ ‖x-v‖}

def metricCell {d : ℕ} (L : LChange d) (c : V d) (b : B d) : Set (V d) :=
  {x | ∀ v ∈ lattice b, 2 * Q L (x-c) v ≤ Q L v v}

theorem cell_member_iff {d : ℕ} (A : V d ≃ᵃ[ℝ] V d) (c : V d) (b : B d)
    (hc : ∀ y, A y = A.linear (y-c)) (x : V d) :
    x ∈ metricCell A.linear c b ↔ A x ∈ voronoiCell (b.map A.linear) := by
  constructor
  · intro hx w hw
    rw [← lattice_image] at hw
    obtain ⟨v,hv,rfl⟩ := hw
    exact (pullback_reading A c x v hc).mpr (hx v hv)
  · intro hx v hv
    exact (pullback_reading A c x v hc).mp
      (hx (A.linear v) (lattice_map_forward A.linear b hv))

theorem exact_cell_image {d : ℕ} (A : V d ≃ᵃ[ℝ] V d) (c : V d) (b : B d)
    (hc : ∀ y, A y = A.linear (y-c)) :
    A '' metricCell A.linear c b = voronoiCell (b.map A.linear) := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact (cell_member_iff A c b hc x).mp hx
  · intro hy
    refine ⟨A.symm y, (cell_member_iff A c b hc (A.symm y)).mpr ?_, A.apply_symm_apply y⟩
    rwa [A.apply_symm_apply]

noncomputable def centeredChange {d : ℕ} (L : LChange d) (c : V d) :
    V d ≃ᵃ[ℝ] V d :=
  (AffineEquiv.constVAdd ℝ (V d) (-c)).trans L.toAffineEquiv

theorem centered_change_linear {d : ℕ} (L : LChange d) (c : V d) :
    (centeredChange L c).linear = L := by
  ext x
  rfl

theorem centered_change_apply {d : ℕ} (L : LChange d) (c x : V d) :
    centeredChange L c x = L (x-c) := by
  change L (-c+x) = L (x-c)
  congr 1
  abel

/-- Exact existential reformulation, not existence of the required metric. -/
theorem metric_characterization {d : ℕ} (P : Set (V d)) :
    (∃ (A : V d ≃ᵃ[ℝ] V d) (b : B d), A '' P = voronoiCell b) ↔
    (∃ (L : LChange d) (c : V d) (b : B d), P = metricCell L c b) := by
  constructor
  · rintro ⟨A,b,h⟩
    let b' := b.map A.linear.symm
    have hb : b'.map A.linear = b := by
      simpa [b'] using basis_map_back A.linear.symm b
    refine ⟨A.linear,A.symm 0,b', Set.image_injective.mpr A.injective ?_⟩
    rw [h, exact_cell_image A (A.symm 0) b' (centered_affine A), hb]
  · rintro ⟨L,c,b,rfl⟩
    let A := centeredChange L c
    have hL : A.linear = L := centered_change_linear L c
    have hA : ∀ x, A x = A.linear (x-c) := by
      intro x
      rw [hL]
      exact centered_change_apply L c x
    refine ⟨A,b.map L,?_⟩
    have h := exact_cell_image A c b hA
    rwa [hL] at h

def boundary {d : ℕ} (L : LChange d) (c v x : V d) : Prop :=
  2 * Q L (x-c) v = Q L v v

theorem boundary_midpoint {d : ℕ} (L : LChange d) (c v : V d) :
    boundary L c v (c + (1/2 : ℝ) • v) := by
  unfold boundary
  rw [add_sub_cancel_left, q_smul_left]
  ring

theorem boundary_tangent {d : ℕ} (L : LChange d) (c v x y : V d)
    (hx : boundary L c v x) (hy : boundary L c v y) :
    Q L (x-y) v = 0 := by
  have he : x-y = (x-c)-(y-c) := by abel
  rw [he,q_sub_left]
  unfold boundary at hx hy
  linarith

/-- A positive normal scaling gives the identical halfspace reading. -/
theorem scaled_normal_halfspace {d : ℕ} (L : LChange d)
    (p : V d →ₗ[ℝ] ℝ) (c v x : V d) (s : ℝ) (hs : 0 < s)
    (hn : ∀ y, Q L y v = s * p y) :
    2 * Q L (x-c) v ≤ Q L v v ↔ 2 * p (x-c) ≤ p v := by
  rw [hn, hn, show 2 * (s * p (x-c)) = s * (2 * p (x-c)) by ring]
  exact mul_le_mul_iff_right₀ hs

/-- Two claimed facet scalings must be reciprocally compatible. -/
theorem normal_reciprocity {d : ℕ} (L : LChange d)
    (p q : V d →ₗ[ℝ] ℝ) (v w : V d) (s t : ℝ)
    (hp : ∀ y, Q L y v = s * p y)
    (hq : ∀ y, Q L y w = t * q y) :
    s * p w = t * q v := by
  rw [← hp w, ← hq v]
  exact q_symm L w v

#print axioms q_symm
#print axioms q_add_left
#print axioms q_smul_left
#print axioms q_sub_left
#print axioms q_positive
#print axioms centered_affine
#print axioms locked_displacement
#print axioms lattice_map_forward
#print axioms basis_map_back
#print axioms lattice_image
#print axioms norm_test
#print axioms pullback_reading
#print axioms cell_member_iff
#print axioms exact_cell_image
#print axioms centered_change_linear
#print axioms centered_change_apply
#print axioms metric_characterization
#print axioms boundary_midpoint
#print axioms boundary_tangent
#print axioms scaled_normal_halfspace
#print axioms normal_reciprocity
end SignalY.Voronoi.Metric

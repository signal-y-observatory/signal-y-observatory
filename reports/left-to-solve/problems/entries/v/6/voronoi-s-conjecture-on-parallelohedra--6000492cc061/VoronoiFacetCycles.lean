import Mathlib.Data.Real.Basic
import Mathlib.Data.Quot
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The scalar compatibility gate for actual oriented facet data.
M i j = pᵢ(vⱼ). The geometry must separately supply these data and the
cycle conditions. No assertion of positive definiteness is made here. -/
namespace SignalY.Voronoi.FacetCycles

variable {ι : Type*} (M : ι → ι → ℝ)

def Scales (s : ι → ℝ) : Prop :=
  (∀ i, 0 < s i) ∧ ∀ i j, s i * M i j = s j * M j i

def ZeroSymmetry : Prop := ∀ i j, M i j = 0 ↔ M j i = 0

def PositiveRatios : Prop :=
  ∀ i j, M i j ≠ 0 → 0 < M i j / M j i

-- Finite walks retain their exact starting and ending addresses.
inductive Walk : ι → ι → ℝ → Prop where
  | stay (i) : Walk i i 1
  | edge (i j) (h : M i j ≠ 0) : Walk i j (M i j / M j i)
  | join {i j k a b} : Walk i j a → Walk j k b → Walk i k (a * b)

def Closed : Prop := ∀ i r, Walk M i i r → r = 1

theorem zero_of_scales {s} (hs : Scales M s) : ZeroSymmetry M := by
  intro i j
  constructor
  · intro hz
    have h := hs.2 i j
    rw [hz, mul_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (ne_of_gt (hs.1 j))
  · intro hz
    have h := hs.2 i j
    rw [hz, mul_zero] at h
    exact (mul_eq_zero.mp h).resolve_left (ne_of_gt (hs.1 i))

theorem edge_scale {s} (hs : Scales M s) {i j}
    (h : M i j ≠ 0) : s j = s i * (M i j / M j i) := by
  have h' : M j i ≠ 0 := fun hz => h ((zero_of_scales M hs i j).mpr hz)
  rw [← mul_div_assoc]
  apply (eq_div_iff h').2
  exact (hs.2 i j).symm

theorem positive_of_scales {s} (hs : Scales M s) : PositiveRatios M := by
  intro i j h
  have e := edge_scale M hs h
  have hp : 0 < s i * (M i j / M j i) := by rw [← e]; exact hs.1 j
  exact pos_of_mul_pos_right hp (le_of_lt (hs.1 i))

theorem walk_transport {s} (hs : Scales M s) {i j r}
    (w : Walk M i j r) : s j = s i * r := by
  induction w with
  | stay i => simp
  | edge i j h => exact edge_scale M hs h
  | join w₁ w₂ ih₁ ih₂ => rw [ih₂, ih₁, mul_assoc]

theorem closed_of_scales {s} (hs : Scales M s) : Closed M := by
  intro i r w
  have h := walk_transport M hs w
  apply mul_left_cancel₀ (ne_of_gt (hs.1 i))
  rw [mul_one]
  exact h.symm

theorem walk_pos (hp : PositiveRatios M) {i j r}
    (w : Walk M i j r) : 0 < r := by
  induction w with
  | stay i => exact zero_lt_one
  | edge i j h => exact hp i j h
  | join w₁ w₂ ih₁ ih₂ => exact mul_pos ih₁ ih₂

theorem reverse_walk (hz : ZeroSymmetry M) {i j r}
    (w : Walk M i j r) : Walk M j i r⁻¹ := by
  induction w with
  | stay i => simpa using (Walk.stay (M := M) i)
  | edge i j h =>
    have h' : M j i ≠ 0 := fun hh => h ((hz i j).mpr hh)
    simpa only [inv_div] using (Walk.edge (M := M) j i h')
  | join w₁ w₂ ih₁ ih₂ =>
    simpa only [mul_inv_rev] using (Walk.join ih₂ ih₁)

theorem path_independent (hz : ZeroSymmetry M) (hp : PositiveRatios M)
    (hc : Closed M) {i j a b} (w₁ : Walk M i j a) (w₂ : Walk M i j b) : a = b := by
  have e := hc i (a * b⁻¹) (Walk.join w₁ (reverse_walk M hz w₂))
  have hb : b ≠ 0 := ne_of_gt (walk_pos M hp w₂)
  have eq := congrArg (fun x : ℝ => x * b) e
  simpa [mul_assoc, inv_mul_cancel₀ hb] using eq

def Reach (i j : ι) : Prop := ∃ r, Walk M i j r

def reachSetoid (hz : ZeroSymmetry M) : Setoid ι where
  r := Reach M
  iseqv := ⟨fun i => ⟨1, Walk.stay i⟩,
    fun ⟨r,w⟩ => ⟨r⁻¹, reverse_walk M hz w⟩,
    fun ⟨a,w₁⟩ ⟨b,w₂⟩ => ⟨a*b, Walk.join w₁ w₂⟩⟩

-- Choose a common root for each actual connected component.
noncomputable def root (hz : ZeroSymmetry M) (i : ι) : ι :=
  (Quotient.mk (reachSetoid M hz) i).out

theorem root_reaches (hz : ZeroSymmetry M) (i : ι) :
    Reach M (root M hz i) i := by
  let S := reachSetoid M hz
  change S.r (Quotient.mk S i).out i
  exact Quotient.exact (Quotient.out_eq (Quotient.mk S i))

theorem root_edge_eq (hz : ZeroSymmetry M) {i j} (h : M i j ≠ 0) :
    root M hz i = root M hz j := by
  let S := reachSetoid M hz
  have e : Quotient.mk S i = Quotient.mk S j :=
    Quotient.sound (show Reach M i j from ⟨_, Walk.edge i j h⟩)
  exact congrArg Quotient.out e

noncomputable def recovered (hz : ZeroSymmetry M) (i : ι) : ℝ :=
  Classical.choose (root_reaches M hz i)

theorem recovered_walk (hz : ZeroSymmetry M) (i : ι) :
    Walk M (root M hz i) i (recovered M hz i) :=
  Classical.choose_spec (root_reaches M hz i)

theorem recovered_positive (hz : ZeroSymmetry M) (hp : PositiveRatios M) (i : ι) :
    0 < recovered M hz i := walk_pos M hp (recovered_walk M hz i)

theorem recovered_edge (hz : ZeroSymmetry M) (hp : PositiveRatios M)
    (hc : Closed M) {i j} (h : M i j ≠ 0) :
    recovered M hz j = recovered M hz i * (M i j / M j i) := by
  have w := Walk.join (recovered_walk M hz i) (Walk.edge (M := M) i j h)
  rw [root_edge_eq M hz h] at w
  exact path_independent M hz hp hc (recovered_walk M hz j) w

theorem recovered_scales (hz : ZeroSymmetry M) (hp : PositiveRatios M)
    (hc : Closed M) : Scales M (recovered M hz) := by
  refine ⟨recovered_positive M hz hp, ?_⟩
  intro i j
  by_cases h : M i j = 0
  · rw [h, (hz i j).mp h, mul_zero, mul_zero]
  · have h' := fun hh : M j i = 0 => h ((hz i j).mpr hh)
    have e := recovered_edge M hz hp hc h
    rw [e]
    field_simp

theorem exact_cycle_criterion :
    (∃ s, Scales M s) ↔ ZeroSymmetry M ∧ PositiveRatios M ∧ Closed M := by
  constructor
  · rintro ⟨s,hs⟩
    exact ⟨zero_of_scales M hs, positive_of_scales M hs, closed_of_scales M hs⟩
  · rintro ⟨hz,hp,hc⟩
    exact ⟨recovered M hz, recovered_scales M hz hp hc⟩

theorem same_component_scale {s t} (hs : Scales M s) (ht : Scales M t)
    {i j r} (w : Walk M i j r) : s j * t i = t j * s i := by
  rw [walk_transport M hs w, walk_transport M ht w]
  ring

-- A three-facet algebraic obstruction: a nonunit product cannot be repaired by rescaling.
theorem triangle_obstruction {i j k} (hij : M i j ≠ 0)
    (hjk : M j k ≠ 0) (hki : M k i ≠ 0)
    (hbad : (M i j / M j i) * (M j k / M k j) * (M k i / M i k) ≠ 1) :
    ¬ ∃ s, Scales M s := by
  rintro ⟨s,hs⟩
  exact hbad (closed_of_scales M hs i _ (Walk.join (Walk.join (Walk.edge i j hij) (Walk.edge j k hjk)) (Walk.edge k i hki)))

-- Use the actual normal evaluations on the original facet displacements.
theorem from_symmetric_form {V : Type*} {v : ι → V} {p : ι → V → ℝ}
    (Q : V → V → ℝ) (symm : ∀ a b, Q a b = Q b a)
    (s : ι → ℝ) (hs : ∀ i, 0 < s i)
    (hmatches : ∀ i y, Q y (v i) = s i * p i y) :
    Scales (fun i j => p i (v j)) s := by
  refine ⟨hs, ?_⟩
  intro i j
  calc
    s i * p i (v j) = Q (v j) (v i) := (hmatches i (v j)).symm
    _ = Q (v i) (v j) := symm _ _
    _ = s j * p j (v i) := hmatches j (v i)

theorem root_normalized (hz : ZeroSymmetry M) (hc : Closed M)
    (i : ι) (hi : root M hz i = i) : recovered M hz i = 1 := by
  have w := recovered_walk M hz i
  rw [hi] at w
  exact hc i _ w

theorem root_idempotent (hz : ZeroSymmetry M) (i : ι) :
    root M hz (root M hz i) = root M hz i := by
  let S := reachSetoid M hz
  have e : Quotient.mk S (root M hz i) = Quotient.mk S i :=
    Quotient.sound (show Reach M (root M hz i) i from root_reaches M hz i)
  exact congrArg Quotient.out e

theorem recovered_root (hz : ZeroSymmetry M) (hc : Closed M) (i : ι) :
    recovered M hz (root M hz i) = 1 :=
  root_normalized M hz hc _ (root_idempotent M hz i)

#print axioms zero_of_scales
#print axioms edge_scale
#print axioms positive_of_scales
#print axioms walk_transport
#print axioms closed_of_scales
#print axioms reverse_walk
#print axioms path_independent
#print axioms root_reaches
#print axioms root_edge_eq
#print axioms recovered_walk
#print axioms recovered_edge
#print axioms recovered_scales
#print axioms exact_cycle_criterion
#print axioms same_component_scale
#print axioms triangle_obstruction
#print axioms from_symmetric_form
#print axioms root_normalized
#print axioms root_idempotent
#print axioms recovered_root

end SignalY.Voronoi.FacetCycles

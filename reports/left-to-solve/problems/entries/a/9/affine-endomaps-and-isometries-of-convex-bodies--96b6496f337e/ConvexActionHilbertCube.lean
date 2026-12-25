import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Algebra.ConstMulAction
import ConvexActionUniformity

open Set Filter
open scoped Topology
noncomputable section
namespace ConvexAction.HilbertCube

abbrev H := lp (fun _ : ℕ => ℝ) 2
abbrev Interval := Set.Icc (0 : ℝ) 1
abbrev C := ℕ → Interval

local instance : CompactSpace Interval := isCompact_iff_compactSpace.mp isCompact_Icc

def radius (n : ℕ) : ℝ := (1 / 2) ^ n

theorem radius_pos (n : ℕ) : 0 < radius n := by
  unfold radius
  positivity

theorem radius_summable : Summable radius := summable_geometric_two

def term (x : C) (n : ℕ) : H :=
  lp.single 2 n (radius n * (x n : ℝ))

theorem term_bound (x : C) (n : ℕ) : ‖term x n‖ ≤ radius n := by
  rw [term, lp.norm_single (by norm_num), Real.norm_eq_abs, abs_of_nonneg]
  · exact mul_le_of_le_one_right (radius_pos n).le (x n).property.2
  · exact mul_nonneg (radius_pos n).le (x n).property.1

def embed (x : C) : H := ∑' n, term x n

theorem embed_coord (x : C) (i : ℕ) : embed x i = radius i * (x i : ℝ) := by
  let eval : H →L[ℝ] ℝ := lp.evalCLM ℝ (fun _ : ℕ => ℝ) 2 i
  change eval (∑' n, term x n) = _
  rw [eval.map_tsum (radius_summable.of_norm_bounded (term_bound x))]
  rw [tsum_eq_single i]
  · change lp.single (E := fun _ : ℕ => ℝ) 2 i (radius i * (x i : ℝ)) i = _
    exact lp.single_apply_self 2 i _
  · intro j hj
    change lp.single (E := fun _ : ℕ => ℝ) 2 j (radius j * (x j : ℝ)) i = 0
    exact lp.single_apply_ne 2 j _ (Ne.symm hj)

theorem embed_continuous : Continuous embed := by
  refine continuous_tsum (u := radius) (f := fun n x => term x n) ?_ radius_summable ?_
  · intro n
    change Continuous (fun x : C => (lp.singleContinuousLinearMap (𝕜 := ℝ)
        (E := fun _ : ℕ => ℝ) (p := 2) n) (radius n * (x n : ℝ)))
    exact (ContinuousLinearMap.continuous _).comp
      (continuous_const.mul (continuous_subtype_val.comp (continuous_apply n)))
  · intro n x
    exact term_bound x n

theorem embed_injective : Function.Injective embed := by
  intro x y h
  funext i
  apply Subtype.ext
  have he := congrArg (fun v : H => v i) h
  rw [embed_coord, embed_coord] at he
  exact mul_left_cancel₀ (radius_pos i).ne' he

def body : Set H := range embed
abbrev B := ↥body

theorem compact_body : IsCompact body := isCompact_range embed_continuous

/-- Exact membership is the original coordinate box, not only a dense subset. -/
theorem body_mem_iff (v : H) : v ∈ body ↔ ∀ i, 0 ≤ v i ∧ v i ≤ radius i := by
  constructor
  · rintro ⟨x, rfl⟩ i
    rw [embed_coord]
    exact ⟨mul_nonneg (radius_pos i).le (x i).property.1,
      mul_le_of_le_one_right (radius_pos i).le (x i).property.2⟩
  · intro hv
    let x : C := fun i => ⟨v i / radius i, div_nonneg (hv i).1 (radius_pos i).le,
      (div_le_iff₀ (radius_pos i)).2 (by simpa using (hv i).2)⟩
    refine ⟨x, lp.ext ?_⟩
    funext i
    rw [embed_coord]
    change radius i * (v i / radius i) = v i
    field_simp [(radius_pos i).ne']

theorem convex_body : Convex ℝ body := by
  intro x hx y hy a b ha hb hab
  rw [body_mem_iff] at hx hy ⊢
  intro i
  change 0 ≤ a * x i + b * y i ∧ a * x i + b * y i ≤ radius i
  refine ⟨add_nonneg (mul_nonneg ha (hx i).1) (mul_nonneg hb (hy i).1), ?_⟩
  calc
    a * x i + b * y i ≤ a * radius i + b * radius i :=
      add_le_add (mul_le_mul_of_nonneg_left (hx i).2 ha) (mul_le_mul_of_nonneg_left (hy i).2 hb)
    _ = radius i := by rw [← add_mul, hab, one_mul]

def chart : C ≃ₜ B :=
  (show Continuous (Equiv.ofInjective embed embed_injective) from
    embed_continuous.subtype_mk _).homeoOfEquivCompactToT2

theorem chart_coord (x : C) (i : ℕ) : (chart x : H) i = radius i * (x i : ℝ) :=
  embed_coord x i

def permute (g : Equiv.Perm ℕ) (x : C) : C := fun i => x ((g⁻¹) i)

instance : MulAction (Equiv.Perm ℕ) B where
  smul g x := chart (permute g (chart.symm x))
  one_smul x := by
    change chart (permute 1 (chart.symm x)) = x
    have h : permute 1 (chart.symm x) = chart.symm x := by funext i; rfl
    rw [h, chart.apply_symm_apply]
  mul_smul g h x := by
    change chart (permute (g*h) (chart.symm x)) =
      chart (permute g (chart.symm (chart (permute h (chart.symm x)))))
    rw [chart.symm_apply_apply]
    rfl

theorem continuous_permute (g : Equiv.Perm ℕ) : Continuous (permute g) :=
  continuous_pi (fun i => continuous_apply ((g⁻¹) i))

instance : ContinuousConstSMul (Equiv.Perm ℕ) B where
  continuous_const_smul g := chart.continuous.comp
    ((continuous_permute g).comp chart.symm.continuous)

theorem action_coordinate (g : Equiv.Perm ℕ) (x : B) (i : ℕ) :
    ((g • x : B) : H) i = radius i / radius ((g⁻¹) i) * (x : H) ((g⁻¹) i) := by
  change (chart (permute g (chart.symm x)) : H) i = _
  rw [chart_coord]
  have h := chart_coord (chart.symm x) ((g⁻¹) i)
  rw [chart.apply_symm_apply] at h
  change radius i * (chart.symm x ((g⁻¹) i) : ℝ) = _
  rw [h, ← mul_assoc, div_mul_cancel₀ _ (radius_pos ((g⁻¹) i)).ne']

theorem action_affine (g : Equiv.Perm ℕ) (x y z : B) (a b : ℝ)
    (_ha : 0 ≤ a) (_hb : 0 ≤ b) (_hab : a+b=1)
    (hz : (z : H) = a • (x : H) + b • (y : H)) :
    ((g • z : B) : H) = a • ((g • x : B) : H) + b • ((g • y : B) : H) := by
  apply lp.ext
  funext i
  change ((g • z : B) : H) i = a * ((g • x : B) : H) i + b * ((g • y : B) : H) i
  rw [action_coordinate, action_coordinate, action_coordinate, hz]
  change _ * (a * (x : H) ((g⁻¹) i) + b * (y : H) ((g⁻¹) i)) = _
  ring

def zeroCoord : C := fun _ => ⟨0, by norm_num⟩
def unitCoord (n : ℕ) : C := fun i => ⟨if i = n then 1 else 0, by split <;> norm_num⟩
def origin : B := chart zeroCoord
def vertex (n : ℕ) : B := chart (unitCoord n)

theorem origin_value : (origin : H) = 0 := by
  apply lp.ext
  funext i
  change (chart zeroCoord : H) i = 0
  rw [chart_coord]
  simp [zeroCoord]

theorem vertex_value (n : ℕ) : (vertex n : H) = lp.single 2 n (radius n) := by
  apply lp.ext
  funext i
  change (chart (unitCoord n) : H) i = _
  rw [chart_coord]
  by_cases h : i = n
  · subst i
    simp [unitCoord]
  · simp [unitCoord, h]

theorem vertex_distance (n : ℕ) : dist (vertex n) origin = radius n := by
  change dist (vertex n : H) (origin : H) = radius n
  rw [vertex_value, origin_value, dist_zero_right, lp.norm_single (by norm_num),
    Real.norm_eq_abs, abs_of_pos (radius_pos n)]

theorem origin_fixed (g : Equiv.Perm ℕ) : g • origin = origin := by
  change chart (permute g (chart.symm (chart zeroCoord))) = chart zeroCoord
  rw [chart.symm_apply_apply]
  rfl

theorem swap_vertex (n : ℕ) : (Equiv.swap 0 n) • vertex n = vertex 0 := by
  change chart (permute (Equiv.swap 0 n) (chart.symm (chart (unitCoord n)))) =
    chart (unitCoord 0)
  rw [chart.symm_apply_apply]
  congr 1
  funext i
  apply Subtype.ext
  change (if (Equiv.swap 0 n)⁻¹ i = n then (1 : ℝ) else 0) =
    (if i = 0 then 1 else 0)
  have h : (Equiv.swap 0 n)⁻¹ i = n ↔ i = 0 := by
    constructor
    · intro h
      have he := congrArg (Equiv.swap 0 n) h
      simpa [Equiv.swap_apply_right] using he
    · intro h
      subst i
      simp
  simp only [h]

theorem separated_pairs :
    ∃ ε > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ (g : Equiv.Perm ℕ) (x y : B),
      dist x y < δ ∧ ε ≤ dist (g • x) (g • y) := by
  refine ⟨1, zero_lt_one, ?_⟩
  intro δ hδ
  have ht : Tendsto radius atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨n, hn⟩ := ((tendsto_order.1 ht).2 δ hδ).exists
  refine ⟨Equiv.swap 0 n, vertex n, origin, ?_, ?_⟩
  · rwa [vertex_distance]
  · rw [swap_vertex, origin_fixed, vertex_distance]
    simp [radius]

/-- Even a non-affine continuous injective isometric realization is impossible. -/
theorem cube_obstruction (Y : Type*) [MetricSpace Y] :
    ¬ ∃ e : B → Y, Continuous e ∧ Function.Injective e ∧
      (∀ (g : Equiv.Perm ℕ) x y, dist (e (g • x)) (e (g • y)) = dist (e x) (e y)) := by
  let : CompactSpace B := isCompact_iff_compactSpace.mp compact_body
  exact ConvexAction.separated_pairs_obstruction (fun g : Equiv.Perm ℕ => (g • · : B → B)) separated_pairs

#print axioms radius_pos
#print axioms radius_summable
#print axioms term_bound
#print axioms embed_coord
#print axioms embed_continuous
#print axioms embed_injective
#print axioms compact_body
#print axioms body_mem_iff
#print axioms convex_body
#print axioms chart_coord
#print axioms continuous_permute
#print axioms action_coordinate
#print axioms action_affine
#print axioms origin_value
#print axioms vertex_value
#print axioms vertex_distance
#print axioms origin_fixed
#print axioms swap_vertex
#print axioms separated_pairs
#print axioms cube_obstruction
end ConvexAction.HilbertCube

import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Finite boundary-moment reconstruction. The affine identity on a simplex,
the cancellation of paired internal faces, and the centrally symmetric outer
facet moments are separated from the geometric triangulation/measure inputs.
A positive reciprocal scaling and a positive facet identity imply positivity. -/
namespace SignalY.Voronoi.FacetMoment

open scoped BigOperators
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
abbrev Normal (V : Type*) [AddCommGroup V] [Module ℝ V] := V →ₗ[ℝ] ℝ
abbrev Form (V : Type*) [AddCommGroup V] [Module ℝ V] := V →ₗ[ℝ] Normal V

section Simplex
variable {ι : Type*} [Fintype ι]

-- Linear barycentric parts are obtained by subtracting the origin reading.
theorem barycentric_derivatives (a : ι → V) (l : ι → Normal V) (t : ι → ℝ)
    (hunit : ∀ x, ∑ i, (t i + l i x) = 1)
    (hrep : ∀ x, ∑ i, (t i + l i x) • a i = x) :
    (∀ x, ∑ i, l i x = 0) ∧ (∀ x, ∑ i, l i x • a i = x) := by
  have h0 : ∑ i, t i = 1 := by simpa using hunit (0 : V)
  have hm : ∑ i, t i • a i = 0 := by simpa using hrep (0 : V)
  constructor
  · intro x
    have h := hunit x
    rw [Finset.sum_add_distrib, h0] at h
    exact add_left_cancel (h.trans (add_zero (1 : ℝ)).symm)
  · intro x
    have h := hrep x
    simp only [add_smul, Finset.sum_add_distrib, hm, zero_add] at h
    exact h

-- For a d-simplex: l_i is the linear part of barycentric coordinate i,
-- c_i is the centroid of its opposite (d−1)-face.
theorem simplex_boundary_moment (a : ι → V) (l : ι → Normal V)
    (d vol : ℝ) (hd : d ≠ 0)
    (hz : ∀ x, ∑ i, l i x = 0)
    (hr : ∀ x, ∑ i, l i x • a i = x)
    (x : V) :
    (∑ i, (-(d * vol) * l i x) • (d⁻¹ • ((∑ j, a j) - a i))) = vol • x := by
  calc
    _ = ∑ i, (-vol) • (l i x • ((∑ j, a j) - a i)) := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [smul_smul]
      congr 1
      field_simp
    _ = (-vol) • ((∑ i, l i x • (∑ j, a j)) - ∑ i, l i x • a i) := by
      rw [← Finset.sum_sub_distrib, Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [smul_sub]
    _ = vol • x := by
      rw [← Finset.sum_smul, hz x, zero_smul, hr x, zero_sub, smul_neg, neg_smul, neg_neg]

end Simplex

section Reflection
variable {κ : Type*} [Fintype κ]

theorem reflected_moment (σ : κ ≃ κ) (mass : κ → ℝ) (c : κ → V) (v : V)
    (hm : ∀ i, mass (σ i) = mass i)
    (hc : ∀ i, c (σ i) = v - c i) :
    (∑ i, mass i • c i) = ((∑ i, mass i) / 2) • v := by
  have he : (∑ i, mass i • c i) = ∑ i, mass i • (v - c i) := by
    calc
      _ = ∑ i, mass (σ i) • c (σ i) := (Equiv.sum_comp σ (fun i => mass i • c i)).symm
      _ = _ := by simp only [hm, hc]
  simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul] at he
  have ht : (2 : ℝ) • (∑ i, mass i • c i) = (∑ i, mass i) • v := by
    rw [two_smul]
    exact eq_sub_iff_add_eq.mp he
  calc
    _ = (1 / 2 : ℝ) • ((2 : ℝ) • (∑ i, mass i • c i)) := by rw [smul_smul]; norm_num
    _ = _ := by rw [ht, smul_smul]; congr 1; ring

theorem paired_internal_zero (σ : κ ≃ κ) (f : κ → V)
    (h : ∀ i, f (σ i) = -f i) : ∑ i, f i = 0 := by
  have he : (∑ i, f i) = -(∑ i, f i) := by
    calc
      _ = ∑ i, f (σ i) := (Equiv.sum_comp σ f).symm
      _ = _ := by simp [h]
  have ht : (2 : ℝ) • (∑ i, f i) = 0 := by
    rw [two_smul]
    calc
      _ = (∑ i, f i) + -(∑ i, f i) := congrArg (fun z => (∑ i, f i) + z) he
      _ = 0 := add_neg_cancel _
  calc
    _ = (1 / 2 : ℝ) • ((2 : ℝ) • (∑ i, f i)) := by rw [smul_smul]; norm_num
    _ = 0 := by rw [ht, smul_zero]

end Reflection

section Assembly
variable {τ κ ι : Type*} [Fintype τ] [Fintype κ] [Fintype ι]

-- The exact partition of all oriented simplex faces is an explicit geometric input.
-- Interior contributions pair with opposite orientation; grouped exterior moments
-- are actual moments of the original facets.
theorem assemble_boundary (vol : τ → ℝ) (localMoment : τ → V → V)
    (internal : κ → V → V) (σ : κ ≃ κ)
    (p : ι → Normal V) (moment : ι → V)
    (hlocal : ∀ t x, localMoment t x = vol t • x)
    (hpair : ∀ i x, internal (σ i) x = -internal i x)
    (hpartition : ∀ x, (∑ t, localMoment t x) =
      (∑ i, p i x • moment i) + ∑ i, internal i x)
    (x : V) :
    (∑ i, p i x • moment i) = (∑ t, vol t) • x := by
  have hzero := paired_internal_zero σ (fun i => internal i x) (fun i => hpair i x)
  have he := hpartition x
  rw [hzero, add_zero] at he
  rw [← he]
  simp only [hlocal, Finset.sum_smul]

end Assembly

section Positive
variable {ι : Type*} [Fintype ι]

def Identity (v : ι → V) (p : ι → Normal V) (w : ι → ℝ) : Prop :=
  ∀ x, ∑ i, (w i * p i x) • v i = x

noncomputable def weight (vol : ℝ) (area : ι → ℝ) (i : ι) : ℝ :=
  area i / (2 * vol)

omit [Fintype ι] in
theorem positive_weight {vol : ℝ} (area : ι → ℝ) (hv : 0 < vol)
    (ha : ∀ i, 0 < area i) (i : ι) : 0 < weight vol area i :=
  div_pos (ha i) (mul_pos (by norm_num) hv)

-- For all oriented outer facets, centroid relative to tile center is v_i/2,
-- and the boundary moment is area_i times that centroid.
theorem normalize_moment (v : ι → V) (p : ι → Normal V) (area : ι → ℝ) (vol : ℝ)
    (hv : 0 < vol)
    (hm : ∀ x, (∑ i, p i x • ((area i / 2) • v i)) = vol • x) :
    Identity v p (weight vol area) := by
  intro x
  have h := congrArg (fun z : V => vol⁻¹ • z) (hm x)
  rw [smul_smul, inv_mul_cancel₀ (ne_of_gt hv), one_smul, Finset.smul_sum] at h
  calc
    _ = ∑ i, vol⁻¹ • (p i x • ((area i / 2) • v i)) := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [smul_smul, weight]
      congr 1
      field_simp
    _ = x := h

theorem identity_separates (v : ι → V) (p : ι → Normal V) (w : ι → ℝ)
    (hi : Identity v p w) {x : V} (hx : x ≠ 0) :
    ∃ i, p i x ≠ 0 := by
  by_contra! hh
  apply hx
  rw [← hi x]
  simp [hh]

theorem energy_identity (v : ι → V) (p : ι → Normal V) (w s : ι → ℝ)
    (Q : Form V) (hi : Identity v p w)
    (hq : ∀ i x, Q (v i) x = s i * p i x) (x : V) :
    Q x x = ∑ i, (w i * s i) * (p i x)^2 := by
  calc
    Q x x = Q (∑ i, (w i * p i x) • v i) x := by rw [hi x]
    _ = _ := by
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, hq, smul_eq_mul]
      apply Finset.sum_congr rfl
      intro i _
      ring

theorem positive_definite (v : ι → V) (p : ι → Normal V) (w s : ι → ℝ)
    (Q : Form V) (hi : Identity v p w) (hw : ∀ i, 0 < w i) (hs : ∀ i, 0 < s i)
    (hq : ∀ i x, Q (v i) x = s i * p i x) (x : V) (hx : x ≠ 0) : 0 < Q x x := by
  rw [energy_identity v p w s Q hi hq]
  obtain ⟨i, hn⟩ := identity_separates v p w hi hx
  apply Finset.sum_pos'
  · intro j _
    exact mul_nonneg (le_of_lt (mul_pos (hw j) (hs j))) (sq_nonneg _)
  · exact ⟨i, Finset.mem_univ i, mul_pos (mul_pos (hw i) (hs i)) (sq_pos_of_ne_zero hn)⟩

-- The facet moment and positive scales certify one positive metric on the original carrier.
theorem positive_from_boundary_moment (v : ι → V) (p : ι → Normal V)
    (area s : ι → ℝ) (vol : ℝ) (Q : Form V)
    (hv : 0 < vol) (ha : ∀ i, 0 < area i) (hs : ∀ i, 0 < s i)
    (hm : ∀ x, (∑ i, p i x • ((area i / 2) • v i)) = vol • x)
    (hq : ∀ i x, Q (v i) x = s i * p i x) :
    ∀ x : V, x ≠ 0 → 0 < Q x x :=
  positive_definite v p (weight vol area) s Q (normalize_moment v p area vol hv hm)
    (positive_weight area hv ha) hs hq

-- Paired exterior pieces recover the facet-centered moment with its actual mass.
theorem positive_from_reflected_boundary {κ : Type*} [Fintype κ]
    (v : ι → V) (p : ι → Normal V)
    (mass : ι → κ → ℝ) (c : ι → κ → V) (σ : ι → κ ≃ κ)
    (s : ι → ℝ) (vol : ℝ) (Q : Form V) (hv : 0 < vol)
    (ha : ∀ i, 0 < ∑ k, mass i k) (hs : ∀ i, 0 < s i)
    (hpairMass : ∀ i k, mass i (σ i k) = mass i k)
    (hpairCenter : ∀ i k, c i (σ i k) = v i - c i k)
    (hm : ∀ x, (∑ i, p i x • (∑ k, mass i k • c i k)) = vol • x)
    (hq : ∀ i x, Q (v i) x = s i * p i x) :
    ∀ x : V, x ≠ 0 → 0 < Q x x := by
  have hcent : ∀ i, (∑ k, mass i k • c i k) = ((∑ k, mass i k) / 2) • v i :=
    fun i => reflected_moment (σ i) (mass i) (c i) (v i) (hpairMass i) (hpairCenter i)
  apply positive_from_boundary_moment v p (fun i => ∑ k, mass i k) s vol Q hv ha hs ?_ hq
  intro x
  simpa only [hcent] using hm x

end Positive

#print axioms barycentric_derivatives
#print axioms simplex_boundary_moment
#print axioms reflected_moment
#print axioms paired_internal_zero
#print axioms assemble_boundary
#print axioms positive_weight
#print axioms normalize_moment
#print axioms identity_separates
#print axioms energy_identity
#print axioms positive_definite
#print axioms positive_from_boundary_moment
#print axioms positive_from_reflected_boundary

end SignalY.Voronoi.FacetMoment

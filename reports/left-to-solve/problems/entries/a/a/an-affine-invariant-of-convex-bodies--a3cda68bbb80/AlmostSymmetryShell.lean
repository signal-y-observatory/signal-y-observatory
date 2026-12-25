import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Algebra.Module.Basic

open Set MeasureTheory
open scoped Pointwise ENNReal
noncomputable section
namespace AlmostSymmetry

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The two inclusions of the original pointed-body question. -/
def shell (K : Set V) (lam : ℝ) (T : V ≃ₗ[ℝ] V) : Prop :=
  lam⁻¹ • K ⊆ T '' K ∧ T '' K ⊆ lam • K

/-- Both actual directions must stay within the same enlarged body. -/
def bounds (K : Set V) (lam : ℝ) (T : V ≃ₗ[ℝ] V) : Prop :=
  ∀ x ∈ K, lam⁻¹ • T x ∈ K ∧ lam⁻¹ • T.symm x ∈ K

theorem mem_dilate_iff {K : Set V} {lam : ℝ} (hlam : lam ≠ 0) (x : V) :
    x ∈ lam • K ↔ lam⁻¹ • x ∈ K := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa [smul_smul, hlam] using hy
  · intro h
    exact ⟨lam⁻¹ • x, h, by simp [smul_smul, hlam]⟩

theorem shell_iff_bounds {K : Set V} {lam : ℝ} (hlam : lam ≠ 0) (T : V ≃ₗ[ℝ] V) :
    shell K lam T ↔ bounds K lam T := by
  constructor
  · intro h x hx
    refine ⟨(mem_dilate_iff hlam _).mp (h.2 ⟨x, hx, rfl⟩), ?_⟩
    obtain ⟨y, hy, hy'⟩ := h.1 ⟨x, hx, rfl⟩
    change T y = lam⁻¹ • x at hy'
    have heq : lam⁻¹ • T.symm x = y := by
      rw [← map_smul, ← hy', T.symm_apply_apply]
    rwa [heq]
  · intro h
    constructor
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨lam⁻¹ • T.symm x, (h x hx).2, by rw [map_smul, T.apply_symm_apply]⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact (mem_dilate_iff hlam _).mpr (h x hx).1

theorem inverse_shell {K : Set V} {lam : ℝ} (hlam : lam ≠ 0) (T : V ≃ₗ[ℝ] V) :
    shell K lam T.symm ↔ shell K lam T := by
  rw [shell_iff_bounds hlam, shell_iff_bounds hlam]
  exact ⟨fun h x hx => ⟨(h x hx).2, (h x hx).1⟩,
    fun h x hx => ⟨(h x hx).2, (h x hx).1⟩⟩

/-- Independent invertible changes of coordinates conjugate both movements.
Transport from K to S(K) is S T S⁻¹, not S⁻¹ T S. -/
def conjugate (S T : V ≃ₗ[ℝ] V) : V ≃ₗ[ℝ] V :=
  S.symm.trans (T.trans S)

theorem conjugate_shell (K : Set V) {lam : ℝ} (hlam : lam ≠ 0)
    (S T : V ≃ₗ[ℝ] V) :
    shell (S '' K) lam (conjugate S T) ↔ shell K lam T := by
  rw [shell_iff_bounds hlam, shell_iff_bounds hlam]
  constructor
  · intro h x hx
    have h' := h (S x) ⟨x, hx, rfl⟩
    change lam⁻¹ • S (T (S.symm (S x))) ∈ S '' K ∧
      lam⁻¹ • S (T.symm (S.symm (S x))) ∈ S '' K at h'
    simp only [S.symm_apply_apply] at h'
    have h1 : S (lam⁻¹ • T x) ∈ S '' K := by simpa only [map_smul] using h'.1
    have h2 : S (lam⁻¹ • T.symm x) ∈ S '' K := by simpa only [map_smul] using h'.2
    exact ⟨S.injective.mem_set_image.mp h1, S.injective.mem_set_image.mp h2⟩
  · intro h u hu
    obtain ⟨x, hx, rfl⟩ := hu
    change lam⁻¹ • S (T (S.symm (S x))) ∈ S '' K ∧
      lam⁻¹ • S (T.symm (S.symm (S x))) ∈ S '' K
    simp only [S.symm_apply_apply]
    exact ⟨⟨_, (h x hx).1, map_smul S _ _⟩, ⟨_, (h x hx).2, map_smul S _ _⟩⟩

theorem conjugate_recovery (S T : V ≃ₗ[ℝ] V) :
    conjugate S.symm (conjugate S T) = T := by
  ext x
  change S.symm (S (T (S.symm (S x)))) = T x
  simp

theorem compose_shell {K : Set V} {lam mu : ℝ} (hlam : lam ≠ 0) (hmu : mu ≠ 0)
    {T U : V ≃ₗ[ℝ] V} (hT : shell K lam T) (hU : shell K mu U) :
    shell K (lam * mu) (T.trans U) := by
  rw [shell_iff_bounds (mul_ne_zero hlam hmu)]
  rw [shell_iff_bounds hlam] at hT
  rw [shell_iff_bounds hmu] at hU
  intro x hx
  have h1 := (hU (lam⁻¹ • T x) (hT x hx).1).1
  have h2 := (hT (mu⁻¹ • U.symm x) (hU x hx).2).2
  constructor
  · change (lam*mu)⁻¹ • U (T x) ∈ K
    simpa [map_smul, smul_smul, mul_inv_rev, mul_comm] using h1
  · change (lam*mu)⁻¹ • T.symm (U.symm x) ∈ K
    simpa [map_smul, smul_smul, mul_inv_rev, mul_comm] using h2

/-- The core retains original points only when their negatives are also present. -/
def core (K : Set V) : Set V := {x | x ∈ K ∧ -x ∈ K}

theorem shell_core {K : Set V} {lam : ℝ} (hlam : lam ≠ 0)
    {T : V ≃ₗ[ℝ] V} (hT : shell K lam T) : shell (core K) lam T := by
  rw [shell_iff_bounds hlam] at hT ⊢
  intro x hx
  obtain ⟨h1,h2⟩ := hT x hx.1
  obtain ⟨h3,h4⟩ := hT (-x) hx.2
  exact ⟨⟨h1, by simpa [smul_neg] using h3⟩,
    ⟨h2, by simpa [smul_neg] using h4⟩⟩

theorem shell_mono {K : Set V} (hc : Convex ℝ K) (h0 : 0 ∈ K)
    {lam mu : ℝ} (hlam : 0 < lam) (hmu : lam ≤ mu)
    {T : V ≃ₗ[ℝ] V} (hT : shell K lam T) :
    shell K mu T := by
  have hm : 0 < mu := lt_of_lt_of_le hlam hmu
  rw [shell_iff_bounds hlam.ne'] at hT
  rw [shell_iff_bounds hm.ne']
  have hscale : (lam / mu) * lam⁻¹ = mu⁻¹ := by field_simp [hlam.ne', hm.ne']
  have hratio0 : 0 ≤ lam / mu := div_nonneg hlam.le hm.le
  have hratio1 : lam / mu ≤ 1 := (div_le_one hm).2 hmu
  intro x hx
  have h1 := hc.smul_mem_of_zero_mem h0 (hT x hx).1 ⟨hratio0, hratio1⟩
  have h2 := hc.smul_mem_of_zero_mem h0 (hT x hx).2 ⟨hratio0, hratio1⟩
  simpa only [smul_smul, hscale] using And.intro h1 h2

/-- Transfer a pointed body through x ↦ q + S(x − p), then center at q.
This recovers exactly the original centered coordinates. -/
theorem centered_transport (K : Set V) (p q : V) (S : V ≃ₗ[ℝ] V) :
    (fun y : V => y-q) '' ((fun x : V => q + S (x-p)) '' K) =
      S '' ((fun x : V => x-p) '' K) := by
  rw [Set.image_image, Set.image_image]
  congr 1
  funext x
  abel

section Planar

abbrev P := Fin 2 → ℝ
abbrev Mat := Fin 2 → Fin 2 → ℝ

/-- Exact catalog definition, before its invertibility claim is justified. -/
def Rset (K : Set P) (lam : ℝ) : Set Mat :=
  {A | lam⁻¹ • K ⊆ (fun x => (Matrix.of A).mulVec x) '' K ∧
    (fun x => (Matrix.of A).mulVec x) '' K ⊆ lam • K}

def rho (K : Set P) (lam : ℝ) : ENNReal :=
  ∫⁻ A in Rset K lam, ENNReal.ofReal (|(Matrix.of A).det| ^ 2)⁻¹

/-- The lower inclusion and the interior witness force the matrix to be
surjective; the catalog does not accidentally count singular matrices. -/
theorem rset_surjective {K : Set P} {lam : ℝ} (h0 : (0 : P) ∈ interior K)
    (hlam : lam ≠ 0) {A : Mat} (hA : A ∈ Rset K lam) :
    Function.Surjective (Matrix.of A).mulVec := by
  let L := (Matrix.of A).mulVecLin
  have hs : K ⊆ (LinearMap.range L : Set P) := by
    intro x hx
    obtain ⟨y, _, hy⟩ := hA.1 ⟨x, hx, rfl⟩
    change L y = lam⁻¹ • x at hy
    refine ⟨lam • y, ?_⟩
    rw [map_smul, hy, smul_smul, mul_inv_cancel₀ hlam, one_smul]
  have hspan : (LinearMap.range L) = ⊤ :=
    (LinearMap.range L).eq_top_of_nonempty_interior' ⟨0, interior_mono hs h0⟩
  exact LinearMap.range_eq_top.mp hspan

theorem rset_det_nonzero {K : Set P} {lam : ℝ} (h0 : (0 : P) ∈ interior K)
    (hlam : lam ≠ 0) {A : Mat} (hA : A ∈ Rset K lam) :
    (Matrix.of A).det ≠ 0 := by
  have hu := Matrix.mulVec_surjective_iff_isUnit.mp (rset_surjective h0 hlam hA)
  exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det (Matrix.of A)).mp hu)

/-- Recover the actual invertible linear map of every admitted matrix.
Both matrix membership and the shell are exactly the same predicate. -/
theorem rset_linear_recovery {K : Set P} {lam : ℝ} (h0 : (0 : P) ∈ interior K)
    (hlam : lam ≠ 0) {A : Mat} (hA : A ∈ Rset K lam) :
    ∃ T : P ≃ₗ[ℝ] P, (∀ x, T x = (Matrix.of A).mulVec x) ∧ shell K lam T := by
  have hs := rset_surjective h0 hlam hA
  have hi := Matrix.mulVec_injective_iff_isUnit.mpr (Matrix.mulVec_surjective_iff_isUnit.mp hs)
  let T := LinearEquiv.ofBijective (Matrix.of A).mulVecLin ⟨hi,hs⟩
  exact ⟨T, fun _ => rfl, hA⟩

theorem rset_core_subset {K : Set P} {lam : ℝ}
    (h0 : (0 : P) ∈ interior K) (hlam : lam ≠ 0) :
    Rset K lam ⊆ Rset (core K) lam := by
  intro A hA
  obtain ⟨T,hT,h⟩ := rset_linear_recovery h0 hlam hA
  have hc := shell_core hlam h
  change lam⁻¹ • core K ⊆ (fun x => (Matrix.of A).mulVec x) '' core K ∧
    (fun x => (Matrix.of A).mulVec x) '' core K ⊆ lam • core K
  simpa only [shell, hT] using hc

/-- The symmetry reduction stays within the same class of pointed convex bodies. -/
theorem core_body {K : Set P} (hc : Convex ℝ K) (hcompact : IsCompact K)
    (h0 : (0 : P) ∈ interior K) :
    Convex ℝ (core K) ∧ IsCompact (core K) ∧
      (0 : P) ∈ interior (core K) ∧ (∀ x ∈ core K, -x ∈ core K) := by
  have heq : core K = K ∩ -K := by
    ext x
    simp [core]
  rw [heq]
  refine ⟨hc.inter hc.neg, hcompact.inter hcompact.neg, ?_, ?_⟩
  · rw [interior_inter]
    refine ⟨h0, ?_⟩
    obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0)
    exact mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr ⟨r, hr,
      fun x hx => show -x ∈ K from hb (by simpa [Metric.mem_ball, dist_zero_right] using hx)⟩)
  · intro x hx
    exact ⟨by simpa using hx.2, by simpa using hx.1⟩

theorem rho_core_bound {K : Set P} {lam : ℝ}
    (h0 : (0 : P) ∈ interior K) (hlam : lam ≠ 0) :
    rho K lam ≤ rho (core K) lam :=
  lintegral_mono_set (rset_core_subset h0 hlam)


theorem rho_mono {K : Set P} (hc : Convex ℝ K) (h0 : (0 : P) ∈ interior K)
    {lam mu : ℝ} (hlam : 0 < lam) (hle : lam ≤ mu) :
    rho K lam ≤ rho K mu := by
  apply lintegral_mono_set
  intro A hA
  obtain ⟨T,hT,hs⟩ := rset_linear_recovery h0 hlam.ne' hA
  have hm := shell_mono hc (interior_subset h0) hlam hle hs
  change mu⁻¹ • K ⊆ (fun x => (Matrix.of A).mulVec x) '' K ∧
    (fun x => (Matrix.of A).mulVec x) '' K ⊆ mu • K
  simpa only [shell, hT] using hm

end Planar
#print axioms mem_dilate_iff
#print axioms shell_iff_bounds
#print axioms inverse_shell
#print axioms conjugate_shell
#print axioms conjugate_recovery
#print axioms compose_shell
#print axioms shell_core
#print axioms shell_mono
#print axioms centered_transport
#print axioms rset_surjective
#print axioms rset_det_nonzero
#print axioms rset_linear_recovery
#print axioms rset_core_subset
#print axioms core_body
#print axioms rho_core_bound
#print axioms rho_mono
end AlmostSymmetry

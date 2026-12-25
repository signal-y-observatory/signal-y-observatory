import SmoothMidlineReciprocity
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod

open Set
namespace SmoothSupportNormal
open SmoothMidlineReciprocity

/-- A nonzero tangent annihilated by two nontrivial linear readings
determines their proportionality in the plane. -/
theorem common_tangent_proportional (L M : P →ₗ[ℝ] ℝ) (u : P) (hu : u≠0)
    (hLn : ∃ z,L z≠0) (hMn : ∃ z,M z≠0)
    (hl : L u=0) (hm : M u=0) :
    ∃ c : ℝ, c≠0 ∧ ∀ z,L z=c*M z := by
  let a : P := (M (1,0),M (0,1))
  let b : P := (L (1,0),L (0,1))
  have ha : a≠0 := by
    intro he; obtain ⟨z,hz⟩ := hMn
    have e₁ := congrArg Prod.fst he
    have e₂ := congrArg Prod.snd he
    change M (1,0)=0 at e₁
    change M (0,1)=0 at e₂
    apply hz; rw [linear_read,e₁,e₂]; ring
  have hb : b≠0 := by
    intro he; obtain ⟨z,hz⟩ := hLn
    have e₁ := congrArg Prod.fst he
    have e₂ := congrArg Prod.snd he
    change L (1,0)=0 at e₁
    change L (0,1)=0 at e₂
    apply hz; rw [linear_read,e₁,e₂]; ring
  have he₁ := linear_read M u
  have he₂ := linear_read L u
  rw [hm] at he₁; rw [hl] at he₂
  have hdet : det a b=0 := by
    have h₁ : u.1*det a b=0 := by
      unfold det a b
      nlinarith only [congrArg (fun z : ℝ=>L (0,1)*z) he₁,congrArg (fun z : ℝ=>M (0,1)*z) he₂]
    have h₂ : u.2*det a b=0 := by
      unfold det a b
      nlinarith only [congrArg (fun z : ℝ=>L (1,0)*z) he₁,congrArg (fun z : ℝ=>M (1,0)*z) he₂]
    by_cases hz : u.1=0
    · exact (mul_eq_zero.mp h₂).resolve_left (fun he=>hu (Prod.ext hz he))
    · exact (mul_eq_zero.mp h₁).resolve_left hz
  obtain ⟨c,hc⟩ := parallel_recover a b ha hdet
  have hcn : c≠0 := by intro he; rw [he,zero_smul] at hc; exact hb hc
  have hc₁ := congrArg Prod.fst hc
  have hc₂ := congrArg Prod.snd hc
  change L (1,0)=c*M (1,0) at hc₁
  change L (0,1)=c*M (0,1) at hc₂
  refine ⟨c,hcn,?_⟩
  intro z; rw [linear_read L,linear_read M,hc₁,hc₂]; ring

/-- Continuous linear representation of the same two original readings. -/
noncomputable def continuousRead (L : P →ₗ[ℝ] ℝ) : P →L[ℝ] ℝ :=
  (L (1,0)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
    (L (0,1)) • ContinuousLinearMap.snd ℝ ℝ ℝ

theorem continuousRead_apply (L : P →ₗ[ℝ] ℝ) (z : P) :
    continuousRead L z=L z := by
  change L (1,0)*z.1+L (0,1)*z.2=_
  rw [linear_read L z]; ring

theorem support_tangent_zero (C : Set P) (γ : ℝ→P) (u : P) (t : ℝ)
    (hγ : HasDerivAt γ u t) (hmem : ∀ z,γ z∈C)
    (q : P) (L : P →ₗ[ℝ] ℝ) (h : Opposite C L (γ t) q) :
    L u=0 := by
  have hd := (continuousRead L).hasFDerivAt.comp_hasDerivAt t hγ
  have hd' : HasDerivAt (fun x=>L (γ x)) (L u) t := by
    simpa only [Function.comp_def,continuousRead_apply] using hd
  have hmax : IsLocalMax (fun x=>L (γ x)) t :=
    Filter.Eventually.of_forall (fun z=>(h.2.2.2 (γ z) (hmem z)).1.2)
  exact hmax.hasDerivAt_eq_zero hd'

/-- A regular differentiable curve through every support point gives
the uniqueness-of-normal gate without assuming it from strict convexity. -/
theorem regular_boundary_unique_normal (C : Set P)
    (hcurve : ∀ (p q : P) (L : P →ₗ[ℝ] ℝ), Opposite C L p q →
      ∃ γ : ℝ→P, ∃ t : ℝ, ∃ u : P, u≠0 ∧ γ t=p ∧
        (∀ z,γ z∈C) ∧ HasDerivAt γ u t) :
    UniqueNormal C := by
  intro p q r L M hL hM
  obtain ⟨γ,t,u,hu,he,hmem,hγ⟩ := hcurve p q L hL
  have hLn : ∃ z,L z≠0 := by
    by_contra! h; have hh := hL.2.2.1; rw [h p,h q] at hh; exact (lt_irrefl _ hh)
  have hMn : ∃ z,M z≠0 := by
    by_contra! h; have hh := hM.2.2.1; rw [h p,h r] at hh; exact (lt_irrefl _ hh)
  have hl : L u=0 := support_tangent_zero C γ u t hγ hmem q L (he.symm ▸ hL)
  have hm : M u=0 := support_tangent_zero C γ u t hγ hmem r M (he.symm ▸ hM)
  exact common_tangent_proportional L M u hu hLn hMn hl hm

#print axioms common_tangent_proportional
#print axioms continuousRead_apply
#print axioms support_tangent_zero
#print axioms regular_boundary_unique_normal
end SmoothSupportNormal

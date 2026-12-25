import SmoothSupportNormal
import Mathlib.Analysis.Convex.Topology

open Set Filter
open scoped Topology
namespace SmoothMidlineCriterion
open SmoothMidlineReciprocity SmoothSupportNormal

/-- A nonzero linear functional cannot attain a maximum at an
interior point: a short line through that point stays in the body. -/
theorem interior_not_max (C : Set P) (L : P →ₗ[ℝ] ℝ) (hLn : ∃ d,L d≠0)
    (z : P) (hz : z∈interior C) (hmax : ∀ x∈C,L x≤L z) : False := by
  obtain ⟨d,hd⟩ := hLn
  have hcont : Continuous (fun t : ℝ=>z+t • d) := by fun_prop
  have hn : {t : ℝ | z+t • d∈interior C}∈𝓝 (0:ℝ) :=
    (isOpen_interior.preimage hcont).mem_nhds (by simpa using hz)
  have hn' : ∀ᶠ t in 𝓝 (0:ℝ), z+t • d∈interior C := hn
  have hm : IsLocalMax (fun t : ℝ=>L z+t*L d) 0 := hn'.mono (fun t ht=>by
    have h := hmax (z+t • d) (interior_subset ht)
    rw [map_add,map_smul] at h
    change L z+t*L d≤L z at h
    simpa using h)
  have hderiv : HasDerivAt (fun t : ℝ=>L z+t*L d) (L d) 0 := by
    have h₁ : HasDerivAt (fun t : ℝ=>t*L d) (L d) 0 := by
      simpa using (hasDerivAt_id (0:ℝ)).mul_const (L d)
    exact h₁.const_add (L z)
  exact hd (hm.hasDerivAt_eq_zero hderiv)

/-- Strict convexity makes every actual extremizer unique. This is
not an assumption of smoothness; the interior midpoint contradicts
maximality of a nonzero normal. -/
theorem strict_max_unique (C : Set P) (hstrict : StrictConvex ℝ C)
    (L : P →ₗ[ℝ] ℝ) (hLn : ∃ d,L d≠0)
    (p : P) (hp : p∈C) (hmax : ∀ x∈C,L x≤L p) :
    ∀ z∈C,L z=L p→z=p := by
  intro z hz he
  by_contra hne
  let m := (1/2:ℝ) • p+(1/2:ℝ) • z
  have hm : m∈interior C := hstrict hp hz (fun hh=>hne hh.symm)
    (by norm_num : 0<(1/2:ℝ)) (by norm_num : 0<(1/2:ℝ)) (by norm_num)
  have hLm : L m=L p := by unfold m; rw [map_add,map_smul,map_smul,he]; simp [smul_eq_mul]; ring
  exact interior_not_max C L hLn m hm (fun x hx=>hLm.symm ▸ hmax x hx)

/-- Every nontrivial support direction of a compact, strictly
convex full-dimensional body has a recovered unique opposite pair. -/
theorem strict_opposite_exists (C : Set P) (hc : IsCompact C)
    (hstrict : StrictConvex ℝ C) (hint : (interior C).Nonempty)
    (L : P →ₗ[ℝ] ℝ) (hLn : ∃ d,L d≠0) :
    ∃ p q, Opposite C L p q := by
  have hn : C.Nonempty := hint.mono interior_subset
  have hcon : Continuous L := by
    have h : (L : P→ℝ)=continuousRead L := funext (fun z=>(continuousRead_apply L z).symm)
    rw [h]; exact (continuousRead L).continuous
  obtain ⟨u,hu⟩ := (hc.image hcon).exists_isGreatest (hn.image L)
  obtain ⟨v,hv⟩ := (hc.image hcon).exists_isLeast (hn.image L)
  obtain ⟨p,hp,rfl⟩ := hu.1
  obtain ⟨q,hq,rfl⟩ := hv.1
  have hmax (x : P) (hx : x∈C) : L x≤L p := hu.2 ⟨x,hx,rfl⟩
  have hmin (x : P) (hx : x∈C) : L q≤L x := hv.2 ⟨x,hx,rfl⟩
  have hsep : L q<L p := by
    apply lt_of_le_of_ne (hmax q hq)
    intro he
    obtain ⟨z,hz⟩ := hint
    have hEq : L z=L p := le_antisymm (hmax z (interior_subset hz)) (by rw [← he]; exact hmin z (interior_subset hz))
    exact interior_not_max C L hLn z hz (fun x hx=>hEq.symm ▸ hmax x hx)
  refine ⟨p,q,hp,hq,hsep,?_⟩
  intro z hz
  have hneg : ∃ d, (-L) d≠0 := by obtain ⟨d,hd⟩ := hLn; exact ⟨d,by simpa using hd⟩
  refine ⟨⟨hmin z hz,hmax z hz⟩,strict_max_unique C hstrict L hLn p hp hmax z hz,?_⟩
  intro h
  apply strict_max_unique C hstrict (-L) hneg q hq (fun x hx=>by simpa using hmin x hx) z hz
  simpa using h

/-- Checked continuous reduction: every original supporting strip
has a halfway affine diameter once the first-variation gate passes.
This is the condition of the classical central-symmetry criterion;
the implication from the actual area function to the gate is not
part of this declaration. -/
theorem regular_strict_midline_criterion (C : Set P) (hc : IsCompact C)
    (hstrict : StrictConvex ℝ C) (hint : (interior C).Nonempty)
    (hcurve : ∀ (p q : P) (L : P →ₗ[ℝ] ℝ), Opposite C L p q →
      ∃ γ : ℝ→P, ∃ t : ℝ, ∃ u : P, u≠0 ∧ γ t=p ∧
        (∀ z,γ z∈C) ∧ HasDerivAt γ u t)
    (hgate : TangentialGate C) (L : P →ₗ[ℝ] ℝ) (hLn : ∃ d,L d≠0) :
    ∃ x x' p q : P, ∃ M : P →ₗ[ℝ] ℝ, Opposite C L x x' ∧ Opposite C M p q ∧
      L p=L q ∧ L p+L q=L x+L x' ∧ x+x'=p+q := by
  have hreg := regular_boundary_unique_normal C hcurve
  obtain ⟨x,x',hx⟩ := strict_opposite_exists C hc hstrict hint L hLn
  obtain ⟨p,q,M,hpq,hTan,hmid⟩ := reciprocal_midpoint C hreg hgate x x' L hx
  have he := congrArg L hmid
  rw [map_add,map_add] at he
  exact ⟨x,x',p,q,M,hx,hpq,hTan,he.symm,hmid⟩

#print axioms interior_not_max
#print axioms strict_max_unique
#print axioms strict_opposite_exists
#print axioms regular_strict_midline_criterion
end SmoothMidlineCriterion

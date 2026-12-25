import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.Homeomorph.Lemmas

/-! If an action on a compact metric carrier can be embedded continuously and
injectively into an isometric action, the original maps have one common
continuity modulus. No affine assumption is needed for this obstruction. -/
namespace ConvexAction

theorem uniformity_necessary {X Y G : Type*} [MetricSpace X] [CompactSpace X]
    [MetricSpace Y] (act : G → X → X) (e : X → Y)
    (hc : Continuous e) (hi : Function.Injective e)
    (hiso : ∀ g x y, dist (e (act g x)) (e (act g y)) = dist (e x) (e y)) :
    ∀ ε > 0, ∃ δ > 0, ∀ g x y, dist x y < δ → dist (act g x) (act g y) < ε := by
  let E := Equiv.ofInjective e hi
  have hE : Continuous E := hc.subtype_mk _
  let : CompactSpace (Set.range e) := isCompact_iff_compactSpace.mp (isCompact_range hc)
  have hiu : UniformContinuous E.symm :=
    CompactSpace.uniformContinuous_of_continuous hE.continuous_symm_of_equiv_compact_to_t2
  have heu : UniformContinuous e := CompactSpace.uniformContinuous_of_continuous hc
  intro ε hε
  obtain ⟨η, hη, hη'⟩ := Metric.uniformContinuous_iff.mp hiu ε hε
  obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformContinuous_iff.mp heu η hη
  refine ⟨δ, hδ, ?_⟩
  intro g x y hxy
  have h : dist (E (act g x)) (E (act g y)) < η := by
    change dist (e (act g x)) (e (act g y)) < η
    rw [hiso]
    exact hδ' hxy
  simpa only [Equiv.symm_apply_apply] using hη' h

theorem separated_pairs_obstruction {X Y G : Type*} [MetricSpace X] [CompactSpace X]
    [MetricSpace Y] (act : G → X → X)
    (hbad : ∃ ε > 0, ∀ δ > 0, ∃ g x y, dist x y < δ ∧ ε ≤ dist (act g x) (act g y)) :
    ¬ ∃ e : X → Y, Continuous e ∧ Function.Injective e ∧
      (∀ g x y, dist (e (act g x)) (e (act g y)) = dist (e x) (e y)) := by
  rintro ⟨e, hc, hi, hiso⟩
  obtain ⟨ε, hε, hbad⟩ := hbad
  obtain ⟨δ, hδ, hδ'⟩ := uniformity_necessary act e hc hi hiso ε hε
  obtain ⟨g, x, y, hxy, hsep⟩ := hbad δ hδ
  exact (not_lt_of_ge hsep) (hδ' g x y hxy)

#print axioms uniformity_necessary
#print axioms separated_pairs_obstruction
end ConvexAction

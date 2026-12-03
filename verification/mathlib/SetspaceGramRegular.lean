import SetspaceGramPointwise
namespace SignalY.SetspaceGramRegular
open SignalY.SetspacePrimitiveCard SignalY.SetspacePrimitiveVector
open SignalY.SetspaceFieldGeometry SignalY.SetspaceFieldChannels
open SignalY.SetspaceGramModeIntegral
set_option maxHeartbeats 1200000 in
theorem primitive_continuous_at (n : ℕ) (i : Primitive n) (x : ℝ × ℝ)
    (ha : ContinuousAt (fun y : ℝ × ℝ => angle y.1 y.2) x) :
    ContinuousAt (fun y : ℝ × ℝ => primitive n y.1 y.2 i) x := by
  have hr : ContinuousAt (fun y : ℝ × ℝ => rho y.1 y.2) x := by
    unfold rho
    fun_prop
  rcases i with d | (di | (j | d))
  · have hx : ContinuousAt (fun y : ℝ × ℝ => rhoX n d.val y.1 y.2) x := by
      unfold rhoX
      fun_prop
    simp only [primitive, parity]
    split <;> unfold gaussian <;> fun_prop
  · rcases di with ⟨d,j⟩
    simp only [primitive, harmonicTerm, gaussian]
    fun_prop
  · simp only [primitive, radialTerm, gaussian]
    fun_prop
  · simp only [primitive, phase, gaussian]
    fun_prop
theorem mode_continuous_at (n : ℕ) (j : Primitive n) (x : ℝ × ℝ)
    (ha : ContinuousAt (fun y : ℝ × ℝ => angle y.1 y.2) x) :
    ContinuousAt (mode n j) x := by
  unfold mode
  have h (i : Primitive n) : ContinuousAt (fun y : ℝ × ℝ => coefficient n j i * primitive n y.1 y.2 i) x :=
    continuousAt_const.mul (primitive_continuous_at n i x ha)
  classical
  have hs (s : Finset (Primitive n)) : ContinuousAt (fun y : ℝ × ℝ => ∑ i ∈ s, coefficient n j i * primitive n y.1 y.2 i) x := by
    induction s using Finset.induction_on with
    | empty => simpa using (continuousAt_const : ContinuousAt (fun _ : ℝ × ℝ => (0 : ℝ)) x)
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact (h i).add ih
  exact hs Finset.univ
#print axioms primitive_continuous_at
#print axioms mode_continuous_at
end SignalY.SetspaceGramRegular

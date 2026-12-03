import SetspaceGramLift
namespace SignalY.SetspaceGramLiftContinuity
open SignalY.SetspacePrimitiveCard SignalY.SetspacePrimitiveVector
open SignalY.SetspaceFieldGeometry SignalY.SetspaceFieldChannels
open SignalY.SetspacePrimeField SignalY.SetspaceGramLift
open SignalY.SetspaceGramModeIntegral
set_option maxHeartbeats 1200000 in
theorem lifted_continuous (n : ℕ) (i : Primitive n) :
    Continuous (fun x : ℝ × ℝ × ℝ => lifted n x.1 x.2.1 x.2.2 i) := by
  rcases i with d | (di | (j | d))
  · simp only [lifted, parity]
    split <;> simp only [gaussian, rho, rhoX] <;> fun_prop
  · rcases di with ⟨d,j⟩
    simp only [lifted, gaussian, rho]
    fun_prop
  · simp only [lifted, primitive, radialTerm, gaussian, rho]
    fun_prop
  · simp only [lifted, primitive, phase, gaussian, rho]
    fun_prop
noncomputable def liftedMode (n : ℕ) (j : Primitive n) (x : ℝ × ℝ × ℝ) : ℝ :=
  ∑ i : Primitive n, coefficient n j i * lifted n x.1 x.2.1 x.2.2 i
theorem mode_recover (n : ℕ) (j : Primitive n) (u v : ℝ) :
    liftedMode n j (u,v,angle u v) = mode n j (u,v) := by
  unfold liftedMode mode
  simp only [recover]
theorem mode_continuous (n : ℕ) (j : Primitive n) :
    Continuous (liftedMode n j) := by
  unfold liftedMode
  have h (i : Primitive n) : Continuous (fun x : ℝ × ℝ × ℝ =>
    coefficient n j i * lifted n x.1 x.2.1 x.2.2 i) :=
    continuous_const.mul (lifted_continuous n i)
  classical
  have hs (s : Finset (Primitive n)) : Continuous (fun x : ℝ × ℝ × ℝ =>
      ∑ i ∈ s, coefficient n j i * lifted n x.1 x.2.1 x.2.2 i) := by
    induction s using Finset.induction_on with
    | empty => simpa using (continuous_const : Continuous (fun _ : ℝ × ℝ × ℝ => (0 : ℝ)))
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact (h i).add ih
  exact hs Finset.univ
#print axioms lifted_continuous
#print axioms mode_recover
#print axioms mode_continuous
end SignalY.SetspaceGramLiftContinuity

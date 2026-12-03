import SetspacePrimitiveMeasurable
namespace SignalY.SetspacePrimitiveMeasurableFull
open MeasureTheory
open SignalY.SetspacePrimitiveCard SignalY.SetspacePrimitiveVector
open SignalY.SetspaceFieldGeometry SignalY.SetspaceFieldChannels
open SignalY.SetspacePrimitiveMeasurable SignalY.SetspacePrimeField
set_option maxHeartbeats 1200000 in
theorem primitive_measurable (n : ℕ) (i : Primitive n) :
    Measurable (fun x : ℝ × ℝ => primitive n x.1 x.2 i) := by
  have ha := angle_measurable
  have hr := rho_measurable
  rcases i with d | (di | (j | d))
  · have hx := rhoX_measurable n d.val
    simp only [primitive, parity]
    split <;> unfold gaussian <;> fun_prop
  · rcases di with ⟨d,j⟩
    simp only [primitive, harmonicTerm, gaussian]
    fun_prop
  · simp only [primitive, radialTerm, gaussian]
    fun_prop
  · simp only [primitive, phase, gaussian]
    fun_prop
#print axioms primitive_measurable
end SignalY.SetspacePrimitiveMeasurableFull

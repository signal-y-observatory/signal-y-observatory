import SetspaceGramIntegrability
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
namespace SignalY.SetspacePrimitiveMeasurable
open MeasureTheory
open SignalY.SetspacePrimitiveCard SignalY.SetspacePrimitiveVector
open SignalY.SetspaceFieldGeometry SignalY.SetspaceFieldChannels
theorem angle_measurable : Measurable (fun x : ℝ × ℝ => angle x.1 x.2) := by
  unfold angle
  exact Complex.measurable_arg.comp (by fun_prop)
theorem rho_measurable : Measurable (fun x : ℝ × ℝ => rho x.1 x.2) := by
  unfold rho
  fun_prop
theorem rhoX_measurable (n d : ℕ) :
    Measurable (fun x : ℝ × ℝ => rhoX n d x.1 x.2) := by
  unfold rhoX
  fun_prop
#print axioms angle_measurable
#print axioms rho_measurable
#print axioms rhoX_measurable
end SignalY.SetspacePrimitiveMeasurable

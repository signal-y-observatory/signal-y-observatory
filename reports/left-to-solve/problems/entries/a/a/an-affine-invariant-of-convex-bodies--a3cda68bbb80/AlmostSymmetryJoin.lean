import AlmostSymmetryShell
import PlanarAlmostSymmetryReplay

namespace AlmostSymmetry

/-- The independently checked shell uses exactly the catalog matrix set. -/
theorem rset_definition_agrees (K : Set P) (lam : ℝ) :
    Rset K lam = OMA.S_mo_160754.Rset K lam := rfl

/-- Neither the density nor the underlying set has changed. -/
theorem rho_definition_agrees (K : Set P) (lam : ℝ) :
    rho K lam = OMA.S_mo_160754.rho K lam := rfl

/-- The original planar inequality, in the independently checked shell notation. -/
theorem planar_disk_max (K : Set P) (hc : Convex ℝ K)
    (hcompact : IsCompact K) (hzero : (0 : P) ∈ interior K)
    (lam : ℝ) (hlam : 1 ≤ lam) :
    rho K lam ≤ rho OMA.S_mo_160754.disk lam := by
  exact OMA.solution K hc hcompact hzero lam hlam

#print axioms rset_definition_agrees
#print axioms rho_definition_agrees
#print axioms planar_disk_max
end AlmostSymmetry

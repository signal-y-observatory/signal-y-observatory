import SignalY.AffineLockedLattice
open SignalY.Recovery SignalY.RecursiveAffine SignalY.AffineProjection SignalY.ThreeLatticeSequence
namespace SignalY.WolframComparison
 theorem projected_convergence {A B : Type} {root : Tracework.Rel A B} {n k j : Nat}
    (s : LockedState A B root (k+n)) (t : LockedState A B root (j+n))
    (h : Image n k s.carrier = Image n j t.carrier) :
    (advance s).relation = (advance t).relation ∧ (advance s).carrier = (advance t).carrier := by
  constructor
  · exact (advance_locked s).trans (advance_locked t).symm
  · funext p
    apply propext
    exact (advance_alignment s p).trans (by rw [h]; exact (advance_alignment t p).symm)
#print axioms projected_convergence
end SignalY.WolframComparison

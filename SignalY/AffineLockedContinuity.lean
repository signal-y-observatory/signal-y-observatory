import SignalY.AffineLockedLattice

open SignalY.Recovery SignalY.RecursiveAffine SignalY.AffineProjection
open SignalY.ThreeLatticeSequence

namespace SignalY.AffineLockedContinuity

theorem locked_exact_affine_two_step
    {A B : Type} {root : Tracework.Rel A B} {n k j : Nat}
    (s : LockedState A B root (j+(k+n))) (p : Word n) :
    (advance (n:=n) (k:=k) (advance (n:=k+n) (k:=j) s)).relation = root /\
    (exactStage n k (advance (n:=k+n) (k:=j) s).carrier p <->
      (advance (n:=n) (k:=k) (advance (n:=k+n) (k:=j) s)).carrier p) /\
    ((advance (n:=n) (k:=k) (advance (n:=k+n) (k:=j) s)).carrier p <->
      Hull (Image n k (Image (k+n) j s.carrier)) p) := by
  have h := SignalY.AffineLockedLattice.locked_exact_affine
    (advance (n:=k+n) (k:=j) s) p
  refine ⟨h.1, h.2.1, ?_⟩
  exact cycle_repeat n k j s.carrier p

#print axioms locked_exact_affine_two_step
end SignalY.AffineLockedContinuity

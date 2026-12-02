import SignalY.AffineLockedLattice
import SignalY.MovementComposition
namespace SignalY.AffineCompositionBridge
open SignalY.Recovery SignalY.RecursiveAffine SignalY.AffineProjection SignalY.ThreeLatticeSequence SignalY.MovementBridge

theorem composed_horizon (n k j : Nat) (s : Word (j+(k+n)) → Prop) (p : Word n) :
    Hull (Image n k (Image (k+n) j s)) p ↔
      ∃ w, Hull s w ∧ Tracework.comp (Parent (k+n) j) (Parent n k) w p := by
  rw [← SignalY.AffineRepeatedHorizon.repeated_horizon]
  constructor
  · rintro ⟨v,⟨w,hw,hv⟩,hp⟩
    exact ⟨w,hw,v,hv,hp⟩
  · rintro ⟨w,hw,v,hv,hp⟩
    exact ⟨v,⟨w,hw,hv⟩,hp⟩

theorem composed_residue (n k j : Nat) (s : Word (j+(k+n)) → Prop) (p : Word n) :
    Hull (Image n k (Image (k+n) j s)) p ↔
      ∃ w, Hull s w ∧ encode (j+(k+n)) w % 3^n = encode n p := by
  rw [composed_horizon]
  exact ⟨fun ⟨w,hw,h⟩ => ⟨w,hw,(SignalY.MovementComposition.nested_relation n k j w p).mp h⟩,
    fun ⟨w,hw,h⟩ => ⟨w,hw,(SignalY.MovementComposition.nested_relation n k j w p).mpr h⟩⟩

theorem locked_composed_residue {A B : Type} {root : Tracework.Rel A B} {n k j : Nat}
    (s : LockedState A B root (j+(k+n))) (p : Word n) :
    (advance (n:=n) (k:=k) (advance (n:=k+n) (k:=j) s)).carrier p ↔
      ∃ w, Hull s.carrier w ∧ encode (j+(k+n)) w % 3^n = encode n p := by
  exact (cycle_repeat n k j s.carrier p).trans (composed_residue n k j s.carrier p)
#print axioms composed_horizon
#print axioms composed_residue
#print axioms locked_composed_residue
end SignalY.AffineCompositionBridge


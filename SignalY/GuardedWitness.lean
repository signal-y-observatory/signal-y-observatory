import SignalY.ThreeLatticeSequence
open SignalY.Recovery SignalY.RecursiveAffine SignalY.AffineProjection SignalY.ThreeLatticeSequence
namespace GuardedWitness
theorem recover_iff (n k : Nat) (s : Word (k+n) -> Prop) (p : Word n) :
 (residueStage n k s (encode n p) /\ Image n k s p) <->
 Exists (fun w => s w /\ truncate n k w = p) := by
 constructor
 . exact And.right
 . intro h
   refine And.intro ?_ h
   apply (cycle n k s p).2.mpr
   exact extensive (Image n k s) p h
theorem repeated_recover (n k j : Nat) (s : Word (j+(k+n)) -> Prop) (p : Word n) :
 Image n k (Image (k+n) j s) p <->
 Exists (fun w => s w /\ truncate n k (truncate (k+n) j w) = p) := by
 constructor
 . intro h
   obtain ⟨v, ⟨w, hw, e⟩, ep⟩ := h
   exact ⟨w, hw, by rw [e, ep]⟩
 . intro h
   obtain ⟨w, hw, e⟩ := h
   exact ⟨truncate (k+n) j w, ⟨w, hw, rfl⟩, e⟩
theorem unique_destination (n k : Nat) (w : Word (k+n)) (p q : Word n)
 (hp : truncate n k w = p) (hq : truncate n k w = q) : p = q :=
 hp.symm.trans hq
#print axioms recover_iff
#print axioms repeated_recover
#print axioms unique_destination
end GuardedWitness
import SignalY.AffineRepeatedHorizon
import SignalY.RelationRecovery
import SignalY.ExactSubset
open SignalY.Recovery SignalY.RecursiveAffine SignalY.AffineProjection SignalY.CylinderConnection
namespace SignalY.ThreeLatticeSequence
 def exactStage (n k : Nat) (s : Word (k+n) -> Prop) := Growth.image (truncate n k) (Hull s)
 def residueStage (n k : Nat) (s : Word (k+n) -> Prop) := ResidueImage n k (Hull s)
 theorem cycle (n k : Nat) (s : Word (k+n) -> Prop) (p : Word n) :
    (exactStage n k s p <-> residueStage n k s (encode n p)) /\
    (residueStage n k s (encode n p) <-> Hull (Image n k s) p) := by
  exact And.intro (image_residue n k (Hull s) p) (hull_residue n k s p)
 theorem cycle_closed (n k : Nat) (s : Word (k+n) -> Prop) : Closed (fun p => residueStage n k s (encode n p)) := by
  intro a b ha hb
  exact (hull_residue n k s _).mpr (closed _ a b ((hull_residue n k s a).mp ha) ((hull_residue n k s b).mp hb))
 theorem cycle_repeat (n k j : Nat) (s : Word (j+(k+n)) -> Prop) (p : Word n) :
    residueStage n k (fun q => residueStage (k+n) j s (encode (k+n) q)) (encode n p) <-> Hull (Image n k (Image (k+n) j s)) p := by
  rw [show (fun q => residueStage (k+n) j s (encode (k+n) q)) = Hull (Image (k+n) j s) from funext (fun q => propext (hull_residue (k+n) j s q))]
  exact (hull_residue n k _ p).trans (by rw [show Image n k (Hull (Image (k+n) j s)) = Hull (Image n k (Image (k+n) j s)) from funext (fun x => propext (hull_projection n k _ x))]; exact idempotent _ p)
 theorem locked_cycle {A B : Type} {u v : Nat} (f : A -> Word u) (g : B -> Word v)
    (hf : forall a b, f a = f b -> a = b) (hg : forall a b, g a = g b -> a = b)
    (r t : Tracework.Rel A B) (h : forall x y, SignalY.CarrierRelation.Transport f g r x y <-> SignalY.CarrierRelation.Transport f g t x y)
    (n k : Nat) (s : Word (k+n) -> Prop) (p : Word n) (a : A) (b : B) :
    ((r a b <-> t a b) /\ (exactStage n k s p <-> residueStage n k s (encode n p))) /\
    (residueStage n k s (encode n p) <-> Hull (Image n k s) p) := by
  exact And.intro (And.intro (SignalY.RelationRecovery.relation_identity f g hf hg r t h a b) (cycle n k s p).1) (cycle n k s p).2
#print axioms locked_cycle
 theorem locked_transition {A B : Type} {u v : Nat} (f : A -> Word u) (g : B -> Word v)
    (hf : forall a b, f a = f b -> a = b) (hg : forall a b, g a = g b -> a = b)
    (r t : Tracework.Rel A B) :
    (forall x y, SignalY.CarrierRelation.Transport f g r x y <-> SignalY.CarrierRelation.Transport f g t x y) <-> r = t := by
  constructor
  . intro h
    funext a b
    exact propext (SignalY.RelationRecovery.relation_identity f g hf hg r t h a b)
  . intro h; subst t; intro x y; rfl
 theorem locked_history {A B : Type} {u v : Nat} (f : A -> Word u) (g : B -> Word v)
    (hf : forall a b, f a = f b -> a = b) (hg : forall a b, g a = g b -> a = b)
    (r : Nat -> Tracework.Rel A B)
    (h : forall i x y, SignalY.CarrierRelation.Transport f g (r i) x y <-> SignalY.CarrierRelation.Transport f g (r (i+1)) x y) :
    forall i, r i = r 0 := by
  intro i
  induction i with
  | zero => rfl
  | succ i ih => exact ((locked_transition f g hf hg (r i) (r (i+1))).mp (h i)).symm.trans ih
#print axioms locked_history
 theorem anchored_projection (n k : Nat) (s : Word (k+n) -> Prop) (q : Word n -> Prop) (hq : Closed q) :
    (forall p, residueStage n k s (encode n p) -> q p) <->
    (forall w, s w -> Tracework.residual (SignalY.MovementBridge.Parent n k) q w) := by
  constructor
  . intro h
    apply (SignalY.AffineBackwardAlignment.backward_alignment n k s q hq).mp
    intro p hp
    exact h p ((cycle n k s p).1.mp ((SignalY.MovementBridge.forward_parent n k (Hull s) p).mp hp))
  . intro h p hp
    exact (SignalY.AffineBackwardAlignment.backward_alignment n k s q hq).mpr h p ((SignalY.MovementBridge.forward_parent n k (Hull s) p).mpr ((cycle n k s p).1.mpr hp))
#print axioms anchored_projection
 structure LockedState (A B : Type) (root : Tracework.Rel A B) (n : Nat) where
  relation : Tracework.Rel A B
  identity : relation = root
  carrier : Word n -> Prop
 def advance {A B : Type} {root : Tracework.Rel A B} {n k : Nat}
    (s : LockedState A B root (k+n)) : LockedState A B root n where
  relation := s.relation
  identity := s.identity
  carrier := fun p => residueStage n k s.carrier (encode n p)
 theorem advance_locked {A B : Type} {root : Tracework.Rel A B} {n k : Nat}
    (s : LockedState A B root (k+n)) : (advance s).relation = root := (advance s).identity
 theorem advance_alignment {A B : Type} {root : Tracework.Rel A B} {n k : Nat}
    (s : LockedState A B root (k+n)) (p : Word n) :
    (advance s).carrier p <-> Hull (Image n k s.carrier) p := hull_residue n k s.carrier p
#print axioms advance_locked
#print axioms advance_alignment
 theorem affine_locked_advance {A B : Type} {root : Tracework.Rel A B} {n k : Nat}
    (s : LockedState A B root (k+n)) (q : Word n -> Prop) (hq : Closed q)
    (h : forall w, s.carrier w -> Tracework.residual (SignalY.MovementBridge.Parent n k) q w) :
    (advance s).relation = root /\ (forall p, (advance s).carrier p -> q p) := by
  exact And.intro (advance_locked s) ((anchored_projection n k s.carrier q hq).mpr h)
 theorem affine_locked_repeat {A B : Type} {root : Tracework.Rel A B} {n k j : Nat}
    (s : LockedState A B root (j+(k+n))) (q : Word n -> Prop) (hq : Closed q)
    (h : forall w, s.carrier w -> q (truncate n k (truncate (k+n) j w))) :
    (advance (n:=n) (k:=k) (advance (n:=k+n) (k:=j) s)).relation = root /\
    (forall p, (advance (n:=n) (k:=k) (advance (n:=k+n) (k:=j) s)).carrier p -> q p) := by
  constructor
  . exact advance_locked _
  . intro p hp
    apply least (Image n k (Image (k+n) j s.carrier)) q hq _ p ((cycle_repeat n k j s.carrier p).mp hp)
    intro x hx
    obtain ⟨v,hv,he⟩ := hx
    obtain ⟨w,hw,he2⟩ := hv
    rw [← he, ← he2]
    exact h w hw
#print axioms affine_locked_advance
#print axioms affine_locked_repeat
end SignalY.ThreeLatticeSequence
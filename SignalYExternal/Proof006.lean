import SignalY
namespace ExternalAudit006
open SignalY.Recovery SignalY.CarrierRelation
 def bitCarrier (b : Bool) : Word 1 := decode 1 (if b then 1 else 0)
 theorem bitFaithful (a b : Bool) : bitCarrier a = bitCarrier b -> a = b := by
  intro h
  have e := congrArg (encode 1) h
  cases a <;> cases b <;> simp [bitCarrier, encode_decode_mod] at e <;> try rfl
 theorem contextBridge {A C : Type} {n k : Nat} (f : A -> Word n) (h : C -> Word k) (r : Tracework.Rel A Bool) (s : Tracework.Rel Bool C) (x : Word n) (z : Word k) :
   Transport f h (Tracework.comp r s) x z <-> Tracework.comp (Transport f bitCarrier r) (Transport bitCarrier h s) x z :=
  composition_transport f bitCarrier h bitFaithful r s x z
#print axioms bitFaithful
#print axioms contextBridge
end ExternalAudit006



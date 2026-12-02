import SignalY.CompressedTransport
namespace SignalY.CompressedComposition
open SignalY.CompressedTransport
 theorem reversal (r : Nat -> Nat -> Prop) (a b : Nat) : transport (fun x y => r y x) (pack b) (pack a) ↔ transport r (pack a) (pack b) := by
  rw [relation_recovery,relation_recovery]
 theorem composition (r s : Nat -> Nat -> Prop) (a c : Nat) : transport (fun x z => ∃ y, r x y ∧ s y z) (pack a) (pack c) ↔ ∃ p : Packed, transport r (pack a) p ∧ transport s p (pack c) := by
  rw [relation_recovery]
  constructor
  · rintro ⟨b,hr,hs⟩
    exact ⟨pack b,(relation_recovery r a b).mpr hr,(relation_recovery s b c).mpr hs⟩
  · rintro ⟨p,⟨x,y,hr,hx,hy⟩,⟨u,v,hs,hu,hv⟩⟩
    have ex := injective x a hx
    have ev := injective v c hv
    have ey := injective y u (hy.trans hu.symm)
    subst x
    subst v
    subst u
    exact ⟨y,hr,hs⟩
end SignalY.CompressedComposition
import SignalY.FastRecovery
namespace SignalY.CompressedTransport
open SignalY.Recovery SignalY.ExtendedCarrier SignalY.FastWidth SignalY.FastRecovery
 def Packed := Sigma Word
 def pack (z : Nat) : Packed := ⟨width z, carrier (width z) z⟩
 def unpack (p : Packed) : Nat := encode p.1 p.2
 theorem roundtrip (z : Nat) : unpack (pack z) = z := exact_recovery z
 theorem injective (a b : Nat) (h : pack a = pack b) : a = b := by
  have he := congrArg unpack h
  rw [roundtrip,roundtrip] at he
  exact he
 def transport (r : Nat -> Nat -> Prop) (x y : Packed) : Prop := Exists (fun a => Exists (fun b => r a b ∧ pack a = x ∧ pack b = y))
 theorem relation_recovery (r : Nat -> Nat -> Prop) (a b : Nat) : transport r (pack a) (pack b) ↔ r a b := by
  constructor
  · rintro ⟨x,y,h,hx,hy⟩
    have ex := injective x a hx
    have ey := injective y b hy
    subst x
    subst y
    exact h
  · intro h
    exact ⟨a,b,h,rfl,rfl⟩
end SignalY.CompressedTransport
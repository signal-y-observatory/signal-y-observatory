import SignalY.CompressedTransport
namespace SignalY.TelescopingBundle
open SignalY.CompressedTransport

def delta (f : Nat -> Int) : Nat -> Int
| 0 => 0
| n+1 => delta f n + (f (n+1) - f n)

theorem telescope (f : Nat -> Int) (n : Nat) : delta f n = f n - f 0 := by
  induction n with
  | zero => simp [delta]
  | succ n ih => simp only [delta, ih]; omega

theorem packedTelescope (f : Nat -> Int) (a b : Nat) :
    transport (fun x y => delta f x = f y - f 0) (pack a) (pack b) ↔ f a = f b := by
  rw [relation_recovery, telescope]
  omega

#print axioms telescope
#print axioms packedTelescope
theorem multiplicativeDelta (f g : Nat -> Int) (n : Nat) :
    delta (fun i => f i * g i) n = f n * g n - f 0 * g 0 :=
  telescope _ n

theorem packedProduct (f g : Nat -> Int) (a b : Nat) :
    transport (fun x y => delta (fun i => f i * g i) x = f y * g y - f 0 * g 0) (pack a) (pack b) ↔ f a * g a = f b * g b :=
  packedTelescope _ a b
#print axioms multiplicativeDelta
#print axioms packedProduct

end SignalY.TelescopingBundle

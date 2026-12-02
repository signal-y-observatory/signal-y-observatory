import SignalY.TelescopingBundle
namespace ExternalAudit037
open SignalY.CompressedTransport
open SignalY.TelescopingBundle

theorem multiplicativeDelta (f g : Nat -> Int) (n : Nat) :
    delta (fun i => f i * g i) n = f n * g n - f 0 * g 0 :=
  telescope _ n

theorem packedProduct (f g : Nat -> Int) (a b : Nat) :
    transport (fun x y => delta (fun i => f i * g i) x = f y * g y - f 0 * g 0) (pack a) (pack b) ↔ f a * g a = f b * g b :=
  packedTelescope _ a b
#print axioms multiplicativeDelta
#print axioms packedProduct
end ExternalAudit037
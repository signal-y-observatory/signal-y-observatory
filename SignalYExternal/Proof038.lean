import SignalY
namespace ExternalAudit038
open SignalY.CompressedTransport

theorem residueTransport (n m r a b : Nat) (h : n <= m) :
    transport (fun x y => (x % 3^m) % 3^n = r /\ y = r) (pack a) (pack b) <-> a % 3^n = r /\ b = r := by
  rw [relation_recovery, Tracework.ResidueGrowth.projection n m a h]
#print axioms residueTransport
end ExternalAudit038
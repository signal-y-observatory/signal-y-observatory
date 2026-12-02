import SignalY
namespace ExternalAudit005
open SignalY.Recovery SignalY.CarrierRelation SignalY.RelationBoundary
 theorem projected_claim_not_sufficient :
    Tracework.comp (Transport f g r) (Transport g f s) () () /\
    Not (Transport f f (Tracework.comp r s) () ()) :=
  And.intro false_connection transport_empty
 theorem faithful_bridge {A B C : Type} {n m k : Nat}
    (fa : A -> Word n) (fb : B -> Word m) (fc : C -> Word k)
    (inj : forall a b, fb a = fb b -> a = b)
    (r : Tracework.Rel A B) (s : Tracework.Rel B C) (x : Word n) (z : Word k) :
    Tracework.comp (Transport fa fb r) (Transport fb fc s) x z ->
    Transport fa fc (Tracework.comp r s) x z :=
  (composition_transport fa fb fc inj r s x z).mpr
#print axioms projected_claim_not_sufficient
#print axioms faithful_bridge
end ExternalAudit005

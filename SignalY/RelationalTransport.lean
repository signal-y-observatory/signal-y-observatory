import Lean

namespace SignalY.RelationalTransport

universe u v x y

-- A single carrier-independent relation image; no injectivity is assumed.
def Lift {A : Type u} {B : Type v} {X : Type x} {Y : Type y}
    (f : A → X) (g : B → Y) (r : A → B → Prop) (x : X) (y : Y) : Prop :=
  ∃ a b, r a b ∧ f a = x ∧ g b = y

end SignalY.RelationalTransport

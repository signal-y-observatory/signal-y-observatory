import SignalY.CompleteOrder
namespace SignalY.ExtendedCarrier
open SignalY.Recovery SignalY.UnboundedCapacity SignalY.GeneratedSequence SignalY.PeriodicFilling
 def carrier (n z : Nat) : Word n := decode n z
 theorem carrier_value (n z : Nat) (h : z < 3^n) : encode n (carrier n z) = z := by
  unfold carrier
  rw [encode_decode_mod, Nat.mod_eq_of_lt h]
 theorem carrier_identity (n a b : Nat) (ha : a < 3^n) (hb : b < 3^n) (h : carrier n a = carrier n b) : a = b := by
  have he := congrArg (encode n) h
  rw [carrier_value n a ha,carrier_value n b hb] at he
  exact he
 theorem carrier_configuration (n z : Nat) (h : z < 3^n) : (configuration (encode n (carrier n z)) (generate (2*z+1))).sum = z := by
  rw [carrier_value n z h]
  exact arbitrary_population z
end SignalY.ExtendedCarrier
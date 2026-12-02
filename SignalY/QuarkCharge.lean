import SignalY.AtomicNuclearBridge
namespace SignalY.QuarkCharge
open NuclearTransition
 def upCount (a : Nucleus) : Nat := 2*a.p+a.n
 def downCount (a : Nucleus) : Nat := a.p+2*a.n
 def chargeThirds (a : Nucleus) : Int := 2*(upCount a : Int)-(downCount a : Int)
 theorem nuclear_charge (a : Nucleus) : chargeThirds a = 3*(a.p : Int) := by
  simp [chargeThirds,upCount,downCount]; omega
 theorem quark_count (a : Nucleus) : upCount a + downCount a = 3*baryons a := by
  simp [upCount,downCount,baryons]; omega
 theorem beta_up (a : Nucleus) (h : 0 < a.n) : upCount (betaMinus a) = upCount a + 1 := by
  simp [upCount,betaMinus]; omega
 theorem beta_down (a : Nucleus) (h : 0 < a.n) : downCount (betaMinus a) + 1 = downCount a := by
  simp [downCount,betaMinus]; omega
 theorem beta_charge (a : Nucleus) : chargeThirds (betaMinus a) - 3 = chargeThirds a := by
  rw [nuclear_charge,nuclear_charge]; simp [betaMinus]; omega
open SignalY.CompressedTransport
 theorem packed_count (a : Nucleus) : transport (fun x y => x = 3*y) (pack (upCount a+downCount a)) (pack (baryons a)) := (relation_recovery _ _ _).mpr (quark_count a)
#print axioms nuclear_charge
#print axioms quark_count
#print axioms beta_up
#print axioms beta_down
#print axioms beta_charge
#print axioms packed_count
end SignalY.QuarkCharge
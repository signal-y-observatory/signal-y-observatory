import SignalY.AtomicConservation
namespace SignalY.NuclearTransition
open SignalY.CompressedTransport
structure Nucleus where
  p : Nat
  n : Nat
def baryons (a : Nucleus) : Nat := a.p + a.n
def betaMinus (a : Nucleus) : Nucleus := ⟨a.p+1,a.n-1⟩
def betaPlus (a : Nucleus) : Nucleus := ⟨a.p-1,a.n+1⟩
theorem minus_baryons (a : Nucleus) (h : 0 < a.n) : baryons (betaMinus a) = baryons a := by
  simp [baryons,betaMinus]; omega
theorem plus_baryons (a : Nucleus) (h : 0 < a.p) : baryons (betaPlus a) = baryons a := by
  simp [baryons,betaPlus]; omega
theorem minus_charge (a : Nucleus) : ((betaMinus a).p : Int) - 1 = (a.p : Int) := by
  simp [betaMinus]
theorem plus_charge (a : Nucleus) (h : 0 < a.p) : ((betaPlus a).p : Int) + 1 = (a.p : Int) := by
  simp [betaPlus]; omega
theorem minus_lepton : (1 : Int) + (-1) = 0 := by decide
theorem plus_lepton : (-1 : Int) + 1 = 0 := by decide
theorem packed_beta (a : Nucleus) (h : 0 < a.n) : transport (fun x y => x = y ∧ baryons (betaMinus a) = baryons a) (pack (baryons a)) (pack (baryons (betaMinus a))) := by
  exact (relation_recovery _ _ _).mpr ⟨(minus_baryons a h).symm,minus_baryons a h⟩
#print axioms minus_baryons
#print axioms plus_baryons
#print axioms minus_charge
#print axioms plus_charge
#print axioms minus_lepton
#print axioms plus_lepton
#print axioms packed_beta
end SignalY.NuclearTransition
import SignalY.NuclearTransition
namespace SignalY.AtomicNuclearBridge
open AtomicConstitution NuclearTransition
 def nucleus (a : Atom) : Nucleus := ⟨protons a,a.neutrons⟩
 theorem mass_bridge (a : Atom) : baryons (nucleus a) = mass a := rfl
 theorem beta_mass (a : Atom) (h : 0 < a.neutrons) : baryons (betaMinus (nucleus a)) = mass a := (minus_baryons (nucleus a) h).trans (mass_bridge a)
 theorem beta_identity_change (a : Atom) : (betaMinus (nucleus a)).p ≠ protons a := by
  simp [betaMinus,nucleus]
 theorem beta_atomic_charge (a : Atom) : ((betaMinus (nucleus a)).p : Int) - (a.electrons : Int) - 1 = charge a := by
  simp [betaMinus,nucleus,charge]; omega
 theorem beta_constitution (a b : Atom) (h : nucleus b = betaMinus (nucleus a)) (hn : 0 < a.neutrons) : mass b = mass a ∧ protons b = protons a + 1 := by
  constructor
  · rw [← mass_bridge b,h]; exact beta_mass a hn
  · exact congrArg Nucleus.p h
#print axioms mass_bridge
#print axioms beta_mass
#print axioms beta_identity_change
#print axioms beta_atomic_charge
#print axioms beta_constitution
end SignalY.AtomicNuclearBridge
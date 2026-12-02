import SignalY.CompositionReplay
namespace SignalY.AtomicConstitution
open SignalY.Recovery SignalY.ElementCarrier
 structure Atom where
  element : DomainStructure.Element
  neutrons : Nat
  electrons : Nat
 def protons (a : Atom) : Nat := DomainStructure.atomicNumber a.element
 def mass (a : Atom) : Nat := protons a + a.neutrons
 def charge (a : Atom) : Int := (protons a : Int) - (a.electrons : Int)
 def SameIsotope (a b : Atom) : Prop := a.element = b.element ∧ a.neutrons = b.neutrons
 theorem mass_recovery (a : Atom) : mass a - protons a = a.neutrons := by
  unfold mass; omega
 theorem electron_recovery (a : Atom) : (protons a : Int) - charge a = a.electrons := by
  unfold charge; omega
 theorem isotope_mass (a b : Atom) (h : SameIsotope a b) : mass a = mass b := by
  unfold SameIsotope at h
  unfold mass protons
  rw [h.1,h.2]
 theorem atomic_carrier (a : Atom) : encode 5 (elementWord a.element) + 1 = protons a := element_atomic a.element
 theorem constitution_recovery (a b : Atom) (he : elementWord a.element = elementWord b.element) (hm : mass a = mass b) (hc : charge a = charge b) : a = b := by
  have h := element_injective _ _ he
  have hp : protons a = protons b := congrArg DomainStructure.atomicNumber h
  have hn := mass_recovery a
  have hn2 := mass_recovery b
  have hne : a.neutrons = b.neutrons := by omega
  have h1 := electron_recovery a
  have h2 := electron_recovery b
  have hel : a.electrons = b.electrons := by omega
  cases a; cases b; simp_all
end SignalY.AtomicConstitution
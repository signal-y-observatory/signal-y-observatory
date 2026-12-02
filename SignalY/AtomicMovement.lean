import SignalY.AtomicConstitution
namespace SignalY.AtomicMovement
open SignalY.AtomicConstitution
 def isotope (a : Atom) (n : Nat) : Atom := {a with neutrons := n}
 def ion (a : Atom) (e : Nat) : Atom := {a with electrons := e}
 theorem isotope_element (a : Atom) (n : Nat) : (isotope a n).element = a.element := rfl
 theorem isotope_charge (a : Atom) (n : Nat) : charge (isotope a n) = charge a := rfl
 theorem ion_nucleus (a : Atom) (e : Nat) : SameIsotope a (ion a e) := ⟨rfl,rfl⟩
 theorem ion_mass (a : Atom) (e : Nat) : mass (ion a e) = mass a := rfl
 theorem movement_commutes (a : Atom) (n e : Nat) : ion (isotope a n) e = isotope (ion a e) n := rfl
 theorem movement_recovery (a : Atom) (n e : Nat) : ion (isotope (ion (isotope a n) e) a.neutrons) a.electrons = a := by cases a; rfl
end SignalY.AtomicMovement
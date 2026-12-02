import SignalY.AtomicMovement
import SignalY.CompressedTransport
namespace SignalY.AtomicConservation
open AtomicConstitution AtomicMovement

def transfer (a b : Atom) (k : Nat) : Atom × Atom := (ion a (a.electrons-k), ion b (b.electrons+k))
theorem charge_conserved (a b : Atom) (k : Nat) (h : k <= a.electrons) : charge (transfer a b k).1 + charge (transfer a b k).2 = charge a + charge b := by
  simp only [transfer, ion, charge, protons]
  omega
theorem nuclei_preserved (a b : Atom) (k : Nat) : SameIsotope a (transfer a b k).1 ∧ SameIsotope b (transfer a b k).2 := ⟨ion_nucleus _ _, ion_nucleus _ _⟩
theorem electrons_conserved (a b : Atom) (k : Nat) (h : k <= a.electrons) : (transfer a b k).1.electrons + (transfer a b k).2.electrons = a.electrons + b.electrons := by
  simp only [transfer, ion]
  omega
theorem reverse_transfer (a b : Atom) (k : Nat) (h : k <= a.electrons) : transfer (transfer a b k).2 (transfer a b k).1 k = (b,a) := by
  have ha : a.electrons-k+k = a.electrons := by omega
  have hb : b.electrons+k-k = b.electrons := by omega
  cases a; cases b; simp_all [transfer, ion]
open SignalY.CompressedTransport
theorem packed_charge_law (a b : Atom) (k : Nat) (h : k <= a.electrons) : transport (fun x y => charge (transfer a b x).1 + charge (transfer a b x).2 = charge a + charge b ∧ x = y) (pack k) (pack k) := by
  apply (relation_recovery _ _ _).mpr
  exact ⟨charge_conserved a b k h, rfl⟩
#print axioms charge_conserved
#print axioms nuclei_preserved
#print axioms electrons_conserved
#print axioms reverse_transfer
#print axioms packed_charge_law
end SignalY.AtomicConservation
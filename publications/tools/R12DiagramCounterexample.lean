-- O = Z/8; the endomorphisms are multiplication maps.
-- The map x ↦ 2*x kills O[2] = {0,4}.
theorem killsTwoTorsion (x : Fin 8) (hx : 2 * x = 0) : (2 : Fin 8) * x = 0 := hx

-- The same map commutes with every endomorphism, including the invisible ones.
theorem central (y : Fin 8) : (2 : Fin 8) * y = y * 2 := by decide +revert

-- Its product with another invisible endomorphism (itself) is nonzero.
theorem notAnnihilator : (2 : Fin 8) * 2 ≠ 0 := by decide

#print axioms central
#print axioms notAnnihilator

def Invisible (a : Fin 8) : Prop :=
  ∀ x : Fin 8, 2 * x = 0 → a * x = 0

def Central (a : Fin 8) : Prop :=
  ∀ b : Fin 8, Invisible b → a * b = b * a

def Annihilator (a : Fin 8) : Prop :=
  ∀ b : Fin 8, Invisible b → a * b = 0 ∧ b * a = 0

theorem unrestricted_diagram_false :
    ∃ a : Fin 8, Invisible a ∧ Central a ∧ ¬ Annihilator a := by
  have inv2 : Invisible 2 := killsTwoTorsion
  refine ⟨2, inv2, ?_, ?_⟩
  · intro b _
    exact central b
  · intro hann
    exact notAnnihilator (hann 2 inv2).1

#print axioms unrestricted_diagram_false

import SignalY.Leech
namespace SignalY.Leech
theorem locked_reflection_cycle {A B : Type} {root : Tracework.Rel A B} {n k : Nat}
    (s : SignalY.ThreeLatticeSequence.LockedState A B root (k+n))
    (a b : Fin 24 → Int) (ha : LeechMember a) (hb : LeechMember b) :
    (SignalY.ThreeLatticeSequence.advance s).relation = root ∧
    LeechMember (affineThird a b) ∧ affineThird a (affineThird a b) = b :=
  ⟨SignalY.ThreeLatticeSequence.advance_locked s, affine_locked_movement a b ha hb⟩
#print axioms locked_reflection_cycle
end SignalY.Leech
namespace SignalY.Leech
-- The next observation inherits the already locked lower Golay carrier.
-- It does not introduce a second affine root.
theorem inherited_observation (a b : Fin 24 → Int)
    (ha : LeechMember a) (hb : LeechMember b) :
    LeechMember (affineThird a b) ∧
    affineThird a (affineThird a b) = b ∧
    (∃ p : Int, (p = 0 ∨ p = 1) ∧
      (∀ i, affineThird a b i % 2 = p) ∧
      GolayMember (residueWord (affineThird a b) p) ∧
      encode24 (recoverMessage (residueWord (affineThird a b) p)) =
        residueWord (affineThird a b) p) := by
  obtain ⟨hc, hr⟩ := affine_locked_movement a b ha hb
  have hcCopy := hc
  obtain ⟨p, hp, hpar, hg, _⟩ := hcCopy
  exact ⟨hc, hr, p, hp, hpar, hg, codeword_roundtrip _ hg⟩
#print axioms inherited_observation
end SignalY.Leech
namespace SignalY.Leech
theorem inherited_sequence (a b : Fin 24 → Int)
    (ha : LeechMember a) (hb : LeechMember b) (n : Nat) :
    LeechMember (Nat.rec b (fun _ x => affineThird a x) n) := by
  induction n with
  | zero => exact hb
  | succ n ih => exact (inherited_observation a _ ha ih).1
#print axioms inherited_sequence
end SignalY.Leech
namespace SignalY.Leech
def observationPath (b : Fin 24 → Int) (anchors : List (Fin 24 → Int)) :=
  anchors.foldl (fun x a => affineThird a x) b
theorem inherited_path (b : Fin 24 → Int) (anchors : List (Fin 24 → Int))
    (hb : LeechMember b) (ha : ∀ a ∈ anchors, LeechMember a) :
    LeechMember (observationPath b anchors) := by
  induction anchors generalizing b with
  | nil => exact hb
  | cons a rest ih =>
    exact ih _ (inherited_observation a b (ha a (by simp)) hb).1
      (fun x hx => ha x (by simp [hx]))
theorem observation_path_reverse (b : Fin 24 → Int) (anchors : List (Fin 24 → Int)) :
    observationPath (observationPath b anchors) anchors.reverse = b := by
  induction anchors generalizing b with
  | nil => rfl
  | cons a rest ih =>
    simp only [observationPath, List.foldl_cons, List.reverse_cons, List.foldl_append, List.foldl_nil] at *
    rw [ih]
    exact affine_reverse a b
#print axioms inherited_path
#print axioms observation_path_reverse
end SignalY.Leech

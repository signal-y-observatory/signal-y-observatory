import AffineCoverRankZero

/-! Over the binary field the entire nonempty affine-flat family is recovered
by point cardinality and closure under the translated displacement a-b+c.
Equal point counts do not identify equal affine shapes. -/
namespace SignalY.AffineCover
open Finset
noncomputable section

def displacementClosed {n : ℕ} (S : Finset (V n)) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a-b+c ∈ S

theorem flat_displacement_closed {n d : ℕ} {S : Finset (V n)}
    (h : S ∈ affineFlats n d) : displacementClosed S := by
  classical
  unfold affineFlats at h
  obtain ⟨A,_,_,he⟩ := (mem_filter.mp h).2
  intro a ha b hb c hc
  have ha' : a ∈ A := by change a ∈ (A : Set (V n)); rw [← he]; exact ha
  have hb' : b ∈ A := by change b ∈ (A : Set (V n)); rw [← he]; exact hb
  have hc' : c ∈ A := by change c ∈ (A : Set (V n)); rw [← he]; exact hc
  have hm := A.smul_vsub_vadd_mem (1 : ZMod 2) ha' hb' hc'
  change (1 : ZMod 2) • (a-b) + c ∈ A at hm
  rw [one_smul] at hm
  change a-b+c ∈ (S : Set (V n))
  rw [he]
  exact hm

/-- The two scalar choices in F₂ turn ternary displacement closure into
the precise affine-subspace axiom. Cardinality recovers direction rank. -/
theorem flat_iff_card_and_displacements (n d : ℕ) (S : Finset (V n)) :
    S ∈ affineFlats n d ↔ S.card = 2^(n-d) ∧ displacementClosed S := by
  classical
  constructor
  · intro h
    exact ⟨flat_card h, flat_displacement_closed h⟩
  · rintro ⟨hs,hclosure⟩
    let A : AffineSubspace (ZMod 2) (V n) :=
      { carrier := (S : Set (V n))
        smul_vsub_vadd_mem' := by
          intro t a b c ha hb hc
          fin_cases t
          · change (0 : ZMod 2) • (a-b) + c ∈ (S : Set (V n))
            simpa using hc
          · change (1 : ZMod 2) • (a-b) + c ∈ (S : Set (V n))
            simpa using hclosure a ha b hb c hc }
    have hS : 0 < S.card := by rw [hs]; positivity
    obtain ⟨x,hx⟩ := card_pos.mp hS
    have hxA : x ∈ A := hx
    let e : ↥S ≃ A.direction :=
      { toFun := fun y => ⟨(y : V n) -ᵥ x,
          AffineSubspace.vsub_mem_direction (show (y : V n) ∈ A from y.property) hxA⟩
        invFun := fun v => ⟨(v : V n) +ᵥ x,
          show (v : V n) +ᵥ x ∈ A from AffineSubspace.vadd_mem_of_mem_direction v.property hxA⟩
        left_inv := fun y => Subtype.ext (vsub_vadd (y : V n) x)
        right_inv := fun v => Subtype.ext (vadd_vsub (v : V n) x) }
    have hcard : S.card = 2 ^ Module.finrank (ZMod 2) A.direction := by
      rw [← Fintype.card_coe,Fintype.card_congr e,Module.card_eq_pow_finrank (K := ZMod 2),ZMod.card]
    have hr : Module.finrank (ZMod 2) A.direction = n-d :=
      Nat.pow_right_injective (by decide : 2 ≤ (2 : ℕ)) (hcard.symm.trans hs)
    unfold affineFlats
    exact mem_filter.mpr ⟨mem_univ _,A,⟨x,hxA⟩,hr,rfl⟩

theorem four_point_flat_gate {n : ℕ} (hn : 2 ≤ n) (S : Finset (V n))
    (hs : S.card = 4) :
    S ∈ affineFlats n (n-2) ↔ displacementClosed S := by
  rw [flat_iff_card_and_displacements,hs,show n-(n-2)=2 by omega]
  norm_num

def axis (i : Fin 3) : V 3 := fun j => if j = i then 1 else 0

def planeFour : Finset (V 3) := {0,axis 0,axis 1,axis 0+axis 1}

def basisFour : Finset (V 3) := {0,axis 0,axis 1,axis 2}

theorem plane_four_card : planeFour.card = 4 := by decide

theorem basis_four_card : basisFour.card = 4 := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
theorem plane_four_closed : displacementClosed planeFour := by
  unfold displacementClosed
  decide

theorem basis_four_missing_corner : axis 0 - 0 + axis 1 ∉ basisFour := by decide

theorem basis_four_not_closed : ¬ displacementClosed basisFour := by
  intro h
  exact basis_four_missing_corner (h (axis 0) (by decide) 0 (by decide) (axis 1) (by decide))

theorem plane_four_is_flat : planeFour ∈ affineFlats 3 1 := by
  exact (four_point_flat_gate (n := 3) (by decide) planeFour plane_four_card).mpr plane_four_closed

theorem basis_four_not_flat : basisFour ∉ affineFlats 3 1 := by
  intro h
  exact basis_four_not_closed (flat_displacement_closed h)

theorem equal_size_different_admission :
    (∃ H ⊆ affineFlats 3 1, omitted H = univ \ planeFour) ∧
    ¬ (∃ H ⊆ affineFlats 3 1, omitted H = univ \ basisFour) := by
  classical
  have hp : univ \ (univ \ planeFour) = planeFour := by ext x; simp
  have hb : univ \ (univ \ basisFour) = basisFour := by ext x; simp
  have hpCard : (univ \ (univ \ planeFour)).card = 2^(3-1) := by rw [hp,plane_four_card]; decide
  have hbCard : (univ \ (univ \ basisFour)).card = 2^(3-1) := by rw [hb,basis_four_card]; decide
  constructor
  · apply (one_flat_gate (d := 1) (univ \ planeFour) hpCard).mpr
    rw [hp]
    exact plane_four_is_flat
  · intro h
    have hh := (one_flat_gate (d := 1) (univ \ basisFour) hbCard).mp h
    rw [hb] at hh
    exact basis_four_not_flat hh

theorem equal_omitted_counts :
    (univ \ planeFour).card = 4 ∧ (univ \ basisFour).card = 4 := by
  rw [binary_complement_card, binary_complement_card, plane_four_card,basis_four_card]
  decide

end
end SignalY.AffineCover

#print axioms SignalY.AffineCover.flat_displacement_closed
#print axioms SignalY.AffineCover.flat_iff_card_and_displacements
#print axioms SignalY.AffineCover.four_point_flat_gate
#print axioms SignalY.AffineCover.plane_four_card
#print axioms SignalY.AffineCover.basis_four_card
#print axioms SignalY.AffineCover.plane_four_closed
#print axioms SignalY.AffineCover.basis_four_missing_corner
#print axioms SignalY.AffineCover.basis_four_not_closed
#print axioms SignalY.AffineCover.plane_four_is_flat
#print axioms SignalY.AffineCover.basis_four_not_flat
#print axioms SignalY.AffineCover.equal_size_different_admission
#print axioms SignalY.AffineCover.equal_omitted_counts

import SignalY.LeechCoordinateRecovery
namespace SignalY.Leech
theorem full_rank_carrier (z : Fin 24 → Int) :
    LeechMember (fun i => 8*z i) := by
  have h := inherited_even_lift_movement (fun _ => 0) leech_zero z
  simpa using h

theorem full_rank_recovery (z w : Fin 24 → Int)
    (h : (fun i => 8*z i) = (fun i => 8*w i)) : z=w := by
  funext i
  have e := congrFun h i
  omega

theorem full_rank_affine (x : Fin 24 → Int) (hx : LeechMember x)
    (z : Fin 24 → Int) :
    LeechMember (fun i => x i+8*z i) ∧
    (∀ i, (x i+8*z i-x i)/8=z i) := by
  refine ⟨inherited_even_lift_movement x hx z, ?_⟩
  intro i
  omega
#print axioms full_rank_carrier
#print axioms full_rank_recovery
#print axioms full_rank_affine
end SignalY.Leech

namespace SignalY.Leech
theorem residue_representative (x : Fin 24 → Int) (hx : LeechMember x) :
    LeechMember (fun i => x i % 8) := by
  have h := inherited_even_lift_movement x hx (fun i => -(x i / 8))
  have e : (fun i => x i+8*(-(x i/8))) = (fun i => x i%8) := by
    funext i
    omega
  exact e ▸ h

theorem finite_residue_decomposition (x : Fin 24 → Int) (hx : LeechMember x) :
    ∃ r : Fin 24 → Int, ∃ z : Fin 24 → Int,
      LeechMember r ∧ (∀ i, 0 ≤ r i ∧ r i < 8) ∧
      x = (fun i => r i+8*z i) := by
  refine ⟨fun i => x i%8, fun i => x i/8, residue_representative x hx, ?_, ?_⟩
  · intro i
    change 0 ≤ x i % 8 ∧ x i % 8 < 8
    omega
  · funext i
    change x i = x i % 8 + 8 * (x i / 8)
    omega

theorem finite_residue_unique (r s z w : Fin 24 → Int)
    (hr : ∀ i, 0 ≤ r i ∧ r i < 8)
    (hs : ∀ i, 0 ≤ s i ∧ s i < 8)
    (h : (fun i => r i+8*z i) = (fun i => s i+8*w i)) :
    r=s ∧ z=w := by
  constructor <;> funext i
  all_goals have e := congrFun h i
  all_goals have a := hr i
  all_goals have b := hs i
  all_goals omega
#print axioms residue_representative
#print axioms finite_residue_decomposition
#print axioms finite_residue_unique
end SignalY.Leech

namespace SignalY.Leech
theorem residue_equivalence (x y : Fin 24 → Int) :
    (∀ i, x i%8=y i%8) ↔ ∃ z : Fin 24 → Int, y=(fun i => x i+8*z i) := by
  constructor
  · intro h
    refine ⟨fun i => y i/8-x i/8, ?_⟩
    funext i
    have e := h i
    change y i=x i+8*(y i/8-x i/8)
    omega
  · rintro ⟨z,rfl⟩ i
    change x i%8=(x i+8*z i)%8
    omega

theorem residue_carrier_exact (x : Fin 24 → Int) :
    LeechMember x ↔ LeechMember (fun i => x i%8) := by
  constructor
  · exact residue_representative x
  · intro h
    have e := inherited_even_lift_movement (fun i => x i%8) h (fun i => x i/8)
    have eq : (fun i => x i%8+8*(x i/8))=x := by
      funext i
      omega
    exact eq ▸ e

theorem finite_residue_index_bound (x : Fin 24 → Int) :
    ∃ r : Fin 24 → Fin 8, ∀ i, (r i : Nat) = (x i%8).toNat := by
  refine ⟨fun i => ⟨(x i%8).toNat, ?_⟩, fun i => rfl⟩
  have h : 0 ≤ x i%8 ∧ x i%8<8 := by omega
  omega
#print axioms residue_equivalence
#print axioms residue_carrier_exact
#print axioms finite_residue_index_bound
end SignalY.Leech

namespace SignalY.Leech
theorem residue_parameters_injective (x y : Fin 24 → Int) (m : Int)
    (hx : ∀ i, 0 ≤ x i ∧ x i < 8) (hy : ∀ i, 0 ≤ y i ∧ y i < 8)
    (hm : m=0 ∨ m=1)
    (px : ∀ i, x i%2=m) (py : ∀ i, y i%2=m)
    (hd : ∀ i, lowCoordinate (x i) m=lowCoordinate (y i) m)
    (hq : ∀ i, (liftCoordinate (x i) m)%2=(liftCoordinate (y i) m)%2) :
    x=y := by
  funext i
  have a := coordinate_reconstruct (x i) m (px i) hm
  have b := coordinate_reconstruct (y i) m (py i) hm
  have c := hd i
  have d := hq i
  have e := hx i
  have f := hy i
  have g : lowCoordinate (x i) m=0 ∨ lowCoordinate (x i) m=1 := by
    unfold lowCoordinate
    omega
  omega

theorem quotient_parameter_arithmetic :
    2 * 4096 * 2^23 = (2:Nat)^36 ∧
    8^24 = (2:Nat)^36 * 2^36 := by decide
#print axioms residue_parameters_injective
#print axioms quotient_parameter_arithmetic
end SignalY.Leech

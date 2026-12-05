import SignalY.ConditionalCentralLifting

/-! §7.328.3: an additive obstruction modulo 16, not a group/Lie
counterexample. Both second-center tests reject the same movement. -/
namespace SignalY.NonsaturationRejection
open SignalY.SecondCenterCoefficients SignalY.SecondCenterMatrixReturns
open SignalY.SecondCenterGroupDiscrepancy SignalY.SecondCenterCorrespondence
open SignalY.AllDepthCenter SignalY.UniformCentralStages SignalY.HigherCenterScalar SignalY.SecondCenterDecomposition

def exponents := uniform 2 4
abbrev admitted (N : Matrix 2) := Admitted 2 exponents N
abbrev lie2 (N : Matrix 2) := LieLayer 2 exponents 2 N
abbrev group2 (N : Matrix 2) := GroupLayer 2 exponents 3 2 N
def twice (N : Matrix 2) : Matrix 2 := fun i j => 2 * N i j
def motion : Matrix 2 := elementary 0 1 2
def test : Matrix 2 := elementary 0 0 2

theorem admitted_iff_even (N : Matrix 2) : admitted N ↔ ∀ i j, (2 : Int) ∣ N i j :=
  uniform_admitted 2 4 N

theorem second_layer_formula (N : Matrix 2) (h : admitted N) :
    (group2 N ↔ UniformShape 2 4 2 N) ∧ (lie2 N ↔ UniformShape 2 4 2 N) :=
  uniform_stage 2 (by decide) 4 2 3 0 (by decide) (by decide) N h

theorem both_layers_agree (N : Matrix 2) (h : admitted N) : group2 N ↔ lie2 N :=
  (second_layer_formula N h).1.trans (second_layer_formula N h).2.symm

def DoubledShape (N : Matrix 2) :=
  ∃ t : Int, 4 ∣ t ∧ ∀ i j, 8 ∣ N i j - (if i=j then t else 0)

theorem doubled_layer_formula (N : Matrix 2) :
    (∃ D, admitted D ∧ lie2 D ∧ RowCongruent 2 exponents N (twice D)) ↔ DoubledShape N := by
  constructor
  · rintro ⟨D,adm,lie,eq⟩
    obtain ⟨s,hs,h⟩ := (second_layer_formula D adm).2.1 lie
    refine ⟨2*s,?_,?_⟩
    · obtain ⟨k,hk⟩ := hs
      exact ⟨k,by omega⟩
    · intro i j
      have hh := h i j
      have hr := eq i j
      change (16 : Int) ∣ N i j - 2*D i j at hr
      change (4 : Int) ∣ D i j - (if i=j then s else 0) at hh
      have h8 : (8 : Int) ∣ 2 * (D i j - (if i=j then s else 0)) := by
        obtain ⟨k,hk⟩ := hh
        exact ⟨k,by omega⟩
      have hsum := Int.dvd_add (Int.dvd_trans (by decide : (8 : Int) ∣ 16) hr) h8
      refine ⟨hsum.choose,?_⟩
      have hh := hsum.choose_spec
      by_cases e : i=j <;> simp only [e,ite_true,ite_false] at hh ⊢ <;> omega
  · rintro ⟨t,⟨s,rfl⟩,ht⟩
    let D : Matrix 2 := fun i j => (if i=j then 2*s else 0) +
      4 * ((N i j - (if i=j then 4*s else 0))/8)
    have hd (i j : Fin 2) : D i j - (if i=j then 2*s else 0) =
        4*((N i j - (if i=j then 4*s else 0))/8) := by simp [D] <;> omega
    have adm : admitted D := (admitted_iff_even D).2 (by
      intro i j
      by_cases e : i=j
      · exact ⟨s+2*((N i j - 4*s)/8),by simp [D,e]; omega⟩
      · exact ⟨2*(N i j/8),by simp [D,e]; omega⟩)
    refine ⟨D,adm,(second_layer_formula D adm).2.2 ⟨2*s,⟨s,rfl⟩,?_⟩,?_⟩
    · intro i j
      change (4 : Int) ∣ D i j - (if i=j then 2*s else 0)
      rw [hd]
      exact Int.dvd_mul_right _ _
    · intro i j
      change (16 : Int) ∣ N i j - 2*D i j
      have hh := Int.ediv_mul_cancel (ht i j)
      have h0 : N i j - 2*D i j = 0 := by
        by_cases e : i=j <;> simp only [D,e,ite_true,ite_false] at hh ⊢ <;> omega
      rw [h0]
      exact Int.dvd_zero _

private theorem motion_even : admitted motion := (admitted_iff_even motion).2 (by
  intro i j
  by_cases h : i=0 ∧ j=1 <;> simp [motion,elementary,h])

private theorem test_even : admitted test := (admitted_iff_even test).2 (by
  intro i j
  by_cases h : i=0 ∧ j=0 <;> simp [test,elementary,h])

private theorem twice_motion_even : admitted (twice motion) := (admitted_iff_even _).2
  (fun i j => ⟨motion i j,rfl⟩)

theorem doubled_motion_in_layer : lie2 (twice motion) := by
  apply (second_layer_formula (twice motion) twice_motion_even).2.2
  refine ⟨0,by decide,?_⟩
  intro i j
  by_cases h : i=0 ∧ j=1 <;> simp [twice,motion,elementary,h]

theorem doubled_motion_not_in_doubled_layer :
    ¬ ∃ D, admitted D ∧ lie2 D ∧ RowCongruent 2 exponents (twice motion) (twice D) := by
  intro h
  obtain ⟨s,_,hh⟩ := (doubled_layer_formula (twice motion)).1 h
  have bad : (8 : Int) ∣ 4 := hh 0 1
  exact (by decide : ¬ (8 : Int) ∣ 4) bad

theorem commutator_witnesses :
    commutator motion test 0 1 = -4 ∧
    commutator (commutator motion test) test 0 1 = 8 ∧
    discrepancy (discrepancy motion test 3) test 3 0 1 % 16 = 8 := by
  decide

theorem explicit_rejection : ¬ lie2 motion ∧ ¬ group2 motion := by
  constructor
  · intro h
    have r := h test test_even test test_even
    have hr := r 0 1
    change (16 : Int) ∣ commutator (commutator motion test) test 0 1 at hr
    rw [commutator_witnesses.2.1] at hr
    exact (by decide : ¬ (16 : Int) ∣ 8) hr
  · intro h
    have r := h test test_even test test_even
    have hr := r 0 1
    change (16 : Int) ∣ discrepancy (discrepancy motion test 3) test 3 0 1 at hr
    have hz := Int.emod_eq_zero_of_dvd hr
    rw [commutator_witnesses.2.2] at hz
    contradiction

#print axioms both_layers_agree
#print axioms doubled_layer_formula
#print axioms doubled_motion_in_layer
#print axioms doubled_motion_not_in_doubled_layer
#print axioms explicit_rejection
end SignalY.NonsaturationRejection

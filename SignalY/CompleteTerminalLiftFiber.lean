import SignalY.TerminalDigitLoss

/-! §7.329.3: the full originating lift and its exact central test variation. -/
namespace SignalY.CompleteTerminalLiftFiber

section RowClasses
open SignalY.ExactTerminalReduction SignalY.SecondCenterCoefficients
open SignalY.SecondCenterMatrixReturns SignalY.SecondCenterGroupDiscrepancy
open SignalY.SecondCenterCorrespondence SignalY.HigherCenterScalar SignalY.AllDepthCenter

theorem same_reduction_iff_terminal_difference {q : Nat} (p : Int) (hp : p ≠ 0)
    (a : Fin q → Nat) (pos : ∀ i, 0 < a i) (N N₀ : Matrix q)
    (hN : Admitted p a N) (h₀ : Admitted p a N₀) :
    reduce p a pos (cls p a N hN) = reduce p a pos (cls p a N₀ h₀) ↔
      RowZero p a (scale p (matSub N N₀)) := by
  constructor
  · intro h
    have c : RowCongruent p (lower a) N N₀ := Quotient.exact h
    intro i j
    exact (terminal_coordinate hp (pos i) (N i j - N₀ i j)).1 (c i j)
  · intro h
    apply Quotient.sound
    intro i j
    exact (terminal_coordinate hp (pos i) (N i j - N₀ i j)).2 (h i j)

theorem terminal_difference_admitted {q : Nat} (p : Int) (a : Fin q → Nat)
    (N N₀ : Matrix q) (hN : Admitted p a N) (h₀ : Admitted p a N₀) :
    Admitted p a (matSub N N₀) := fun i j => Int.dvd_sub (hN i j) (h₀ i j)

theorem fiber_translation {q : Nat} (p : Int) (hp : p ≠ 0) (a : Fin q → Nat)
    (pos : ∀ i, 0 < a i) (base z : RingClass p a) :
    reduce p a pos z = reduce p a pos base ↔
      ∃ v : RingClass p a, reduce p a pos v = zeroClass p (lower a) ∧
        ringAdd p a base v = z ∧
        ∀ w : RingClass p a, ringAdd p a base w = z → w = v := by
  induction base using Quotient.inductionOn with
  | h A =>
    induction z using Quotient.inductionOn with
    | h B =>
      let v := matSub B.val A.val
      have hv : Admitted p a v := terminal_difference_admitted p a B.val A.val B.property A.property
      have replay : matAdd A.val v = B.val := by
        funext i j
        change A.val i j + (B.val i j - A.val i j) = B.val i j
        omega
      constructor
      · intro same
        refine ⟨cls p a v hv, ?_, ?_, ?_⟩
        · exact (reduce_kernel p hp a pos v hv).2
            ((same_reduction_iff_terminal_difference p hp a pos _ _ B.property A.property).1 same)
        · apply Quotient.sound
          change RowCongruent p a (matAdd A.val v) B.val
          rw [replay]
          exact row_refl p a B.val
        · intro w eq
          induction w using Quotient.inductionOn with
          | h W =>
            have h : RowCongruent p a (matAdd A.val W.val) B.val := Quotient.exact eq
            apply Quotient.sound
            intro i j
            have r := h i j
            change p^a i ∣ A.val i j + W.val i j - B.val i j at r
            change p^a i ∣ W.val i j - (B.val i j - A.val i j)
            rwa [show W.val i j - (B.val i j - A.val i j) = A.val i j + W.val i j - B.val i j by omega]
      · rintro ⟨w, hw, e, _⟩
        rw [← e, (reduce_preserves_operations p a pos 0 _ _).1, hw]
        apply Quotient.sound
        intro i j
        change p^lower a i ∣ (A.val i j + 0) - A.val i j
        simp

end RowClasses

section Operations
open SignalY.AffineSections SignalY.NestedAffineFibers SignalY.PrivateTerminalDirections
open SignalY.InvisibleEndomorphisms SignalY.OrderLoweringFiltration
open SignalY.InvisibleAutomorphismFiltration SignalY.SplitSocleLifting SignalY.ExactGroupCommutator
open SignalY.PenultimateCorrespondence SignalY.AdditiveCentralTests
open SignalY.UniformMaximalExponent SignalY.AssociativeIdealGate
open SignalY.TerminalRightAction SignalY.TerminalUpperCenter
open scoped SignalY.AffineSections

variable {G : Type u} [Carrier G]
local instance (p : Nat) : Carrier (InvisibleMap p G) := invisibleCarrier p

theorem factor_terminal (p : Nat) (n v : InvisibleMap p G) (hv : Terminal p v) :
    adj p n v = n ⋆ₐ v := by
  apply Subtype.ext
  apply obs_ext
  intro z
  change (n.val.map z ⋆ₐ v.val.map z) ⋆ₐ n.val.map (v.val.map z) = _
  rw [n.property _ (hv z), Carrier.rightZero]
  rfl

theorem additive_variation (p : Nat) (n v x : InvisibleMap p G) (hv : Terminal p v) :
    ringBracket (n ⋆ₐ v).val x.val =
      addEnd (ringBracket n.val x.val) (prod p v x).val := by
  change ringBracket (addEnd n.val v.val) x.val = _
  rw [bracket_add_left, terminal_ring_bracket p v x hv]

theorem backward_terminal (p a : Nat) (all : ∀ z : G, Killed p a z)
    (n v : InvisibleMap p G) (hv : Terminal p v) (z : G) :
    (nearUnit p a all (n ⋆ₐ v).val (n ⋆ₐ v).property).backward.map z =
      diff ((nearUnit p a all n.val n.property).backward.map z)
        (v.val.map ((nearUnit p a all n.val n.property).backward.map z)) := by
  let t := nearUnit p a all (n ⋆ₐ v).val (n ⋆ₐ v).property
  let t₀ := nearUnit p a all n.val n.property
  let u := nearUnit p a all v.val v.property
  have factor (y : G) : t.forward.map y = t₀.forward.map (u.forward.map y) := by
    change (near (n ⋆ₐ v).val).map y = _
    rw [← factor_terminal p n v hv, adj_replay]
    rfl
  change t.backward.map z = _
  have e : t.forward.map (u.backward.map (t₀.backward.map z)) = z := by
    rw [factor, u.right, t₀.right]
  have he := congrArg t.backward.map e
  rw [t.left] at he
  rw [← he, square_zero_inverse u rfl (fun y => v.property _ (hv y))]

theorem commutator_variation (p a : Nat) (all : ∀ z : G, Killed p a z)
    (n v x : InvisibleMap p G) (hv : Terminal p v) :
    let t₀ := nearUnit p a all n.val n.property
    let s := nearUnit p a all x.val x.property
    groupDisplacement (nearUnit p a all (n ⋆ₐ v).val (n ⋆ₐ v).property) s =
      addEnd (groupDisplacement t₀ s) (compEnd (prod p v x).val (inverseTail t₀ s)) := by
  dsimp only
  apply obs_ext
  intro z
  let t₀ := nearUnit p a all n.val n.property
  let t := nearUnit p a all (n ⋆ₐ v).val (n ⋆ₐ v).property
  let s := nearUnit p a all x.val x.property
  let y := t₀.backward.map (s.backward.map z)
  change (groupDisplacement t s).map z = (groupDisplacement t₀ s).map z ⋆ₐ (prod p v x).val.map y
  rw [exact_identity t s (n ⋆ₐ v).val x.val rfl rfl,
    exact_identity t₀ s n.val x.val rfl rfl, additive_variation p n v x hv]
  change (addEnd (ringBracket n.val x.val) (prod p v x).val).map
    (t.backward.map (s.backward.map z)) = (ringBracket n.val x.val).map y ⋆ₐ (prod p v x).val.map y
  rw [show t.backward.map (s.backward.map z) = diff y (v.val.map y) from
    backward_terminal p a all n v hv _]
  have vanish (m : Observation G G) (h : KillsLevel p 1 m) :
      m.map (diff y (v.val.map y)) = m.map y := by
    rw [map_diff, h _ (hv y), diff_zero]
  change (ringBracket n.val x.val).map (diff y (v.val.map y)) ⋆ₐ
    (prod p v x).val.map (diff y (v.val.map y)) = _
  rw [vanish (ringBracket n.val x.val) (bracketInvisible p n x).property, vanish _ (prod p v x).property]

theorem additive_lift_equations (p : Nat) (n v : InvisibleMap p G) (hv : Terminal p v) :
    LieCenter p 2 (n ⋆ₐ v).val ↔ ∀ x : InvisibleMap p G,
      LieCenter p 1 (addEnd (ringBracket n.val x.val) (prod p v x).val) := by
  change (∀ x : InvisibleMap p G, LieCenter p 1 (ringBracket (n ⋆ₐ v).val x.val)) ↔ _
  simp only [additive_variation p n v _ hv]

theorem group_lift_equations (p a : Nat) (all : ∀ z : G, Killed p a z)
    (n v : InvisibleMap p G) (hv : Terminal p v) :
    GroupCenter p a all 2 (n ⋆ₐ v) ↔ ∀ x : InvisibleMap p G,
      let t₀ := nearUnit p a all n.val n.property
      let s := nearUnit p a all x.val x.property
      LieCenter p 1 (addEnd (groupDisplacement t₀ s)
        (compEnd (prod p v x).val (inverseTail t₀ s))) := by
  change (∀ x : InvisibleMap p G, GroupCenter p a all 1 (groupStep p a all (n ⋆ₐ v) x)) ↔ _
  have first (w : InvisibleMap p G) : GroupCenter p a all 1 w ↔ LieCenter p 1 w.val := by
    constructor
    · intro h x
      have he : ∀ y, (groupDisplacement (nearUnit p a all w.val w.property)
          (nearUnit p a all x.val x.property)).map y = Carrier.z := by
        intro y
        have hh := h x y
        change y ⋆ₐ (groupDisplacement (nearUnit p a all w.val w.property)
          (nearUnit p a all x.val x.property)).map y = y at hh
        have eq := congrArg (fun w => diff w (y ⋆ₐ Carrier.z))
          (hh.trans (Carrier.rightZero y).symm)
        rwa [diff_common_add, diff_refl, diff_zero] at eq
      exact (membership_with_actual_units (nearUnit p a all w.val w.property)
        (nearUnit p a all x.val x.property) rfl rfl (fun f => ∀ y, f y = Carrier.z)
        (fun _ h y => h _) (fun _ h y => h _)).1 he
    · intro h x y
      change y ⋆ₐ (groupDisplacement (nearUnit p a all w.val w.property)
        (nearUnit p a all x.val x.property)).map y = y
      rw [exact_identity _ _ w.val x.val rfl rfl, h x, Carrier.rightZero]
  have one (x : InvisibleMap p G) :
      GroupCenter p a all 1 (groupStep p a all (n ⋆ₐ v) x) ↔
      LieCenter p 1 (addEnd (groupDisplacement (nearUnit p a all n.val n.property)
        (nearUnit p a all x.val x.property)) (compEnd (prod p v x).val
        (inverseTail (nearUnit p a all n.val n.property) (nearUnit p a all x.val x.property)))) := by
    rw [first]
    change LieCenter p 1 (groupDisplacement (nearUnit p a all (n ⋆ₐ v).val (n ⋆ₐ v).property)
      (nearUnit p a all x.val x.property)) ↔ _
    rw [commutator_variation p a all n v x hv]
  exact ⟨fun h x => (one x).1 (h x), fun h x => (one x).2 (h x)⟩

theorem homogeneous_tests (p a : Nat) (all : ∀ z : G, Killed p a z)
    (n v : InvisibleMap p G) (hv : Terminal p v) :
    (∀ x : InvisibleMap p G,
      LieCenter p 1 (compEnd (prod p v x).val
        (inverseTail (nearUnit p a all n.val n.property) (nearUnit p a all x.val x.property)))) ↔
      LieCenter p 2 v.val := by
  have one (x : InvisibleMap p G) :
      LieCenter p 1 (compEnd (prod p v x).val
        (inverseTail (nearUnit p a all n.val n.property) (nearUnit p a all x.val x.property))) ↔
        LieCenter p 1 (ringBracket v.val x.val) := by
    let w := prod p v x
    let t := nearUnit p a all n.val n.property
    let s := nearUnit p a all x.val x.property
    have hw := right_action_retained p v x hv
    let u := postcompose p w t.backward
    have hu := terminal_postcompose p w t.backward hw
    rw [terminal_ring_bracket p v x hv]
    change LieCenter p 1 (postcompose p u s.backward).val ↔ LieCenter p 1 w.val
    exact (terminal_lie_center_iff p 1 _ (terminal_postcompose p u s.backward hu)).trans
      ((vlayer_unit_iff p 1 u s).trans ((vlayer_unit_iff p 1 w t).trans
        (terminal_lie_center_iff p 1 w hw).symm))
  change (∀ x, _) ↔ (∀ x : InvisibleMap p G, LieCenter p 1 (ringBracket v.val x.val))
  exact ⟨fun h x => (one x).1 (h x), fun h x => (one x).2 (h x)⟩

#print axioms fiber_translation
#print axioms factor_terminal
#print axioms commutator_variation
#print axioms additive_lift_equations
#print axioms group_lift_equations
#print axioms homogeneous_tests
end Operations
end SignalY.CompleteTerminalLiftFiber

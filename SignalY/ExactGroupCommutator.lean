import SignalY.SplitSocleLifting

/-! §7.324.1: compare the group commutator with the ring commutator,
retaining the inverse factors and the exact filtration boundary. -/
namespace SignalY.ExactGroupCommutator
open SignalY.AffineSections SignalY.NestedAffineFibers SignalY.PrivateTerminalDirections
open SignalY.InvisibleEndomorphisms SignalY.OrderLoweringFiltration
open SignalY.InvisibleAutomorphismFiltration SignalY.SplitSocleLifting
open scoped SignalY.AffineSections
variable {G : Type u} [Carrier G]

def ringBracket (n m : Observation G G) := diffEnd (compEnd n m) (compEnd m n)
def inverseTail (t s : Lift (G := G)) := compEnd t.backward s.backward

def bracket (t s : Lift (G := G)) :=
  compEnd t.forward (compEnd s.forward (inverseTail t s))

def groupDisplacement (t s : Lift (G := G)) := diffEnd (bracket t s) ident

def nearUnit (p a : Nat) (all : ∀ x : G, Killed p a x) (n : Observation G G)
    (hn : KillsLevel p 1 n) : Lift (G := G) :=
  ⟨near n, geom (minus n) a, (geometric_two_sided p a all n hn).2,
    (geometric_two_sided p a all n hn).1⟩

theorem diff_common_add (a b c : G) : diff (c ⋆ₐ a) (c ⋆ₐ b) = diff a b := by
  rw [diff_add,diff_refl,Carrier.comm Carrier.z _,Carrier.rightZero]

theorem delta_of_near_products (n m : Observation G G) (x : G) :
    diff ((near n).map ((near m).map x)) ((near m).map ((near n).map x)) =
      (ringBracket n m).map x := by
  rw [near_product n m, near_product m n]
  change diff (x ⋆ₐ ((n.map x ⋆ₐ m.map x) ⋆ₐ n.map (m.map x)))
    (x ⋆ₐ ((m.map x ⋆ₐ n.map x) ⋆ₐ m.map (n.map x))) = _
  rw [diff_common_add,Carrier.comm (m.map x) (n.map x),diff_common_add]
  rfl

theorem exact_identity (t s : Lift (G := G)) (n m : Observation G G)
    (ht : t.forward.map = (near n).map) (hs : s.forward.map = (near m).map)
    (x : G) :
    (groupDisplacement t s).map x =
      (ringBracket n m).map ((inverseTail t s).map x) := by
  let y := t.backward.map (s.backward.map x)
  have recover : s.forward.map (t.forward.map y) = x := by
    dsimp [y]
    rw [t.right,s.right]
  change diff (t.forward.map (s.forward.map y)) x = (ringBracket n m).map y
  rw [← recover,ht,hs]
  exact delta_of_near_products n m y

theorem additive_commutator_level {p i j : Nat} {n m : Observation G G}
    (hn : KillsLevel p i n) (hm : KillsLevel p j m) : KillsLevel p (i+j) (ringBracket n m) :=
  diff_level (product_level hn hm) (by simpa [Nat.add_comm] using product_level hm hn)

theorem group_displacement_level {p i j : Nat} (t s : Lift (G := G)) {n m : Observation G G}
    (ht : t.forward.map = (near n).map) (hs : s.forward.map = (near m).map)
    (hn : KillsLevel p i n) (hm : KillsLevel p j m) :
    KillsLevel p (i+j) (groupDisplacement t s) := by
  intro x hx
  rw [exact_identity t s n m ht hs]
  exact (level_ideal (additive_commutator_level hn hm) (inverseTail t s)).2 x hx

theorem group_fixes_combined_level {p i j : Nat} (t s : Lift (G := G)) {n m : Observation G G}
    (ht : t.forward.map = (near n).map) (hs : s.forward.map = (near m).map)
    (hn : KillsLevel p i n) (hm : KillsLevel p j m) :
    ∀ x, Killed p (i+j) x → (bracket t s).map x = x :=
  (fixes_iff_difference p (i+j) _).2 (group_displacement_level t s ht hs hn hm)

theorem leading_residue {p i j : Nat} (ii : 1 ≤ i) (jj : 1 ≤ j)
    (t s : Lift (G := G)) {n m : Observation G G}
    (ht : t.forward.map = (near n).map) (hs : s.forward.map = (near m).map)
    (hn : KillsLevel p i n) (hm : KillsLevel p j m) :
    KillsLevel p (i+j+1) (diffEnd (groupDisplacement t s) (ringBracket n m)) := by
  have tf : ∀ x, Killed p 1 x → t.forward.map x = x := by
    intro x hx
    rw [ht]
    exact near_on_level (descending ii hn) hx
  have sf : ∀ x, Killed p 1 x → s.forward.map x = x := by
    intro x hx
    rw [hs]
    exact near_on_level (descending jj hm) hx
  have tail : KillsLevel p 1 (diffEnd (inverseTail t s) ident) := by
    apply (fixes_iff_difference p 1 _).1
    intro x hx
    change t.backward.map (s.backward.map x) = x
    rw [inverse_fixes_level sf s.left x hx, inverse_fixes_level tf t.left x hx]
  intro x hx
  change diff ((groupDisplacement t s).map x) ((ringBracket n m).map x) = _
  rw [exact_identity t s n m ht hs,← map_diff]
  exact product_level (additive_commutator_level hn hm) tail x hx

/-- Reversibility is exactly what is needed when testing an ideal (or another
predicate) against the transported commutator. -/
theorem membership_with_actual_units (t s : Lift (G := G)) {n m : Observation G G}
    (ht : t.forward.map = (near n).map) (hs : s.forward.map = (near m).map)
    (J : (G → G) → Prop)
    (stable : ∀ v : Observation G G, J v.map →
      J (compEnd v (inverseTail t s)).map)
    (reflect : ∀ v : Observation G G, J v.map →
      J (compEnd v (compEnd s.forward t.forward)).map) :
    J (groupDisplacement t s).map ↔ J (ringBracket n m).map := by
  constructor
  · intro h
    have hu := reflect _ h
    have eq : (compEnd (groupDisplacement t s) (compEnd s.forward t.forward)).map =
      (ringBracket n m).map := by
      funext x
      change (groupDisplacement t s).map (s.forward.map (t.forward.map x)) = _
      rw [exact_identity t s n m ht hs]
      change (ringBracket n m).map (t.backward.map (s.backward.map
        (s.forward.map (t.forward.map x)))) = _
      rw [s.left,t.left]
    exact eq ▸ hu
  · intro h
    exact (funext (exact_identity t s n m ht hs)).symm ▸ stable _ h

def RightStable (p : Nat) (J : (G → G) → Prop) :=
  ∀ (v n : Observation G G), KillsLevel p 1 n → J v.map → J (compEnd v n).map

def AddStable (J : (G → G) → Prop) :=
  ∀ (v w : Observation G G), J v.map → J w.map → J (addEnd v w).map

theorem right_gate (p : Nat) (J : (G → G) → Prop) (add : AddStable J)
    (right : RightStable p J) (v n : Observation G G) (hn : KillsLevel p 1 n) (hv : J v.map) :
    J (compEnd v (near n)).map := by
  have eq : (compEnd v (near n)).map = (addEnd v (compEnd v n)).map := by
    funext x
    exact v.mapAdd x (n.map x)
  exact eq.symm ▸ add _ _ hv (right _ _ hn hv)

theorem right_ideal_membership {p : Nat} (t s : Lift (G := G)) {n m : Observation G G}
    (ht : t.forward.map = (near n).map) (hs : s.forward.map = (near m).map)
    (hn : KillsLevel p 1 n) (hm : KillsLevel p 1 m)
    (J : (G → G) → Prop) (add : AddStable J) (right : RightStable p J) :
    J (groupDisplacement t s).map ↔ J (ringBracket n m).map := by
  have tf : ∀ x, Killed p 1 x → t.forward.map x = x := fun x h => by
    rw [ht]
    exact near_on_level hn h
  have sf : ∀ x, Killed p 1 x → s.forward.map x = x := fun x h => by
    rw [hs]
    exact near_on_level hm h
  have tb := (fixes_iff_difference p 1 t.backward).1 (inverse_fixes_level tf t.left)
  have sb := (fixes_iff_difference p 1 s.backward).1 (inverse_fixes_level sf s.left)
  have gate (v w : Observation G G) (hw : KillsLevel p 1 (diffEnd w ident)) (hv : J v.map) :
      J (compEnd v w).map := by
    have eq : (compEnd v (near (diffEnd w ident))).map = (compEnd v w).map :=
      funext (fun x => congrArg v.map (near_recovers w x))
    exact eq ▸ right_gate p J add right v _ hw hv
  apply membership_with_actual_units t s ht hs J
  · intro v hv
    exact gate (compEnd v t.backward) s.backward sb (gate v t.backward tb hv)
  · intro v hv
    exact gate (compEnd v s.forward) t.forward ((fixes_iff_difference p 1 _).1 tf)
      (gate v s.forward ((fixes_iff_difference p 1 _).1 sf) hv)

section Counterexample
open SignalY.PrimarySocleObservation
private def exp4 : Fin 2 → Nat := fun _ => 3
private instance : Carrier (PrimaryProduct 2 2 exp4) := productCarrier 2 2 exp4 (by decide)

private def offDiag (row col : Fin 2) : Entries 2 2 exp4 :=
  fun i j => if i = row ∧ j = col then 2 else 0

private theorem offDiag_valid (row col : Fin 2) : Valid (offDiag row col) := by
  intro i j
  unfold offDiag
  split
  · change 16 ∣ (2 : Nat) * 16
    decide
  · change 16 ∣ (0 : Nat) * 16
    decide

private def upper := matrixObservation 2 2 exp4 (by decide) (offDiag 0 1) (offDiag_valid 0 1)
private def lower := matrixObservation 2 2 exp4 (by decide) (offDiag 1 0) (offDiag_valid 1 0)

private theorem offDiag_level (row col : Fin 2) :
    KillsLevel 2 1 (matrixObservation 2 2 exp4 (by decide) (offDiag row col) (offDiag_valid row col)) := by
  apply (level_iff_matrix 2 2 (by decide) exp4 1 _ _).2
  intro i j
  unfold offDiag
  split
  · change 16 ∣ (2 : Nat) * 8
    decide
  · change 16 ∣ (0 : Nat) * 8
    decide

private theorem full16 (x : PrimaryProduct 2 2 exp4) : Killed 2 4 x :=
  mixed_uniform_exponent 2 2 exp4 (by decide) 4 (fun _ => by simp [exp4]) x
private def up := nearUnit 2 4 full16 upper (offDiag_level 0 1)
private def low := nearUnit 2 4 full16 lower (offDiag_level 1 0)
private def witness : PrimaryProduct 2 2 exp4 := fun j => if j = 1 then 1 else 0

private theorem additive_left_coordinate : ((ringBracket upper lower).map witness 0).val = 0 := by
  decide

private theorem group_left_coordinate : ((groupDisplacement up low).map witness 0).val = 8 := by
  decide

theorem additive_span_does_not_suffice :
    ¬ ∃ k : Nat, (scalarEnd k (ringBracket upper lower)).map = (groupDisplacement up low).map := by
  rintro ⟨k,eq⟩
  have pt := congrArg (fun f : PrimaryProduct 2 2 exp4 → PrimaryProduct 2 2 exp4 =>
    (f witness 0).val) eq
  change ((scalarEnd k (ringBracket upper lower)).map witness 0).val =
    ((groupDisplacement up low).map witness 0).val at pt
  rw [group_left_coordinate,scalarEnd_map,product_multiple,additive_left_coordinate] at pt
  simp at pt

end Counterexample

#print axioms exact_identity
#print axioms group_fixes_combined_level
#print axioms leading_residue
#print axioms membership_with_actual_units
#print axioms right_ideal_membership
#print axioms additive_span_does_not_suffice
end SignalY.ExactGroupCommutator

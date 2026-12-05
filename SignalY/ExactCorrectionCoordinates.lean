import SignalY.CoordinateStability

/-! §7.327.1. Recover the ordered correction and retain the reverse matrix
entry in the square-zero conjugation formula. -/
namespace SignalY.ExactCorrectionCoordinates
open SignalY.AffineSections SignalY.NestedAffineFibers SignalY.PrivateTerminalDirections
open SignalY.PrimarySocleObservation SignalY.SocleAutomorphismLift
open SignalY.InvisibleEndomorphisms SignalY.OrderLoweringFiltration
open SignalY.InvisibleAutomorphismFiltration SignalY.SplitSocleLifting SignalY.ExactGroupCommutator
open SignalY.UniformMaximalExponent SignalY.ScalarTerminalCenter
open scoped SignalY.AffineSections
variable {G : Type u} [Carrier G]

def rightReplay (t s : Lift (G := G)) :=
  compEnd (groupDisplacement t s) (compEnd s.forward t.forward)

theorem exact_right_replay (t s : Lift (G := G)) (n m : Observation G G)
    (ht : t.forward.map = (near n).map) (hs : s.forward.map = (near m).map) :
    (rightReplay t s).map = (ringBracket n m).map := by
  funext x
  change (groupDisplacement t s).map (s.forward.map (t.forward.map x)) = _
  rw [exact_identity t s n m ht hs]
  change (ringBracket n m).map
    (t.backward.map (s.backward.map (s.forward.map (t.forward.map x)))) = _
  rw [s.left,t.left]

theorem additive_membership_after_replay (t s : Lift (G := G)) (n m : Observation G G)
    (ht : t.forward.map = (near n).map) (hs : s.forward.map = (near m).map)
    (L : (G → G) → Prop) :
    L (ringBracket n m).map ↔ L (rightReplay t s).map := by
  rw [exact_right_replay t s n m ht hs]

theorem conjugation_difference (t : Lift (G := G)) (n m : Observation G G)
    (ht : t.forward.map = (near n).map) (x : G) :
    diff ((transport t m).map x) (m.map x) =
      (ringBracket n m).map (t.backward.map x) := by
  let y := t.backward.map x
  have hy : t.forward.map y = x := t.right x
  change diff (t.forward.map (m.map y)) (m.map x) = (ringBracket n m).map y
  rw [← hy,ht]
  change diff (m.map y ⋆ₐ n.map (m.map y)) (m.map (y ⋆ₐ n.map y)) = _
  rw [m.mapAdd,diff_common_add]
  rfl

theorem conjugation_multiplicative (t : Lift (G := G)) (m n : Observation G G) :
    (transport t (compEnd m n)).map =
      (compEnd (transport t m) (transport t n)).map := by
  funext x
  change t.forward.map (m.map (n.map (t.backward.map x))) =
    t.forward.map (m.map (t.backward.map (t.forward.map (n.map (t.backward.map x)))))
  rw [t.left]

theorem square_zero_correction (t : Lift (G := G)) (m n : Observation G G)
    (ht : t.forward.map = (near m).map)
    (sq : ∀ x, m.map (m.map x) = Carrier.z) (x : G) :
    diff ((transport t n).map x) (n.map x) =
      diff ((ringBracket m n).map x) (m.map (n.map (m.map x))) := by
  rw [conjugation_difference t m n ht,square_zero_inverse t ht sq,map_diff]
  change diff ((ringBracket m n).map x)
    (diff (m.map (n.map (m.map x))) (n.map (m.map (m.map x)))) = _
  rw [sq,n.mapZero,diff_zero]

section Coordinates
variable (p q : Nat) [BigBase p] (e : Fin q → Nat)
local notation "hp" => BigBase.gt (p := p)
local instance : Carrier (PrimaryProduct p q e) := productCarrier p q e (Nat.zero_lt_of_lt hp)
local notation "P" => PrimaryProduct p q e

def elementary (i j : Fin q) (c : Nat) (h : Valid (cellEntry p q e i j c)) :
    Observation P P :=
  matrixObservation p q e (Nat.zero_lt_of_lt hp) (cellEntry p q e i j c) h

theorem elementary_coordinate (i j : Fin q) (c : Nat)
    (h : Valid (cellEntry p q e i j c)) (x : P) (u : Fin q) :
    ((elementary p q e i j c h).map x u).val =
      if u=i then c*(x j).val % p^(e u+1) else 0 := by
  change rowSum (List.finRange q) (fun v => (cellEntry p q e i j c u v).val*(x v).val)
    % p^(e u+1) = _
  by_cases hu : u=i
  · have he : (fun v => (cellEntry p q e i j c u v).val*(x v).val) =
      fun v => if v=j then (c % p^(e u+1))*(x v).val else 0 := by
      funext v
      by_cases g : v=j <;> simp [cellEntry,hu,g]
    rw [he,rowSum_unit,ite_eq_left hu,Nat.mod_mul_mod]
  · rw [ite_eq_right hu,rowSum_zero]
    · simp
    · intro v _
      simp [cellEntry,hu]

theorem elementary_square_zero (i j : Fin q) (distinct : i ≠ j) (c : Nat)
    (h : Valid (cellEntry p q e i j c)) (x : P) :
    (elementary p q e i j c h).map ((elementary p q e i j c h).map x) = Carrier.z := by
  funext u
  apply Fin.ext
  change ((elementary p q e i j c h).map ((elementary p q e i j c h).map x) u).val = 0
  rw [elementary_coordinate,elementary_coordinate]
  simp [Ne.symm distinct]

def coordinateUnit (i : Fin q) : P := fun u =>
  ⟨if u=i then 1 else 0, by
    have hm : 1 < p^(e u+1) := Nat.one_lt_pow (by omega) hp
    split <;> omega⟩

theorem elementary_as_multiple (i j : Fin q) (c : Nat)
    (h : Valid (cellEntry p q e i j c)) (x : P) :
    (elementary p q e i j c h).map x = multiple (c * (x j).val) (coordinateUnit p q e i) := by
  funext u
  apply Fin.ext
  rw [elementary_coordinate,product_multiple]
  change (if u=i then c*(x j).val % p^(e u+1) else 0) =
    c * (x j).val * (if u=i then 1 else 0) % p^(e u+1)
  split <;> simp_all

/-- Coefficient of X N X in the actual mixed-width carrier, computed from
row j of N applied to the source basis vector at i. -/
theorem elementary_reverse_coefficient (i j : Fin q) (c : Nat)
    (h : Valid (cellEntry p q e i j c)) (n : Observation P P) (x : P) (u : Fin q) :
    ((elementary p q e i j c h).map (n.map ((elementary p q e i j c h).map x)) u).val =
    if u=i then (c*c*(n.map (coordinateUnit p q e i) j).val*(x j).val) % p^(e u+1)
      else 0 := by
  let X := elementary p q e i j c h
  let a := c*(x j).val
  change (X.map (n.map (X.map x)) u).val = _
  have hx : X.map x = multiple a (coordinateUnit p q e i) :=
    elementary_as_multiple p q e i j c h x
  have hnx : X.map (n.map (X.map x)) = multiple a (X.map (n.map (coordinateUnit p q e i))) := by
    rw [hx,map_multiple,map_multiple]
  have hX := elementary_as_multiple p q e i j c h (n.map (coordinateUnit p q e i))
  change X.map (n.map (coordinateUnit p q e i)) =
    multiple (c*(n.map (coordinateUnit p q e i) j).val) (coordinateUnit p q e i) at hX
  rw [hnx,hX,← multiple_product,product_multiple]
  change (c * (n.map (coordinateUnit p q e i) j).val * a * (if u=i then 1 else 0)) %
    p^(e u+1) = _
  by_cases hu : u=i
  · simp only [hu,ite_true,Nat.mul_one,a]
    ac_rfl
  · simp [hu]

end Coordinates

#print axioms exact_right_replay
#print axioms additive_membership_after_replay
#print axioms conjugation_difference
#print axioms conjugation_multiplicative
#print axioms square_zero_correction
#print axioms elementary_square_zero
#print axioms elementary_reverse_coefficient
end SignalY.ExactCorrectionCoordinates

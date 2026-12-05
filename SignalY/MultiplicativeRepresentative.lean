import SignalY.OrderPLiftingObstruction

/-! §7.328.1: the ordered representative T(I+D)⁻¹ has terminal
displacement exactly when the additive difference is killed by p. -/
namespace SignalY.MultiplicativeRepresentative
open SignalY.AffineSections SignalY.NestedAffineFibers SignalY.PrimarySocleObservation
open SignalY.InvisibleEndomorphisms SignalY.OrderLoweringFiltration
open SignalY.InvisibleAutomorphismFiltration SignalY.SplitSocleLifting SignalY.ExactGroupCommutator
open SignalY.AdditiveCentralTests SignalY.AssociativeIdealGate SignalY.CoordinateStability SignalY.UniformMaximalExponent
open SignalY.TerminalRightAction SignalY.TerminalUpperCenter SignalY.OrderPLiftingObstruction
open scoped SignalY.AffineSections

variable {G : Type u} [Carrier G]
local instance (p : Nat) : Carrier (InvisibleMap p G) := invisibleCarrier p

def changed (p a : Nat) (all : ∀ x : G, Killed p a x) (n d : InvisibleMap p G) :=
  adj p n (adjInverse p a all d)

theorem exact_change (p a : Nat) (all : ∀ x : G, Killed p a x) (n d : InvisibleMap p G) :
    changed p a all n d =
      postcompose p (diff n d) (nearUnit p a all d.val d.property).backward := by
  let t := nearUnit p a all d.val d.property
  have h := right_exact p a all d n
  apply Subtype.ext
  apply obs_ext
  intro x
  have e := congrArg (fun f : InvisibleMap p G => f.val.map (t.backward.map x)) h
  change (changed p a all n d).val.map (t.forward.map (t.backward.map x)) =
    (diff n d).val.map (t.backward.map x) at e
  rwa [t.right] at e

theorem scalar_map_invisible (p k : Nat) (v : InvisibleMap p G) (x : G) :
    (multiple k v).val.map x = multiple k (v.val.map x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (multiple k v).val.map x ⋆ₐ v.val.map x = _
    rw [ih,multiple]

/-- Right composition by an actual unit preserves and reflects every
integer-multiple zero test (natural multiples suffice for additive order). -/
theorem right_unit_preserves_order (p k : Nat) (v : InvisibleMap p G) (t : Lift (G := G)) :
    multiple k (postcompose p v t.backward) = Carrier.z ↔ multiple k v = Carrier.z := by
  constructor
  · intro h
    apply Subtype.ext
    apply obs_ext
    intro x
    have e := congrArg (fun f : InvisibleMap p G => f.val.map (t.forward.map x)) h
    rw [scalar_map_invisible] at e
    change multiple k (v.val.map (t.backward.map (t.forward.map x))) = Carrier.z at e
    rw [t.left] at e
    exact (scalar_map_invisible p k v x).trans e
  · intro h
    apply Subtype.ext
    apply obs_ext
    intro x
    rw [scalar_map_invisible]
    change multiple k (v.val.map (t.backward.map x)) = Carrier.z
    rw [← scalar_map_invisible p k v,h]
    rfl

theorem change_terminal_iff (p a : Nat) (all : ∀ x : G, Killed p a x) (n d : InvisibleMap p G) :
    Terminal p (changed p a all n d) ↔ multiple p n = multiple p d := by
  rw [terminal_iff_scalar_zero,exact_change,right_unit_preserves_order,multiple_diff,diff_eq_zero]

theorem correction_recovers (p a : Nat) (all : ∀ x : G, Killed p a x) (n d : InvisibleMap p G) :
    adj p (changed p a all n d) d = n := by
  rw [changed,adj_assoc,(adj_inverse_laws p a all d).2,adj_rid]

def Coset (p : Nat) (L : Subgroup (InvisibleMap p G)) (n v : InvisibleMap p G) :=
  ∃ d, L.mem d ∧ v = adj p n d

/-- Only inverse closure is needed to enumerate the same coset by
representative changes. In particular no ideal condition is assumed. -/
theorem coset_by_changes (p a : Nat) (all : ∀ x : G, Killed p a x)
    (L : Subgroup (InvisibleMap p G)) (closed : ∀ d, L.mem d → L.mem (adjInverse p a all d))
    (n v : InvisibleMap p G) :
    Coset p L n v ↔ ∃ d, L.mem d ∧ v = changed p a all n d := by
  constructor
  · rintro ⟨d,hd,rfl⟩
    refine ⟨adjInverse p a all d,closed d hd,?_⟩
    have h : adjInverse p a all (adjInverse p a all d) = d := by
      let e := adjInverse p a all d
      let f := adjInverse p a all e
      calc
        f = adj p (Carrier.z : InvisibleMap p G) f := (adj_lid p _).symm
        _ = adj p (adj p d e) f := by rw [(adj_inverse_laws p a all d).1]
        _ = adj p d (adj p e f) := adj_assoc p d e f
        _ = d := by rw [(adj_inverse_laws p a all e).1,adj_rid]
    rw [changed,h]
  · rintro ⟨d,hd,rfl⟩
    exact ⟨adjInverse p a all d,closed d hd,rfl⟩

theorem terminal_coset_iff (p a : Nat) (all : ∀ x : G, Killed p a x)
    (L : Subgroup (InvisibleMap p G)) (closed : ∀ d, L.mem d → L.mem (adjInverse p a all d))
    (n : InvisibleMap p G) :
    (∃ v, Terminal p v ∧ Coset p L n v) ↔ (scaleImage p L).mem (multiple p n) := by
  constructor
  · rintro ⟨v,hv,h⟩
    obtain ⟨d,hd,rfl⟩ := (coset_by_changes p a all L closed n v).1 h
    exact ⟨d,hd,((change_terminal_iff p a all n d).1 hv).symm⟩
  · rintro ⟨d,hd,he⟩
    exact ⟨_,(change_terminal_iff p a all n d).2 he.symm,
      (coset_by_changes p a all L closed _ _).2 ⟨d,hd,rfl⟩⟩

theorem additive_and_multiplicative_lift_agree (p a : Nat) (all : ∀ x : G, Killed p a x)
    (L : Subgroup (InvisibleMap p G)) (closed : ∀ d, L.mem d → L.mem (adjInverse p a all d))
    (n : InvisibleMap p G) :
    (∃ v, Terminal p v ∧ Coset p L n v) ↔
      ∃ v, Terminal p v ∧ L.mem (diff n v) := by
  rw [terminal_coset_iff p a all L closed n]
  exact (terminal_representative_iff p L n).symm.trans
    ⟨fun ⟨v,hv,h⟩ => ⟨v,(terminal_iff_scalar_zero p v).2 hv,h⟩,
      fun ⟨v,hv,h⟩ => ⟨v,(terminal_iff_scalar_zero p v).1 hv,h⟩⟩

#print axioms exact_change
#print axioms right_unit_preserves_order
#print axioms correction_recovers
#print axioms terminal_coset_iff
#print axioms additive_and_multiplicative_lift_agree
end SignalY.MultiplicativeRepresentative

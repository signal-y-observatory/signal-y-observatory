import SignalY.MultiplicativeRepresentative

/-! §7.328.2: if the additive layer already lies in the group layer,
a vanishing lifting obstruction forces membership in the additive layer. -/
namespace SignalY.ConditionalCentralLifting
open SignalY.AffineSections SignalY.NestedAffineFibers SignalY.PrimarySocleObservation
open SignalY.InvisibleEndomorphisms SignalY.OrderLoweringFiltration
open SignalY.InvisibleAutomorphismFiltration SignalY.SplitSocleLifting SignalY.ExactGroupCommutator
open SignalY.UniformMaximalExponent SignalY.PenultimateCorrespondence
open SignalY.AdditiveCentralTests SignalY.AssociativeIdealGate SignalY.TerminalRightAction
open SignalY.TerminalUpperCenter SignalY.OrderPLiftingObstruction SignalY.MultiplicativeRepresentative
open scoped SignalY.AffineSections

variable {G : Type u} [Carrier G]
local instance (p : Nat) : Carrier (InvisibleMap p G) := invisibleCarrier p

section Operations
variable (p a : Nat) (all : ∀ x : G, Killed p a x)
local infixr:68 " ⊙ " => adj p
local notation "inv" => adjInverse p a all

theorem groupStep_eq_unit_word (u v : InvisibleMap p G) :
    groupStep p a all u v = u ⊙ (v ⊙ (inv u ⊙ inv v)) := by
  apply near_faithful p
  intro x
  simp only [adj_replay,inverse_replays]
  change (near (groupDisplacement (nearUnit p a all u.val u.property)
    (nearUnit p a all v.val v.property))).map x = _
  rw [groupDisplacement,near_recovers]
  rfl

theorem groupStep_replays_product (u v : InvisibleMap p G) :
    groupStep p a all u v ⊙ (v ⊙ u) = u ⊙ v := by
  rw [groupStep_eq_unit_word]
  simp only [adj_assoc, ← adj_assoc p (inv v) v u, (adj_inverse_laws p a all v).2,
    adj_lid, (adj_inverse_laws p a all u).2,adj_rid]

private theorem right_cancel (aa : Nat) (bound : ∀ x : G, Killed p aa x) {u v w : InvisibleMap p G} (h : u ⊙ w = v ⊙ w) : u=v := by
  have r := congrArg (fun z => z ⊙ adjInverse p aa bound w) h
  simpa only [adj_assoc,(adj_inverse_laws p aa bound w).1,adj_rid] using r

theorem groupStep_product (u v x : InvisibleMap p G) :
    groupStep p a all (u ⊙ v) x =
      groupStep p a all u (v ⊙ (x ⊙ inv v)) ⊙ groupStep p a all v x := by
  let y := v ⊙ (x ⊙ inv v)
  let c := groupStep p a all u y
  let d := groupStep p a all v x
  have hy : y ⊙ v = v ⊙ x := by
    simp only [y,adj_assoc, (adj_inverse_laws p a all v).2,adj_rid]
  have hd : d ⊙ x = y := by
    apply right_cancel p a all (w := v)
    rw [adj_assoc,groupStep_replays_product,hy]
  change groupStep p a all (u ⊙ v) x = c ⊙ d
  apply right_cancel p a all (w := x ⊙ (u ⊙ v))
  rw [groupStep_replays_product]
  calc
    (u ⊙ v) ⊙ x = u ⊙ (y ⊙ v) := by rw [hy,adj_assoc]
    _ = (u ⊙ y) ⊙ v := (adj_assoc p u y v).symm
    _ = (c ⊙ (y ⊙ u)) ⊙ v := by rw [show c ⊙ (y ⊙ u) = u ⊙ y from groupStep_replays_product p a all u y]
    _ = (c ⊙ d) ⊙ (x ⊙ (u ⊙ v)) := by simp only [adj_assoc,← hd]

theorem group_center_product (k : Nat) (u v : InvisibleMap p G) :
    GroupCenter p a all k u → GroupCenter p a all k v → GroupCenter p a all k (u ⊙ v) := by
  induction k generalizing u v with
  | zero =>
    intro hu hv x
    rw [adj_replay,hv x,hu x]
  | succ k ih =>
    intro hu hv x
    rw [groupStep_product]
    exact ih _ _ (hu _) (hv x)
end Operations

/-- The stage hypotheses are explicit: L_k must be inverse-closed in
adjoint coordinates and its near units must already be in Z_k. -/
structure StageGate (p a k : Nat) (all : ∀ x : G, Killed p a x) : Prop where
  inverse : ∀ d : InvisibleMap p G, LieCenter p k d.val →
    LieCenter p k (adjInverse p a all d).val
  product : ∀ d e : InvisibleMap p G, LieCenter p k d.val → LieCenter p k e.val →
    LieCenter p k (adj p d e).val
  included : ∀ d : InvisibleMap p G, LieCenter p k d.val → GroupCenter p a all k d

theorem central_lift_recovers (p a k : Nat) (all : ∀ x : G, Killed p a x)
    (gate : StageGate p a k all) (n : InvisibleMap p G) (hn : GroupCenter p a all k n)
    (hp : (scaleImage p (layer p k)).mem (multiple p n)) : LieCenter p k n.val := by
  obtain ⟨d,hd,he⟩ := hp
  let v := changed p a all n d
  have hv : Terminal p v := (change_terminal_iff p a all n d).2 he.symm
  have hg : GroupCenter p a all k v := group_center_product p a all k _ _ hn
    (gate.included _ (gate.inverse d hd))
  have hl := ((terminal_center_correspondence p a all k v).1 ⟨hv,hg⟩).2
  have hm : LieCenter p k (adj p v d).val := gate.product _ _ hl hd
  exact (correction_recovers p a all n d) ▸ hm

theorem central_membership_iff_scale (p a k : Nat) (all : ∀ x : G, Killed p a x)
    (gate : StageGate p a k all) (n : InvisibleMap p G) (hn : GroupCenter p a all k n) :
    LieCenter p k n.val ↔ (scaleImage p (layer p k)).mem (multiple p n) :=
  ⟨fun h => ⟨n,h,rfl⟩,central_lift_recovers p a k all gate n hn⟩

theorem central_membership_iff_boundary_zero (p a k : Nat) (all : ∀ x : G, Killed p a x)
    (gate : StageGate p a k all) (n : InvisibleMap p G) (hn : GroupCenter p a all k n)
    (hp : QuotTorsion p (layer p k) n) :
    LieCenter p k n.val ↔ connecting p (layer p k) (mk (layer p k) n hp) = rightZero p (layer p k) :=
  (central_membership_iff_scale p a k all gate n hn).trans (connecting_zero_iff p (layer p k) n hp).symm

def Saturated (p k : Nat) (G : Type u) [Carrier G] :=
  ∀ y : InvisibleMap p G, (layer p k).mem y → (∃ n, multiple p n = y) →
    (scaleImage p (layer p k)).mem y

theorem saturation_suffices (p a k : Nat) (all : ∀ x : G, Killed p a x)
    (gate : StageGate p a k all) (sat : Saturated p k G) (n : InvisibleMap p G)
    (hn : GroupCenter p a all k n) (hp : QuotTorsion p (layer p k) n) :
    LieCenter p k n.val :=
  central_lift_recovers p a k all gate n hn (sat _ hp ⟨n,rfl⟩)

theorem conditional_center_equality (p a k : Nat) (all : ∀ x : G, Killed p a x)
    (gate : StageGate p a k all) (sat : Saturated p k G)
    (powers : ∀ n : InvisibleMap p G, GroupCenter p a all k n → QuotTorsion p (layer p k) n)
    (n : InvisibleMap p G) : GroupCenter p a all k n ↔ LieCenter p k n.val :=
  ⟨fun h => saturation_suffices p a k all gate sat n h (powers n h),gate.included n⟩

#print axioms groupStep_product
#print axioms group_center_product
#print axioms central_lift_recovers
#print axioms central_membership_iff_boundary_zero
#print axioms conditional_center_equality
end SignalY.ConditionalCentralLifting

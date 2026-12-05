import SignalY.AdditiveCentralTests

/-! §7.326.3: the ideal condition makes both quotient products well-defined;
it also permits transport through the inverse tail of the group commutator. -/
namespace SignalY.AssociativeIdealGate
open SignalY.AffineSections SignalY.NestedAffineFibers SignalY.PrivateTerminalDirections
open SignalY.InvisibleEndomorphisms SignalY.OrderLoweringFiltration
open SignalY.InvisibleAutomorphismFiltration SignalY.SplitSocleLifting SignalY.ExactGroupCommutator
open SignalY.UniformMaximalExponent SignalY.AdditiveCentralTests
open scoped SignalY.AffineSections
variable {G : Type u} [Carrier G]

def prod (p : Nat) (n m : InvisibleMap p G) : InvisibleMap p G :=
  ⟨compEnd n.val m.val,descending (show 1≤1+1 by decide) (product_level n.property m.property)⟩

local instance (p : Nat) : Carrier (InvisibleMap p G) := invisibleCarrier p

structure Ideal (p : Nat) (G : Type u) [Carrier G] where
  subgroup : @Subgroup (InvisibleMap p G) (invisibleCarrier p)
  left : ∀ x y, subgroup.mem y → subgroup.mem (prod p x y)
  right : ∀ x y, subgroup.mem x → subgroup.mem (prod p x y)

section Quotients
variable (p : Nat)

def adj (n m : InvisibleMap p G) : InvisibleMap p G := n ⋆ₐ m ⋆ₐ prod p n m

theorem inv_diff_map (n m : InvisibleMap p G) (x : G) :
    (diff n m).val.map x = diff (n.val.map x) (m.val.map x) := by
  change n.val.map x ⋆ₐ (minus m.val).map x = _
  rw [minus_map]
  rfl

theorem inv_add_map (n m : InvisibleMap p G) (x : G) :
    (n ⋆ₐ m).val.map x = n.val.map x ⋆ₐ m.val.map x := rfl

theorem inv_prod_map (n m : InvisibleMap p G) (x : G) :
    (prod p n m).val.map x = n.val.map (m.val.map x) := rfl

theorem ring_delta_product (a b c d : InvisibleMap p G) :
    diff (prod p a c) (prod p b d) = prod p (diff a b) c ⋆ₐ prod p b (diff c d) := by
  apply Subtype.ext
  apply obs_ext
  intro x
  simp only [inv_diff_map,inv_add_map,inv_prod_map]
  rw [map_diff,diff_trans]

theorem respects_ring (J : Ideal p G) {a b c d : InvisibleMap p G}
    (h : J.subgroup.mem (diff a b)) (k : J.subgroup.mem (diff c d)) :
    J.subgroup.mem (diff (prod p a c) (prod p b d)) := by
  rw [ring_delta_product]
  exact J.subgroup.add (J.right _ _ h) (J.left _ _ k)

theorem respects_adj (J : Ideal p G) {a b c d : InvisibleMap p G}
    (h : J.subgroup.mem (diff a b)) (k : J.subgroup.mem (diff c d)) :
    J.subgroup.mem (diff (adj p a c) (adj p b d)) := by
  unfold adj
  rw [diff_add,diff_add]
  exact J.subgroup.add (J.subgroup.add h k) (respects_ring p J h k)

abbrev Classes (J : Ideal p G) := Quotient (cosetSetoid J.subgroup)

def ringMul (J : Ideal p G) (x y : Classes p J) : Classes p J :=
  Quotient.liftOn₂ x y (fun a b => residue J.subgroup (prod p a b))
    (fun _ _ _ _ h k => Quotient.sound (respects_ring p J h k))

def adjMul (J : Ideal p G) (x y : Classes p J) : Classes p J :=
  Quotient.liftOn₂ x y (fun a b => residue J.subgroup (adj p a b))
    (fun _ _ _ _ h k => Quotient.sound (respects_adj p J h k))

theorem near_faithful {n m : InvisibleMap p G}
    (h : ∀ x, (near n.val).map x = (near m.val).map x) : n=m := by
  apply Subtype.ext
  apply obs_ext
  intro x
  have e : x ⋆ₐ n.val.map x = x ⋆ₐ m.val.map x := h x
  have cancel (a : G) : diff (x ⋆ₐ a) x = a := by
    rw [Carrier.comm x,diff,Carrier.assoc,Carrier.rightInv,Carrier.rightZero]
  exact (cancel _).symm.trans ((congrArg (fun y => diff y x) e).trans (cancel _))

theorem adj_replay (n m : InvisibleMap p G) (x : G) :
    (near (adj p n m).val).map x = (near n.val).map ((near m.val).map x) :=
  (near_product n.val m.val x).symm

theorem adj_assoc (n m z : InvisibleMap p G) :
    adj p (adj p n m) z = adj p n (adj p m z) := by
  apply near_faithful p
  intro x
  simp only [adj_replay]

theorem adj_lid (n : InvisibleMap p G) : adj p Carrier.z n = n := by
  apply near_faithful p
  intro x
  rw [adj_replay]
  exact Carrier.rightZero _

theorem adj_rid (n : InvisibleMap p G) : adj p n Carrier.z = n := by
  apply near_faithful p
  intro x
  rw [adj_replay]
  exact congrArg (near n.val).map (Carrier.rightZero x)

def adjInverse (a : Nat) (all : ∀ x : G, Killed p a x) (n : InvisibleMap p G) : InvisibleMap p G := by
  let unit := nearUnit p a all n.val n.property
  refine ⟨diffEnd unit.backward ident,(fixes_iff_difference p 1 _).1 ?_⟩
  exact inverse_fixes_level (fun _ hx => near_on_level n.property hx) unit.left

theorem inverse_replays (a : Nat) (all : ∀ x : G, Killed p a x) (n : InvisibleMap p G) (x : G) :
    (near (adjInverse p a all n).val).map x = (nearUnit p a all n.val n.property).backward.map x :=
  near_recovers _ x

theorem adj_inverse_laws (a : Nat) (all : ∀ x : G, Killed p a x) (n : InvisibleMap p G) :
    adj p n (adjInverse p a all n) = Carrier.z ∧ adj p (adjInverse p a all n) n = Carrier.z := by
  let t := nearUnit p a all n.val n.property
  constructor <;> apply near_faithful p <;> intro x
  · rw [adj_replay,inverse_replays]
    exact (t.right x).trans (Carrier.rightZero x).symm
  · rw [adj_replay,inverse_replays]
    exact (t.left x).trans (Carrier.rightZero x).symm

theorem quotient_adj_assoc (J : Ideal p G) (x y z : Classes p J) :
    adjMul p J (adjMul p J x y) z = adjMul p J x (adjMul p J y z) := by
  induction x using Quotient.inductionOn with
  | h n =>
    induction y using Quotient.inductionOn with
    | h m =>
      induction z using Quotient.inductionOn with
      | h r => exact congrArg (residue J.subgroup) (adj_assoc p n m r)

theorem quotient_identity (J : Ideal p G) (x : Classes p J) :
    adjMul p J (residue J.subgroup Carrier.z) x = x ∧
    adjMul p J x (residue J.subgroup Carrier.z) = x := by
  induction x using Quotient.inductionOn with
  | h n => exact ⟨congrArg (residue J.subgroup) (adj_lid p n),congrArg (residue J.subgroup) (adj_rid p n)⟩

theorem quotient_inverse (J : Ideal p G) (a : Nat) (all : ∀ x : G, Killed p a x)
    (x : Classes p J) : ∃ y, adjMul p J x y = residue J.subgroup Carrier.z ∧
      adjMul p J y x = residue J.subgroup Carrier.z := by
  induction x using Quotient.inductionOn with
  | h n =>
    have h := adj_inverse_laws p a all n
    exact ⟨residue J.subgroup (adjInverse p a all n),congrArg (residue J.subgroup) h.1,
      congrArg (residue J.subgroup) h.2⟩

theorem adj_kernel (J : Ideal p G) (n : InvisibleMap p G) :
    residue J.subgroup n = residue J.subgroup Carrier.z ↔ J.subgroup.mem n :=
  residue_zero_iff J.subgroup n

theorem normal_kernel (J : Ideal p G) (a : Nat) (all : ∀ x : G, Killed p a x)
    (n j : InvisibleMap p G) (h : J.subgroup.mem j) :
    J.subgroup.mem (adj p (adj p n j) (adjInverse p a all n)) := by
  apply (adj_kernel p J _).1
  change adjMul p J (adjMul p J (residue J.subgroup n) (residue J.subgroup j))
    (residue J.subgroup (adjInverse p a all n)) = _
  rw [(adj_kernel p J j).2 h,(quotient_identity p J _).2]
  exact congrArg (residue J.subgroup) (adj_inverse_laws p a all n).1

theorem residue_eq (J : Ideal p G) (n m : InvisibleMap p G) :
    residue J.subgroup n = residue J.subgroup m ↔ J.subgroup.mem (diff n m) :=
  ⟨fun h => @Quotient.exact _ (cosetSetoid J.subgroup) n m h,
    fun h => @Quotient.sound _ (cosetSetoid J.subgroup) n m h⟩

theorem adj_vs_ring_delta (n m : InvisibleMap p G) :
    diff (adj p n m) (adj p m n) = diff (prod p n m) (prod p m n) := by
  apply Subtype.ext
  apply obs_ext
  intro x
  simp only [adj,inv_diff_map,inv_add_map,inv_prod_map]
  rw [Carrier.comm (m.val.map x) (n.val.map x),diff_common_add]

theorem quotient_commuting_pair (J : Ideal p G) (x y : Classes p J) :
    adjMul p J x y = adjMul p J y x ↔ ringMul p J x y = ringMul p J y x := by
  induction x using Quotient.inductionOn with
  | h n =>
    induction y using Quotient.inductionOn with
    | h m =>
      change residue J.subgroup (adj p n m) = residue J.subgroup (adj p m n) ↔
        residue J.subgroup (prod p n m) = residue J.subgroup (prod p m n)
      rw [residue_eq,residue_eq,adj_vs_ring_delta]

theorem quotient_center (J : Ideal p G) (x : Classes p J) :
    (∀ y, adjMul p J x y = adjMul p J y x) ↔ ∀ y, ringMul p J x y = ringMul p J y x :=
  ⟨fun h y => (quotient_commuting_pair p J x y).1 (h y),
    fun h y => (quotient_commuting_pair p J x y).2 (h y)⟩

def extMem (J : Ideal p G) (f : G → G) := ∃ n : InvisibleMap p G, n.val.map=f ∧ J.subgroup.mem n

theorem extMem_iff (J : Ideal p G) (n : InvisibleMap p G) :
    extMem p J n.val.map ↔ J.subgroup.mem n := by
  constructor
  · rintro ⟨w,eq,h⟩
    exact (Subtype.ext (obs_ext (congrFun eq)) : w=n) ▸ h
  · exact fun h => ⟨n,rfl,h⟩

theorem exact_ideal_gate (J : Ideal p G) (a : Nat) (all : ∀ x : G, Killed p a x)
    (n m : InvisibleMap p G) :
    J.subgroup.mem (groupStep p a all n m) ↔ J.subgroup.mem (bracketInvisible p n m) := by
  rw [← extMem_iff,← extMem_iff]
  apply right_ideal_membership (nearUnit p a all n.val n.property) (nearUnit p a all m.val m.property)
    rfl rfl n.property m.property
  · rintro v w ⟨x,hx,ix⟩ ⟨y,hy,iy⟩
    refine ⟨x ⋆ₐ y,funext (fun a => ?_),J.subgroup.add ix iy⟩
    change x.val.map a ⋆ₐ y.val.map a = v.map a ⋆ₐ w.map a
    rw [hx,hy]
  · rintro v k hk ⟨x,hx,ix⟩
    let y : InvisibleMap p G := ⟨k,hk⟩
    refine ⟨prod p x y,funext (fun a => ?_),J.right x y ix⟩
    change x.val.map (k.map a) = v.map (k.map a)
    rw [hx]
end Quotients

section Counterexample
open SignalY.PrimarySocleObservation SignalY.ScalarTerminalCenter

private instance : BigBase 2 := ⟨by decide⟩
private def exp4 : Fin 2 → Nat := fun _ => 3
private instance : Carrier (PrimaryProduct 2 2 exp4) := productCarrier 2 2 exp4 (by decide)

private def upper : InvisibleMap 2 (PrimaryProduct 2 2 exp4) :=
  ⟨cell 2 2 exp4 0 1 rfl 2,cell_p_invisible 2 2 exp4 0 1 rfl⟩
private def diag2 : InvisibleMap 2 (PrimaryProduct 2 2 exp4) :=
  ⟨cell 2 2 exp4 1 1 rfl 2,cell_p_invisible 2 2 exp4 1 1 rfl⟩
private def twoI : InvisibleMap 2 (PrimaryProduct 2 2 exp4) :=
  ⟨scalar 2,scalar_invisible 2 2 (by decide)⟩

theorem center_need_not_be_ideal :
    Central 2 twoI.val ∧ ¬ Central 2 (prod 2 twoI upper).val := by
  constructor
  · refine ⟨twoI.property,fun n _ x => ?_⟩
    change (scalar 2).map (n.map x) = n.map ((scalar 2).map x)
    simpa only [scalar_map] using (map_multiple n 2 x).symm
  · intro hc
    let x := ambientUnit 2 2 (by decide) exp4 1
    have h := congrArg (fun y : PrimaryProduct 2 2 exp4 => (y 0).val) (hc.2 diag2.val diag2.property x)
    have h₁ : ((prod 2 twoI upper).val.map (diag2.val.map x) 0).val = 8 := by decide
    have h₂ : (diag2.val.map ((prod 2 twoI upper).val.map x) 0).val = 0 := by decide
    exact (by decide : (8:Nat)≠0) (h₁.symm.trans (h.trans h₂))

end Counterexample

#print axioms quotient_adj_assoc
#print axioms quotient_inverse
#print axioms quotient_center
#print axioms exact_ideal_gate
#print axioms normal_kernel
#print axioms center_need_not_be_ideal
end SignalY.AssociativeIdealGate

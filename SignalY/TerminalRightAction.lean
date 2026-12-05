import SignalY.IteratedLeadingResidue

/-! §7.327.3: the terminal square-zero ideal, its adjoint group, and a
mixed-width witness that separates it from the two-sided annihilator. -/
namespace SignalY.TerminalRightAction
open SignalY.AffineSections SignalY.NestedAffineFibers SignalY.PrivateTerminalDirections
open SignalY.PrimarySocleObservation SignalY.InvisibleEndomorphisms SignalY.OrderLoweringFiltration
open SignalY.InvisibleAutomorphismFiltration SignalY.UniformMaximalExponent SignalY.UniqueMaximalExponent
open SignalY.ExactInvisibleAnnihilator SignalY.AdditiveCentralTests SignalY.AssociativeIdealGate
open scoped SignalY.AffineSections

variable {G : Type u} [Carrier G]
local instance (p : Nat) : Carrier (InvisibleMap p G) := invisibleCarrier p

def Terminal (p : Nat) (v : InvisibleMap p G) : Prop := ImageBound p 1 v.val

theorem terminal_iff_scalar_zero (p : Nat) (v : InvisibleMap p G) :
    Terminal p v ↔ multiple p v = Carrier.z := by
  have maps (k : Nat) (x : G) : (multiple k v).val.map x = multiple k (v.val.map x) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      change (multiple k v).val.map x ⋆ₐ v.val.map x = _
      rw [ih,multiple]
  constructor
  · intro h
    apply Subtype.ext
    apply obs_ext
    intro x
    exact (maps p x).trans (h x)
  · intro h x
    exact (maps p x).symm.trans (congrArg (fun f : InvisibleMap p G => f.val.map x) h)

theorem left_annihilation (p : Nat) (n v : InvisibleMap p G) (hv : Terminal p v) :
    prod p n v = Carrier.z := by
  apply Subtype.ext
  apply obs_ext
  intro x
  exact n.property (v.val.map x) (hv x)

theorem terminal_iff_left_annihilated (p : Nat) (v : InvisibleMap p G) :
    Terminal p v ↔ ∀ n : InvisibleMap p G, prod p n v = Carrier.z := by
  refine ⟨fun h n => left_annihilation p n v h,?_⟩
  intro h x
  let n : InvisibleMap p G := ⟨timesP p, fun _ hy => hy⟩
  exact congrArg (fun f : InvisibleMap p G => f.val.map x) (h n)

def terminalSubgroup (p : Nat) : @Subgroup (InvisibleMap p G) (invisibleCarrier p) where
  mem := Terminal p
  zero x := by change multiple p (Carrier.z : G) = Carrier.z; exact multiple_zero p
  add hf hg := image_add hf hg
  neg hf := image_diff
    (by intro x; change multiple p (Carrier.z : G) = Carrier.z; exact multiple_zero p) hf

theorem right_action_retained (p : Nat) (v n : InvisibleMap p G) (hv : Terminal p v) :
    Terminal p (prod p v n) := fun x => hv (n.val.map x)

def terminalIdeal (p : Nat) : Ideal p G where
  subgroup := terminalSubgroup p
  left n v hv := (left_annihilation p n v hv).symm ▸ (terminalSubgroup p).zero
  right v n hv := right_action_retained p v n hv

theorem square_zero_ideal (p : Nat) (v w : InvisibleMap p G) (hw : Terminal p w) :
    prod p v w = Carrier.z := left_annihilation p v w hw

theorem adjoint_is_sum (p : Nat) (v w : InvisibleMap p G) (hw : Terminal p w) :
    adj p v w = v ⋆ₐ w := by
  unfold adj
  rw [square_zero_ideal p v w hw,Carrier.rightZero]

theorem terminal_adjoint_closed (p : Nat) (v w : InvisibleMap p G)
    (hv : Terminal p v) (hw : Terminal p w) : Terminal p (adj p v w) := by
  rw [adjoint_is_sum p v w hw]
  exact (terminalSubgroup p).add hv hw

theorem terminal_adjoint_inverse (p : Nat) (v : InvisibleMap p G) (hv : Terminal p v) :
    Terminal p (∼v) ∧ adj p v (∼v) = Carrier.z ∧ adj p (∼v) v = Carrier.z := by
  have hneg := (terminalSubgroup p).neg hv
  refine ⟨hneg,?_,?_⟩
  · rw [adjoint_is_sum p v (∼v) hneg,Carrier.rightInv]
  · rw [adjoint_is_sum p (∼v) v hv,Carrier.comm (∼v) v,Carrier.rightInv]

def adjointRepeat (p : Nat) (v : InvisibleMap p G) : Nat → InvisibleMap p G
  | 0 => Carrier.z
  | k+1 => adj p (adjointRepeat p v k) v

theorem terminal_adjoint_repeat (p : Nat) (v : InvisibleMap p G) (hv : Terminal p v)
    (k : Nat) : adjointRepeat p v k = multiple k v := by
  induction k with
  | zero => rfl
  | succ k ih => rw [adjointRepeat,adjoint_is_sum p _ v hv,ih,multiple]

theorem terminal_adjoint_exponent (p : Nat) (v : InvisibleMap p G) (hv : Terminal p v) :
    adjointRepeat p v p = Carrier.z := by
  rw [terminal_adjoint_repeat p v hv,(terminal_iff_scalar_zero p v).1 hv]

theorem annihilator_is_terminal (p : Nat) (v : InvisibleMap p G) (h : Ann p v.val) :
    Terminal p v := ann_terminal h

section Witness
private instance : BigBase 2 := ⟨by decide⟩
private def e : Fin 2 → Nat := fun i => if i=0 then 1 else 2
private instance : Carrier (PrimaryProduct 2 2 e) := productCarrier 2 2 e (by decide)
private def vmap := cell 2 2 e 0 0 rfl 2
private def nmap := jump 2 2 e 0 1 (by decide)

private def v : InvisibleMap 2 (PrimaryProduct 2 2 e) :=
  ⟨vmap,cell_p_invisible 2 2 e 0 0 rfl⟩
private def n : InvisibleMap 2 (PrimaryProduct 2 2 e) :=
  ⟨nmap,jump_invisible 2 2 e 0 1 (by decide)⟩

private theorem v_terminal : Terminal 2 v := by
  intro x
  change multiple 2 (vmap.map x) = Carrier.z
  funext i
  apply Fin.ext
  rw [product_multiple]
  change 2 * (vmap.map x i).val % 2^(e i+1) = 0
  rw [show vmap = cell 2 2 e 0 0 rfl 2 from rfl,cell_map]
  by_cases h : i=0
  · subst i
    change 2*(2*(x 0).val%4)%4=0
    rw [Nat.mul_mod_mod]
    omega
  · simp [h]

private def highBasis : PrimaryProduct 2 2 e := fun i => if i=1 then 1 else 0

private theorem reverse_nonzero : (vmap.map (nmap.map highBasis) 0).val = 2 := by decide

theorem mixed_width_right_action :
    ∃ w x : InvisibleMap 2 (PrimaryProduct 2 2 e),
      Terminal 2 w ∧ prod 2 x w = Carrier.z ∧ prod 2 w x ≠ Carrier.z ∧ ¬ Ann 2 w.val := by
  refine ⟨v,n,v_terminal,left_annihilation 2 n v v_terminal,?_,?_⟩
  · intro h
    have h' := congrArg (fun f : InvisibleMap 2 (PrimaryProduct 2 2 e) =>
      (f.val.map highBasis 0).val) h
    change (vmap.map (nmap.map highBasis) 0).val = 0 at h'
    rw [reverse_nonzero] at h'
    contradiction
  · intro h
    have h' := congrArg (fun y : PrimaryProduct 2 2 e => (y 0).val)
      ((h.2 n.val n.property highBasis).1)
    change (vmap.map (nmap.map highBasis) 0).val = 0 at h'
    rw [reverse_nonzero] at h'
    contradiction
end Witness

#print axioms terminal_iff_scalar_zero
#print axioms terminal_iff_left_annihilated
#print axioms terminalIdeal
#print axioms terminal_adjoint_inverse
#print axioms terminal_adjoint_exponent
#print axioms mixed_width_right_action
end SignalY.TerminalRightAction

import SignalY.TerminalRightAction

/-! §7.327.4: the group and additive upper centers agree on the terminal
ideal, with exact ordered-word tests and no division by the prime. -/
namespace SignalY.TerminalUpperCenter
open SignalY.AffineSections SignalY.NestedAffineFibers SignalY.PrivateTerminalDirections
open SignalY.InvisibleEndomorphisms SignalY.OrderLoweringFiltration
open SignalY.InvisibleAutomorphismFiltration SignalY.SplitSocleLifting SignalY.ExactGroupCommutator
open SignalY.UniformMaximalExponent SignalY.PenultimateCorrespondence
open SignalY.AdditiveCentralTests SignalY.AssociativeIdealGate SignalY.TerminalRightAction
open scoped SignalY.AffineSections

variable {G : Type u} [Carrier G]
local instance (p : Nat) : Carrier (InvisibleMap p G) := invisibleCarrier p

def rightRun (p : Nat) (v : InvisibleMap p G) : List (InvisibleMap p G) → InvisibleMap p G
  | [] => v
  | x :: xs => rightRun p (prod p v x) xs

def WordZero (p : Nat) : Nat → InvisibleMap p G → Prop
  | 0, v => v = Carrier.z
  | k+1, v => ∀ x : InvisibleMap p G, WordZero p k (prod p v x)

def VLayer (p k : Nat) (v : InvisibleMap p G) := Terminal p v ∧ WordZero p k v

theorem word_zero_iff_ordered (p k : Nat) (v : InvisibleMap p G) :
    WordZero p k v ↔ ∀ xs : List (InvisibleMap p G), xs.length=k → rightRun p v xs = Carrier.z := by
  induction k generalizing v with
  | zero =>
    constructor
    · intro hv xs hxs
      cases xs with
      | nil => exact hv
      | cons x xs => simp at hxs
    · intro h
      exact h [] rfl
  | succ k ih =>
    constructor
    · intro hv xs hxs
      cases xs with
      | nil => simp at hxs
      | cons x xs => exact (ih _).1 (hv x) xs (by simpa using hxs)
    · intro h x
      exact (ih _).2 (fun xs hx => h (x::xs) (by simp [hx]))

def postcompose (p : Nat) (v : InvisibleMap p G) (s : Observation G G) : InvisibleMap p G :=
  ⟨compEnd v.val s,(level_ideal v.property s).2⟩

def precompose (p : Nat) (s : Observation G G) (x : InvisibleMap p G) : InvisibleMap p G :=
  ⟨compEnd s x.val,(level_ideal x.property s).1⟩

theorem word_zero_postcompose (p k : Nat) (v : InvisibleMap p G) (s : Observation G G)
    (h : WordZero p k v) : WordZero p k (postcompose p v s) := by
  cases k with
  | zero =>
    change v = Carrier.z at h
    change postcompose p v s = Carrier.z
    rw [h]
    rfl
  | succ k =>
    intro x
    have eq : prod p (postcompose p v s) x = prod p v (precompose p s x) := by
      apply Subtype.ext
      apply obs_ext
      intro z
      rfl
    rw [eq]
    exact h (precompose p s x)

theorem terminal_postcompose (p : Nat) (v : InvisibleMap p G) (s : Observation G G)
    (h : Terminal p v) : Terminal p (postcompose p v s) := fun z => h (s.map z)

theorem vlayer_postcompose (p k : Nat) (v : InvisibleMap p G) (s : Observation G G) :
    VLayer p k v → VLayer p k (postcompose p v s) := by
  intro h
  exact ⟨terminal_postcompose p v s h.1,word_zero_postcompose p k v s h.2⟩

theorem vlayer_unit_iff (p k : Nat) (v : InvisibleMap p G) (s : Lift (G := G)) :
    VLayer p k (postcompose p v s.backward) ↔ VLayer p k v := by
  refine ⟨?_,vlayer_postcompose p k v s.backward⟩
  intro h
  have r := vlayer_postcompose p k _ s.forward h
  have eq : postcompose p (postcompose p v s.backward) s.forward = v := by
    apply Subtype.ext
    apply obs_ext
    intro z
    change v.val.map (s.backward.map (s.forward.map z)) = _
    rw [s.left]
  rwa [eq] at r

theorem terminal_ring_bracket (p : Nat) (v x : InvisibleMap p G) (h : Terminal p v) :
    ringBracket v.val x.val = (prod p v x).val := by
  apply obs_ext
  intro z
  change diff (v.val.map (x.val.map z)) (x.val.map (v.val.map z)) = _
  rw [x.property _ (h z),diff_zero]
  rfl

theorem terminal_group_step (p a : Nat) (all : ∀ x : G, Killed p a x)
    (v x : InvisibleMap p G) (h : Terminal p v) :
    groupStep p a all v x =
      postcompose p (prod p v x) (nearUnit p a all x.val x.property).backward := by
  let t := nearUnit p a all v.val v.property
  let s := nearUnit p a all x.val x.property
  have sq (z : G) : v.val.map (v.val.map z) = Carrier.z := v.property _ (h z)
  apply Subtype.ext
  apply obs_ext
  intro z
  change (groupDisplacement t s).map z = _
  rw [exact_identity t s v.val x.val rfl rfl,terminal_ring_bracket p v x h]
  change (prod p v x).val.map (t.backward.map (s.backward.map z)) =
    (prod p v x).val.map (s.backward.map z)
  rw [square_zero_inverse t rfl sq,map_diff]
  change diff (v.val.map (x.val.map (s.backward.map z)))
    (v.val.map (x.val.map (v.val.map (s.backward.map z)))) = _
  rw [x.property _ (h (s.backward.map z)),v.val.mapZero,diff_zero]
  rfl

private theorem map_zero_iff (p : Nat) (v : InvisibleMap p G) :
    (∀ z, v.val.map z = Carrier.z) ↔ v = Carrier.z :=
  ⟨fun h => Subtype.ext (obs_ext h),fun h z => congrArg (fun f : InvisibleMap p G => f.val.map z) h⟩

theorem terminal_lie_center_iff (p k : Nat) (v : InvisibleMap p G) (h : Terminal p v) :
    LieCenter p k v.val ↔ VLayer p k v := by
  induction k generalizing v with
  | zero =>
    exact (map_zero_iff p v).trans ⟨fun hz => ⟨h,hz⟩,And.right⟩
  | succ k ih =>
    constructor
    · intro hc
      refine ⟨h,fun x => ?_⟩
      have r := hc x
      rw [terminal_ring_bracket p v x h] at r
      exact ((ih _ (right_action_retained p v x h)).1 r).2
    · intro hc x
      rw [terminal_ring_bracket p v x h]
      exact (ih _ (right_action_retained p v x h)).2 ⟨right_action_retained p v x h,hc.2 x⟩

theorem terminal_group_center_iff (p a : Nat) (all : ∀ x : G, Killed p a x)
    (k : Nat) (v : InvisibleMap p G) (h : Terminal p v) :
    GroupCenter p a all k v ↔ VLayer p k v := by
  induction k generalizing v with
  | zero =>
    constructor
    · intro hg
      exact ⟨h,near_faithful p (fun z => (hg z).trans (Carrier.rightZero z).symm)⟩
    · rintro ⟨_,hv⟩
      change ∀ z, (near v.val).map z = z
      rw [hv]
      exact Carrier.rightZero
  | succ k ih =>
    have hstep (x : InvisibleMap p G) :
        GroupCenter p a all k (groupStep p a all v x) ↔ VLayer p k (prod p v x) := by
      rw [terminal_group_step p a all v x h]
      exact (ih _ (terminal_postcompose p _ _ (right_action_retained p v x h))).trans
        (vlayer_unit_iff p k _ _)
    constructor
    · intro g
      exact ⟨h,fun x => ((hstep x).1 (g x)).2⟩
    · intro hv x
      exact (hstep x).2 ⟨right_action_retained p v x h,hv.2 x⟩

theorem terminal_center_correspondence (p a : Nat) (all : ∀ x : G, Killed p a x)
    (k : Nat) (v : InvisibleMap p G) :
    Terminal p v ∧ GroupCenter p a all k v ↔ Terminal p v ∧ LieCenter p k v.val := by
  constructor
  · rintro ⟨ht,hg⟩
    exact ⟨ht,(terminal_lie_center_iff p k v ht).2 ((terminal_group_center_iff p a all k v ht).1 hg)⟩
  · rintro ⟨ht,hl⟩
    exact ⟨ht,(terminal_group_center_iff p a all k v ht).2 ((terminal_lie_center_iff p k v ht).1 hl)⟩

def layerIdeal (p k : Nat) : Ideal p G where
  subgroup := {
    mem := VLayer p k
    zero := (terminal_lie_center_iff p k _ (terminalSubgroup p).zero).1 (lie_zero p k)
    add := fun {_ _} hv hw =>
      (terminal_lie_center_iff p k _ ((terminalSubgroup p).add hv.1 hw.1)).1
        (lie_add p k ((terminal_lie_center_iff p k _ hv.1).2 hv)
          ((terminal_lie_center_iff p k _ hw.1).2 hw))
    neg := fun {_} hv =>
      (terminal_lie_center_iff p k _ ((terminalSubgroup p).neg hv.1)).1
        (lie_sub p k (lie_zero p k) ((terminal_lie_center_iff p k _ hv.1).2 hv)) }
  left x v hv := (left_annihilation p x v hv.1).symm ▸
    (terminal_lie_center_iff p k _ (terminalSubgroup p).zero).1 (lie_zero p k)
  right v x hv := vlayer_postcompose p k v x.val hv

#print axioms word_zero_iff_ordered
#print axioms vlayer_unit_iff
#print axioms terminal_group_step
#print axioms terminal_center_correspondence
#print axioms layerIdeal
end SignalY.TerminalUpperCenter

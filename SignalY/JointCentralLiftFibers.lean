import SignalY.CompleteTerminalLiftFiber

/-! §7.329.4: translated central fibers and the exact remaining image gap. -/
namespace SignalY.JointCentralLiftFibers
open SignalY.AffineSections SignalY.NestedAffineFibers SignalY.PrivateTerminalDirections
open SignalY.InvisibleEndomorphisms SignalY.OrderLoweringFiltration
open SignalY.InvisibleAutomorphismFiltration SignalY.SplitSocleLifting SignalY.ExactGroupCommutator
open SignalY.PenultimateCorrespondence SignalY.AdditiveCentralTests
open SignalY.TerminalRightAction SignalY.TerminalUpperCenter SignalY.UniformMaximalExponent
open SignalY.AssociativeIdealGate SignalY.CompleteTerminalLiftFiber
open SignalY.UniqueMaximalExponent
open scoped SignalY.AffineSections

variable {G : Type u} [Carrier G]
local instance (p : Nat) : Carrier (InvisibleMap p G) := invisibleCarrier p

def correctionDiff (p : Nat) (w v : InvisibleMap p G) : InvisibleMap p G :=
  ⟨diffEnd w.val v.val, diff_level w.property v.property⟩

theorem correction_terminal (p : Nat) {w v : InvisibleMap p G}
    (hw : Terminal p w) (hv : Terminal p v) : Terminal p (correctionDiff p w v) :=
  image_diff hw hv

theorem correction_replays (p : Nat) (w v : InvisibleMap p G) :
    correctionDiff p w v ⋆ₐ v = w :=
  Subtype.ext (obs_ext (fun z => diff_recovers (w.val.map z) (v.val.map z)))

theorem correction_recovers (p : Nat) (k v : InvisibleMap p G) :
    correctionDiff p (k ⋆ₐ v) v = k := by
  apply Subtype.ext
  apply obs_ext
  intro z
  change diff (k.val.map z ⋆ₐ v.val.map z) (v.val.map z) = _
  rw [Carrier.comm (k.val.map z)]
  exact (congrArg (diff (v.val.map z ⋆ₐ k.val.map z)) (Carrier.rightZero (v.val.map z)).symm).trans
    ((diff_common_add _ _ _).trans (diff_zero _))

def SharedKernel (p : Nat) (k : InvisibleMap p G) :=
  Terminal p k ∧ LieCenter p 2 k.val

def AddFiber (p : Nat) (n v : InvisibleMap p G) :=
  Terminal p v ∧ LieCenter p 2 (n ⋆ₐ v).val

def GroupFiber (p a : Nat) (all : ∀ z : G, Killed p a z) (n v : InvisibleMap p G) :=
  Terminal p v ∧ GroupCenter p a all 2 (n ⋆ₐ v)

/-- For one affine test, the constant cancels against a known solution. -/
private theorem affine_test_difference (p : Nat)
    (c s : Observation G G) (w v : InvisibleMap p G)
    (sol : LieCenter p 1 (addEnd c (compEnd v.val s))) :
    LieCenter p 1 (addEnd c (compEnd w.val s)) ↔
      LieCenter p 1 (compEnd (correctionDiff p w v).val s) := by
  let aw := addEnd c (compEnd w.val s)
  let av := addEnd c (compEnd v.val s)
  have eq : diffEnd aw av = compEnd (correctionDiff p w v).val s := by
    apply obs_ext
    intro z
    exact diff_common_add (w.val.map (s.map z)) (v.val.map (s.map z)) (c.map z)
  have recover : addEnd (diffEnd aw av) av = aw :=
    obs_ext (fun z => diff_recovers (aw.map z) (av.map z))
  rw [← eq]
  constructor
  · intro hw
    exact lie_sub p 1 hw sol
  · intro hk
    change LieCenter p 1 aw
    rw [← recover]
    exact lie_add p 1 hk sol

theorem additive_fiber_translate (p : Nat) (n v w : InvisibleMap p G)
    (sol : AddFiber p n v) (hw : Terminal p w) :
    AddFiber p n w ↔ SharedKernel p (correctionDiff p w v) := by
  have one (x : InvisibleMap p G) := affine_test_difference p
    (ringBracket n.val x.val) x.val w v ((additive_lift_equations p n v sol.1).1 sol.2 x)
  have k := correction_terminal p hw sol.1
  constructor
  · intro h
    refine ⟨k, fun x => ?_⟩
    rw [terminal_ring_bracket p _ x k]
    exact (one x).1 ((additive_lift_equations p n w hw).1 h.2 x)
  · intro h
    refine ⟨hw, (additive_lift_equations p n w hw).2 (fun x => (one x).2 ?_)⟩
    have hx := h.2 x
    rwa [terminal_ring_bracket p _ x k] at hx

theorem group_fiber_translate (p a : Nat) (all : ∀ z : G, Killed p a z)
    (n v w : InvisibleMap p G) (sol : GroupFiber p a all n v) (hw : Terminal p w) :
    GroupFiber p a all n w ↔ SharedKernel p (correctionDiff p w v) := by
  let t := nearUnit p a all n.val n.property
  have one (x : InvisibleMap p G) :
      let s := nearUnit p a all x.val x.property
      LieCenter p 1 (addEnd (groupDisplacement t s)
        (compEnd (prod p w x).val (inverseTail t s))) ↔
      LieCenter p 1 (compEnd (prod p (correctionDiff p w v) x).val (inverseTail t s)) := by
    dsimp only
    exact affine_test_difference p (groupDisplacement t (nearUnit p a all x.val x.property))
      (compEnd x.val (inverseTail t (nearUnit p a all x.val x.property))) w v
      ((group_lift_equations p a all n v sol.1).1 sol.2 x)
  have k := correction_terminal p hw sol.1
  exact ⟨fun h => ⟨k, (homogeneous_tests p a all n _ k).1
    (fun x => (one x).1 ((group_lift_equations p a all n w hw).1 h.2 x))⟩,
    fun h => ⟨hw, (group_lift_equations p a all n w hw).2
      (fun x => (one x).2 ((homogeneous_tests p a all n _ k).2 h.2 x))⟩⟩

/-- A nonempty solution fiber has exactly the kernel's enumeration.
The same encoder is used on both sides; only the chosen witness changes. -/
def translateCodec (p size : Nat) (P : InvisibleMap p G → Prop)
    (v : InvisibleMap p G) (hv : Terminal p v)
    (terminal : ∀ {w}, P w → Terminal p w)
    (compare : ∀ w, Terminal p w → (P w ↔ SharedKernel p (correctionDiff p w v)))
    (codec : FiniteCodec {k : InvisibleMap p G // SharedKernel p k} size) :
    FiniteCodec {w : InvisibleMap p G // P w} size := by
  let read (w : {w : InvisibleMap p G // P w}) : {k : InvisibleMap p G // SharedKernel p k} :=
    ⟨correctionDiff p w.val v, (compare w.val (terminal w.property)).1 w.property⟩
  let write (k : {k : InvisibleMap p G // SharedKernel p k}) : {w : InvisibleMap p G // P w} :=
    ⟨k.val ⋆ₐ v, (compare (k.val ⋆ₐ v) (image_add k.property.1 hv)).2
      (by rw [correction_recovers]; exact k.property)⟩
  refine ⟨fun w => codec.encode (read w), fun r => write (codec.decode r), ?_, ?_⟩
  · intro w
    rw [codec.left]
    exact Subtype.ext (correction_replays p w.val v)
  · intro r
    have hr (k : {k : InvisibleMap p G // SharedKernel p k}) : read (write k) = k :=
      Subtype.ext (correction_recovers p k.val v)
    rw [hr, codec.right]

def additiveFiberCodec (p size : Nat) (n v : InvisibleMap p G) (sol : AddFiber p n v)
    (codec : FiniteCodec {k : InvisibleMap p G // SharedKernel p k} size) :
    FiniteCodec {w : InvisibleMap p G // AddFiber p n w} size :=
  translateCodec p size _ v sol.1 (fun h => h.1)
    (fun w hw => additive_fiber_translate p n v w sol hw) codec

def groupFiberCodec (p a size : Nat) (all : ∀ z : G, Killed p a z)
    (n v : InvisibleMap p G) (sol : GroupFiber p a all n v)
    (codec : FiniteCodec {k : InvisibleMap p G // SharedKernel p k} size) :
    FiniteCodec {w : InvisibleMap p G // GroupFiber p a all n w} size :=
  translateCodec p size _ v sol.1 (fun h => h.1)
    (fun w hw => group_fiber_translate p a all n v w sol hw) codec

/-- The additive solution supplies a common origin once forward inclusion
is known. No cardinal comparison or converse inclusion is assumed. -/
theorem equal_at_additive_witness (p a : Nat) (all : ∀ z : G, Killed p a z)
    (n v : InvisibleMap p G)
    (forward : ∀ w, AddFiber p n w → GroupFiber p a all n w) (sol : AddFiber p n v) :
    ∀ w, AddFiber p n w ↔ GroupFiber p a all n w := by
  intro w
  refine ⟨forward w, fun hw => ?_⟩
  exact (additive_fiber_translate p n v w sol hw.1).2
    ((group_fiber_translate p a all n v w (forward v sol) hw.1).1 hw)

/-- With forward containment, a discrepancy is precisely a group-solvable
residue class that has no additive lift. -/
theorem difference_iff_image_gap (p a : Nat) (all : ∀ z : G, Killed p a z)
    (n : InvisibleMap p G)
    (forward : ∀ w, AddFiber p n w → GroupFiber p a all n w) :
    (∃ w, GroupFiber p a all n w ∧ ¬ AddFiber p n w) ↔
      (∃ w, GroupFiber p a all n w) ∧ ¬ (∃ v, AddFiber p n v) := by
  constructor
  · rintro ⟨w, hw, hn⟩
    exact ⟨⟨w, hw⟩, fun ⟨v, hv⟩ => hn ((equal_at_additive_witness p a all n v forward hv w).2 hw)⟩
  · rintro ⟨⟨w, hw⟩, hn⟩
    exact ⟨w, hw, fun ha => hn ⟨w, ha⟩⟩

#print axioms additive_fiber_translate
#print axioms group_fiber_translate
#print axioms additiveFiberCodec
#print axioms groupFiberCodec
#print axioms equal_at_additive_witness
#print axioms difference_iff_image_gap
end SignalY.JointCentralLiftFibers

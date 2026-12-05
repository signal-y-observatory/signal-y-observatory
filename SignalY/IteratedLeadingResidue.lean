import SignalY.ExactCorrectionCoordinates

/-! §7.327.2: arbitrary-length, left-nested leading residues with graded inputs. -/
namespace SignalY.IteratedLeadingResidue
open SignalY.AffineSections SignalY.NestedAffineFibers SignalY.PrivateTerminalDirections
open SignalY.InvisibleEndomorphisms SignalY.OrderLoweringFiltration
open SignalY.InvisibleAutomorphismFiltration SignalY.SplitSocleLifting SignalY.ExactGroupCommutator
open scoped SignalY.AffineSections
variable {G : Type u} [Carrier G]

private theorem bracket_linear_left (a b x : Observation G G) (z : G) :
    (ringBracket (diffEnd a b) x).map z =
      diff ((ringBracket a x).map z) ((ringBracket b x).map z) := by
  change diff (diff (a.map (x.map z)) (b.map (x.map z))) (x.map (diff (a.map z) (b.map z))) =
    diff (diff (a.map (x.map z)) (x.map (a.map z))) (diff (b.map (x.map z)) (x.map (b.map z)))
  rw [map_diff]
  have rotate (a b c d : G) : diff (diff a b) (diff c d) = diff (a ⋆ₐ d) (b ⋆ₐ c) := by
    rw [diff_add]
    change diff a b ⋆ₐ ∼(diff c d) = diff a b ⋆ₐ diff d c
    rw [diff_symm d c]
  rw [rotate,rotate,Carrier.comm (b.map (x.map z))]

/-- The exact next remainder is the transported-bracket correction plus
the bracket of the previous remainder with the next input. -/
theorem exact_remainder_step (t s : Lift (G := G)) (a x : Observation G G)
    (hs : s.forward.map = (near x).map) (z : G) :
    let d := diffEnd t.forward ident
    let b := ringBracket d x
    diff ((groupDisplacement t s).map z) ((ringBracket a x).map z) =
      (compEnd b (diffEnd (inverseTail t s) ident)).map z ⋆ₐ
        (ringBracket (diffEnd d a) x).map z := by
  dsimp only
  let d := diffEnd t.forward ident
  let b := ringBracket d x
  have ht : t.forward.map = (near d).map := funext (fun y => (near_recovers t.forward y).symm)
  change diff ((groupDisplacement t s).map z) ((ringBracket a x).map z) =
    b.map (diff ((inverseTail t s).map z) z) ⋆ₐ (ringBracket (diffEnd d a) x).map z
  rw [exact_identity t s d x ht hs,map_diff b,bracket_linear_left d a x z]
  exact (diff_trans (b.map ((inverseTail t s).map z)) (b.map z) ((ringBracket a x).map z)).symm

def composeLift (t s : Lift (G := G)) : Lift (G := G) where
  forward := compEnd t.forward s.forward
  backward := compEnd s.backward t.backward
  left x := by
    change s.backward.map (t.backward.map (t.forward.map (s.forward.map x))) = x
    rw [t.left,s.left]
  right x := by
    change t.forward.map (s.forward.map (s.backward.map (t.backward.map x))) = x
    rw [s.right,t.right]

def inverseLift (t : Lift (G := G)) : Lift (G := G) :=
  ⟨t.backward,t.forward,t.right,t.left⟩

def commutatorLift (t s : Lift (G := G)) : Lift (G := G) :=
  composeLift t (composeLift s (composeLift (inverseLift t) (inverseLift s)))

structure Factor (p : Nat) (G : Type u) [Carrier G] where
  degree : Nat
  positive : 1 ≤ degree
  linear : Observation G G
  vanishes : KillsLevel p degree linear
  unit : Lift (G := G)
  near_eq : unit.forward.map = (near linear).map

structure State (G : Type u) [Carrier G] where
  degree : Nat
  additive : Observation G G
  unit : Lift (G := G)

def State.displacement (s : State G) := diffEnd s.unit.forward ident

def seed {p : Nat} (f : Factor p G) : State G :=
  ⟨f.degree,f.linear,f.unit⟩

def next {p : Nat} (s : State G) (f : Factor p G) : State G :=
  ⟨s.degree+f.degree,ringBracket s.additive f.linear,commutatorLift s.unit f.unit⟩

def Holds (p : Nat) (s : State G) :=
  1 ≤ s.degree ∧ KillsLevel p s.degree s.additive ∧
    KillsLevel p s.degree s.displacement ∧
    KillsLevel p (s.degree+1) (diffEnd s.displacement s.additive)

theorem seed_holds {p : Nat} (f : Factor p G) : Holds p (seed f) := by
  have h : (seed f).displacement.map = f.linear.map := by
    funext x
    change diff (f.unit.forward.map x) x = _
    rw [f.near_eq]
    change diff (x ⋆ₐ f.linear.map x) x = _
    simpa only [Carrier.rightZero,diff_zero] using diff_common_add (f.linear.map x) Carrier.z x
  refine ⟨f.positive,f.vanishes,?_,?_⟩
  · intro x hx
    rw [h]
    exact f.vanishes x hx
  · intro x _
    change diff ((seed f).displacement.map x) (f.linear.map x) = _
    rw [h,diff_refl]

theorem next_holds {p : Nat} (s : State G) (f : Factor p G) (ih : Holds p s) :
    Holds p (next s f) := by
  obtain ⟨pos,ha,hd,he⟩ := ih
  have ht : s.unit.forward.map = (near s.displacement).map :=
    funext (fun x => (near_recovers s.unit.forward x).symm)
  refine ⟨by change 1 ≤ s.degree+f.degree; omega,
    additive_commutator_level ha f.vanishes,
    group_displacement_level s.unit f.unit ht f.near_eq hd f.vanishes,?_⟩
  have hc := leading_residue pos f.positive s.unit f.unit ht f.near_eq hd f.vanishes
  have hb := additive_commutator_level he f.vanishes
  intro z hz
  change diff ((groupDisplacement s.unit f.unit).map z)
    ((ringBracket s.additive f.linear).map z) = _
  have hz' : Killed p (s.degree+1+f.degree) z := by
    rwa [show s.degree+1+f.degree=s.degree+f.degree+1 by omega]
  have hc0 := hc z hz
  change diff ((groupDisplacement s.unit f.unit).map z)
    ((ringBracket s.displacement f.linear).map z) = Carrier.z at hc0
  rw [diff_eq_zero.1 hc0]
  rw [← bracket_linear_left]
  exact hb z hz'

def total {p : Nat} (d : Nat) : List (Factor p G) → Nat
  | [] => d
  | f :: fs => total (d+f.degree) fs

theorem fold_degree {p : Nat} (s : State G) (xs : List (Factor p G)) :
    (xs.foldl next s).degree = total s.degree xs := by
  induction xs generalizing s with
  | nil => rfl
  | cons f fs ih => exact ih (next s f)

theorem fold_holds {p : Nat} (s : State G) (xs : List (Factor p G)) (h : Holds p s) :
    Holds p (xs.foldl next s) := by
  induction xs generalizing s with
  | nil => exact h
  | cons f fs ih => exact ih (next s f) (next_holds s f h)

theorem leading_residue_all_lengths {p : Nat} (first : Factor p G) (xs : List (Factor p G)) :
    let result := xs.foldl next (seed first)
    KillsLevel p (total first.degree xs) result.displacement ∧
    KillsLevel p (total first.degree xs) result.additive ∧
    SameResidue p (total first.degree xs+1) result.displacement result.additive := by
  dsimp only
  have h := fold_holds (seed first) xs (seed_holds first)
  have hd : (xs.foldl next (seed first)).degree = total first.degree xs := fold_degree _ _
  obtain ⟨_,ha,hg,he⟩ := h
  rw [hd] at ha hg he
  exact ⟨hg,ha,(same_residue_iff _ _ _ _).2 he⟩

#print axioms exact_remainder_step
#print axioms leading_residue_all_lengths
end SignalY.IteratedLeadingResidue

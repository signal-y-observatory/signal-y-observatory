import SignalY.RelationalTransport

/-!
# Distinctions intake: recoverable observation

Independent Signal Y bridge statements, not copies of Cott-Lean proofs.
Upstream: sibarum/cott-lean@51dad552dcc7aac188e2be00ad54a2771b06c104.
The companion upstream replay uses its own pinned Mathlib toolchain.
-/
namespace SignalY.DistinctionsIntake

-- I. A common shift changes the anchor, not the directed displacement.
def gap (p : Int × Int) : Int := p.2 - p.1
def shift (p : Int × Int) (t : Int) : Int × Int := (p.1 + t, p.2 + t)
def lock (a r : Int) : Int × Int := (a, a+r)
def anchorRead (p : Int × Int) : Int × Int := (p.1, gap p)
def anchorRecover (v : Int × Int) : Int × Int := lock v.1 v.2

theorem gap_shift (p : Int × Int) (t : Int) : gap (shift p t) = gap p := by
  simp [gap, shift]
  omega

theorem lock_gap (a r : Int) : gap (lock a r) = r := by
  simp [gap, lock]
  omega

theorem anchor_roundtrip (p : Int × Int) : anchorRecover (anchorRead p) = p := by
  apply Prod.ext
  · rfl
  · simp [anchorRecover, anchorRead, lock, gap]
    omega

theorem read_roundtrip (v : Int × Int) : anchorRead (anchorRecover v) = v := by
  apply Prod.ext
  · rfl
  · simp [anchorRead, anchorRecover, lock, gap]
    omega

theorem anchor_injective : Function.Injective anchorRead := by
  intro p q h
  exact (anchor_roundtrip p).symm.trans ((congrArg anchorRecover h).trans (anchor_roundtrip q))

theorem same_gap_iff_shift (p q : Int × Int) :
    gap p = gap q ↔ ∃ t, shift p t = q := by
  constructor
  · intro h
    refine ⟨q.1 - p.1, Prod.ext ?_ ?_⟩
    · simp [shift]; omega
    · simp [shift, gap] at *
      omega
  · rintro ⟨t, rfl⟩
    exact (gap_shift p t).symm

-- II. A cancelled amount complements the difference; unlike a modular residue.
def cancelled (p : Nat × Nat) : Nat := min p.1 p.2
def natGap (p : Nat × Nat) : Int := (p.2 : Int) - p.1
def cancelRead (p : Nat × Nat) : Int × Nat := (natGap p, cancelled p)
def cancelRecover (v : Int × Nat) : Nat × Nat :=
  (v.2 + (-v.1).toNat, v.2 + v.1.toNat)

theorem cancellation_roundtrip (p : Nat × Nat) : cancelRecover (cancelRead p) = p := by
  rcases p with ⟨a,b⟩
  by_cases h : a ≤ b
  · simp [cancelRecover, cancelRead, natGap, cancelled, Nat.min_eq_left h]
    constructor <;> omega
  · have h' : b ≤ a := by omega
    simp [cancelRecover, cancelRead, natGap, cancelled, Nat.min_eq_right h']
    constructor <;> omega

theorem cancellation_inverse (v : Int × Nat) : cancelRead (cancelRecover v) = v := by
  rcases v with ⟨r,m⟩
  by_cases h : 0 ≤ r
  · have ha : (-r).toNat = 0 := by omega
    simp [cancelRead, cancelRecover, natGap, cancelled, ha]
    omega
  · have hb : r.toNat = 0 := by omega
    simp [cancelRead, cancelRecover, natGap, cancelled, hb]
    omega

theorem cancellation_injective : Function.Injective cancelRead := by
  intro p q h
  exact (cancellation_roundtrip p).symm.trans
    ((congrArg cancelRecover h).trans (cancellation_roundtrip q))

theorem cancelled_shift (p : Nat × Nat) (t : Nat) :
    cancelled (p.1+t,p.2+t) = cancelled p + t := by
  by_cases h : p.1 ≤ p.2
  · have hh : p.1+t ≤ p.2+t := by omega
    simp [cancelled, Nat.min_eq_left h, Nat.min_eq_left hh]
  · have h' : p.2 ≤ p.1 := by omega
    have hh : p.2+t ≤ p.1+t := by omega
    simp [cancelled, Nat.min_eq_right h', Nat.min_eq_right hh]

theorem natGap_shift (p : Nat × Nat) (t : Nat) :
    natGap (p.1+t,p.2+t) = natGap p := by
  simp [natGap]
  omega

theorem cancellation_compatible (p : Nat × Nat) (t : Nat) :
    cancelRead (p.1+t,p.2+t) = (natGap p,cancelled p+t) := by
  exact Prod.ext (natGap_shift p t) (cancelled_shift p t)

theorem value_alone_collides : natGap (1,4) = natGap (2,5) ∧
    ((1,4) : Nat × Nat) ≠ (2,5) := by decide

theorem residue_not_cancelled : (1 : Nat) % 3 = 4 % 3 ∧
    cancelled (1,4) ≠ cancelled (4,7) := by decide

-- III. Unordered closings do not bind an ordered source. A signed contrast does.
def sumRead (p : Int × Int) : Int := p.1+p.2
def productRead (p : Int × Int) : Int := p.1*p.2
def bothClose (p : Int × Int) : Int × Int := (sumRead p, productRead p)
def oriented (p : Int × Int) : Int × Int := (sumRead p, gap p)

theorem closing_swap (a b : Int) : bothClose (a,b) = bothClose (b,a) := by
  simp [bothClose, sumRead, productRead, Int.add_comm, Int.mul_comm]

theorem closing_not_injective : ¬ Function.Injective bothClose := by
  intro h
  have e := h (closing_swap 1 2)
  have hne : ((1,2) : Int × Int) ≠ (2,1) := by decide
  exact hne e

theorem oriented_injective : Function.Injective oriented := by
  intro p q h
  have hs := congrArg Prod.fst h
  have hr := congrArg Prod.snd h
  simp [oriented, sumRead, gap] at hs hr
  exact Prod.ext (by omega) (by omega)

theorem orientation_recovers (p : Int × Int) :
    2*p.1 = sumRead p - gap p ∧ 2*p.2 = sumRead p + gap p := by
  simp [sumRead, gap]
  omega

theorem oriented_lattice_exact (s r : Int) :
    (∃ p, oriented p = (s,r)) ↔ s % 2 = r % 2 := by
  constructor
  · rintro ⟨p,h⟩
    have hs := congrArg Prod.fst h
    have hr := congrArg Prod.snd h
    simp [oriented, sumRead, gap] at hs hr
    omega
  · intro h
    refine ⟨((s-r)/2,(s+r)/2), Prod.ext ?_ ?_⟩ <;>
      simp [oriented, sumRead, gap] <;> omega

-- IV. Observable facts and the joint separation of perspectives.
universe u v w
def Knows {A : Type u} {B : Type v} {C : Type w}
    (observe : A → B) (fact : A → C) : Prop :=
  ∀ x y, observe x = observe y → fact x = fact y

theorem knows_observation {A : Type u} {B : Type v} (f : A → B) : Knows f f :=
  fun _ _ h => h

theorem knows_factor {A : Type u} {B : Type v} {C : Type w}
    (f : A → B) (g : B → C) : Knows f (fun x => g (f x)) :=
  fun _ _ h => congrArg g h

theorem knows_collision {A : Type u} {B : Type v} {C : Type w}
    (f : A → B) (g : A → C) (a b : A) (h : f a = f b) (hne : g a ≠ g b) :
    ¬ Knows f g := fun k => hne (k a b h)

theorem knows_identity_iff {A : Type u} {B : Type v} (f : A → B) :
    Knows f (fun x => x) ↔ Function.Injective f := by
  constructor
  · intro h a b e; exact h a b e
  · intro h a b e; exact h e

theorem knows_all_of_injective {A : Type u} {B : Type v} {C : Type w}
    (f : A → B) (g : A → C) (hi : Function.Injective f) : Knows f g :=
  fun _ _ h => congrArg g (hi h)

theorem separates_iff_joint_injective {A : Type u} {I : Type v} {V : Type w}
    (obs : I → A → V) :
    (∀ x y, x ≠ y → ∃ i, obs i x ≠ obs i y) ↔
      Function.Injective (fun x i => obs i x) := by
  classical
  constructor
  · intro sep x y h
    by_cases hn : x = y
    · exact hn
    · obtain ⟨i,hi⟩ := sep x y hn
      exact False.elim (hi (congrFun h i))
  · intro inj x y hn
    apply Classical.byContradiction
    intro h
    apply hn
    apply inj
    funext i
    apply Classical.byContradiction
    intro hne
    exact h ⟨i,hne⟩

theorem joint_two_observations {A : Type u} {B : Type v} {C : Type w}
    (f : A → B) (g : A → C) :
    Function.Injective (fun x => (f x,g x)) ↔
      ∀ x y, f x = f y → g x = g y → x = y := by
  constructor
  · intro h x y hf hg; exact h (Prod.ext hf hg)
  · intro h x y e; exact h x y (congrArg Prod.fst e) (congrArg Prod.snd e)

def fanView (i x : Fin 3) : Bool := i == x

theorem fan_joint : Function.Injective (fun x => fun i => fanView i x) := by
  intro a b h
  have e := congrFun h a
  simp [fanView] at e
  exact e

theorem fan_single_collides (i : Fin 3) : ¬ Function.Injective (fanView i) := by
  intro h
  have cases_i : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases cases_i with e | e | e
  · subst i
    exact (by decide : (1 : Fin 3) ≠ 2) (h (by decide : fanView 0 1 = fanView 0 2))
  · subst i
    exact (by decide : (0 : Fin 3) ≠ 2) (h (by decide : fanView 1 0 = fanView 1 2))
  · subst i
    exact (by decide : (0 : Fin 3) ≠ 1) (h (by decide : fanView 2 0 = fanView 2 1))

-- V. Transport the actual relation, not just the equality of projected addresses.
open SignalY.RelationalTransport

theorem transport_joint_recovery {A : Type u} {X : Type v} {Y : Type w}
    (f : A → X) (g : A → Y) (hi : Function.Injective (fun a => (f a,g a)))
    (R : A → A → Prop) (a b : A) :
    Lift (fun x => (f x,g x)) (fun x => (f x,g x)) R
      (f a,g a) (f b,g b) ↔ R a b := by
  constructor
  · rintro ⟨x,y,h,hx,hy⟩
    have ex := hi hx
    have ey := hi hy
    subst x; subst y
    exact h
  · intro h
    exact ⟨a,b,h,rfl,rfl⟩

theorem transport_middle_recovery {A : Type u} {B : Type v} {X : Type w}
    (f : B → X) (hi : Function.Injective f) (R : A → B → Prop)
    (S : B → A → Prop) (a c : A) :
    (∃ x, Lift id f R a x ∧ Lift f id S x c) ↔ ∃ b, R a b ∧ S b c := by
  constructor
  · rintro ⟨x,⟨i,b,hr,ha,hb⟩,⟨b',j,hs,hb',hc⟩⟩
    change i = a at ha
    change j = c at hc
    have e := hi (hb.trans hb'.symm)
    subst i; subst j; subst b'
    exact ⟨b,hr,hs⟩
  · rintro ⟨b,hr,hs⟩
    exact ⟨f b,⟨a,b,hr,rfl,rfl⟩,⟨b,c,hs,rfl,rfl⟩⟩

theorem collapsed_middle_false_join :
    (∃ x : Unit, Lift id (fun _ : Bool => ()) (fun a b : Bool => a = false ∧ b = false) false x ∧
       Lift (fun _ : Bool => ()) id (fun b c : Bool => b = true ∧ c = true) x true) ∧
    ¬ (∃ b : Bool, (false = false ∧ b = false) ∧ (b = true ∧ true = true)) := by
  constructor
  · exact ⟨(),⟨false,false,⟨rfl,rfl⟩,rfl,rfl⟩,⟨true,true,⟨rfl,rfl⟩,rfl,rfl⟩⟩
  · rintro ⟨b,⟨_,hf⟩,⟨ht,_⟩⟩
    cases (hf.symm.trans ht)

-- VI. Finite witnessed movement and residue compatibility.
def displacement : List Int → Int
  | [] => 0
  | s::w => s + displacement w

def endpoint (a : Int) (w : List Int) : Int := a + displacement w
def allowed (w : List Int) : Prop := ∀ s ∈ w, s = 1 ∨ s = -1
def reachable (a b : Int) (t : Nat) : Prop :=
  ∃ w : List Int, w.length ≤ t ∧ allowed w ∧ endpoint a w = b

structure Admission (a r b seen : Int) (t : Nat) where
  word : List Int
  budget : word.length ≤ t
  steps : allowed word
  ends : endpoint a word = b
  reading : b % 3 = seen

theorem admission_exact {a r b seen : Int} {t : Nat} (h : Admission a r b seen t) :
    gap (lock b r) = r ∧ reachable a b t ∧ b % 3 = seen :=
  ⟨lock_gap b r,⟨h.word,h.budget,h.steps,h.ends⟩,h.reading⟩

theorem endpoint_shift (a s : Int) (w : List Int) :
    endpoint (a+s) w = endpoint a w + s := by
  simp [endpoint]; omega

theorem reachable_translation (a b s : Int) (t : Nat) :
    reachable a b t ↔ reachable (a+s) (b+s) t := by
  constructor
  · rintro ⟨w,hw,ha,he⟩
    exact ⟨w,hw,ha,by rw [endpoint_shift,he]⟩
  · rintro ⟨w,hw,ha,he⟩
    rw [endpoint_shift] at he
    exact ⟨w,hw,ha,by omega⟩

theorem displacement_append (u v : List Int) :
    displacement (u++v) = displacement u + displacement v := by
  induction u with
  | nil => simp [displacement]
  | cons s u ih => simp [displacement,ih,Int.add_assoc]

theorem witnessed_append (a : Int) (u v : List Int) :
    endpoint a (u++v) = endpoint (endpoint a u) v := by
  simp [endpoint,displacement_append,Int.add_assoc]

theorem path_alias : endpoint 0 [1,-1] = endpoint 0 [] ∧
    ([1,-1] : List Int) ≠ [] := by decide

theorem residue_alias : endpoint 0 [1,1] % 3 = endpoint 0 [-1] % 3 ∧
    endpoint 0 [1,1] ≠ endpoint 0 [-1] := by decide

def positivePath : Admission 0 2 2 2 2 :=
  ⟨[1,1],by decide,by simp [allowed],by decide,by decide⟩

def negativePath : Admission 0 2 (-1) 2 2 :=
  ⟨[-1],by decide,by simp [allowed],by decide,by decide⟩

theorem both_possible_not_same : reachable 0 2 2 ∧ reachable 0 (-1) 2 ∧
    (2 : Int) % 3 = (-1) % 3 ∧ (2 : Int) ≠ -1 :=
  ⟨(admission_exact positivePath).2.1,(admission_exact negativePath).2.1,by decide,by decide⟩

-- VII. Unsettled inversions, mismatch and route constraints.
theorem addition_completion (a s b : Int) : a+b=s ↔ b=s-a := by omega

theorem zero_product_unsettled : ∃ b c : Int, b ≠ c ∧ 0*b=0 ∧ 0*c=0 :=
  ⟨1,2,by decide,by decide,by decide⟩

theorem missing_completion (got target : Int) :
    ∃ m, got+m=target ∧ ∀ m', got+m'=target → m'=m := by
  exact ⟨target-got,by omega,fun _ _ => by omega⟩

theorem mismatch_zero_iff (got target : Int) : target-got=0 ↔ got=target := by omega

theorem subtraction_grouping_gap (a b c : Int) :
    (a-(b-c))-((a-b)-c) = 2*c := by omega

theorem subtraction_order_gap (a b : Int) : (b-a)-(a-b)=2*(b-a) := by omega

-- The route x -> 1/x -> 1/x+1 -> 1/(1/x+1) has a nonzero guard.
-- A cleared endpoint equation at x=0 is not a witness for its first step.
theorem cleared_root_not_admitted :
    (0 : Int) * 0 = 0 ∧ ¬ ∃ z : Int, 0*z = 1 := by
  constructor
  · decide
  · rintro ⟨z,h⟩; simp at h

end SignalY.DistinctionsIntake

#print axioms SignalY.DistinctionsIntake.gap_shift
#print axioms SignalY.DistinctionsIntake.lock_gap
#print axioms SignalY.DistinctionsIntake.anchor_roundtrip
#print axioms SignalY.DistinctionsIntake.read_roundtrip
#print axioms SignalY.DistinctionsIntake.anchor_injective
#print axioms SignalY.DistinctionsIntake.same_gap_iff_shift
#print axioms SignalY.DistinctionsIntake.cancellation_roundtrip
#print axioms SignalY.DistinctionsIntake.cancellation_inverse
#print axioms SignalY.DistinctionsIntake.cancellation_injective
#print axioms SignalY.DistinctionsIntake.cancelled_shift
#print axioms SignalY.DistinctionsIntake.natGap_shift
#print axioms SignalY.DistinctionsIntake.cancellation_compatible
#print axioms SignalY.DistinctionsIntake.value_alone_collides
#print axioms SignalY.DistinctionsIntake.residue_not_cancelled
#print axioms SignalY.DistinctionsIntake.closing_swap
#print axioms SignalY.DistinctionsIntake.closing_not_injective
#print axioms SignalY.DistinctionsIntake.oriented_injective
#print axioms SignalY.DistinctionsIntake.orientation_recovers
#print axioms SignalY.DistinctionsIntake.oriented_lattice_exact
#print axioms SignalY.DistinctionsIntake.knows_observation
#print axioms SignalY.DistinctionsIntake.knows_factor
#print axioms SignalY.DistinctionsIntake.knows_collision
#print axioms SignalY.DistinctionsIntake.knows_identity_iff
#print axioms SignalY.DistinctionsIntake.knows_all_of_injective
#print axioms SignalY.DistinctionsIntake.separates_iff_joint_injective
#print axioms SignalY.DistinctionsIntake.joint_two_observations
#print axioms SignalY.DistinctionsIntake.fan_joint
#print axioms SignalY.DistinctionsIntake.fan_single_collides
#print axioms SignalY.DistinctionsIntake.transport_joint_recovery
#print axioms SignalY.DistinctionsIntake.transport_middle_recovery
#print axioms SignalY.DistinctionsIntake.collapsed_middle_false_join
#print axioms SignalY.DistinctionsIntake.admission_exact
#print axioms SignalY.DistinctionsIntake.endpoint_shift
#print axioms SignalY.DistinctionsIntake.reachable_translation
#print axioms SignalY.DistinctionsIntake.displacement_append
#print axioms SignalY.DistinctionsIntake.witnessed_append
#print axioms SignalY.DistinctionsIntake.path_alias
#print axioms SignalY.DistinctionsIntake.residue_alias
#print axioms SignalY.DistinctionsIntake.both_possible_not_same
#print axioms SignalY.DistinctionsIntake.addition_completion
#print axioms SignalY.DistinctionsIntake.zero_product_unsettled
#print axioms SignalY.DistinctionsIntake.missing_completion
#print axioms SignalY.DistinctionsIntake.mismatch_zero_iff
#print axioms SignalY.DistinctionsIntake.subtraction_grouping_gap
#print axioms SignalY.DistinctionsIntake.subtraction_order_gap
#print axioms SignalY.DistinctionsIntake.cleared_root_not_admitted

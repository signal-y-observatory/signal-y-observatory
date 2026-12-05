import SignalY.UniqueMaximalExponent

/-! §7.324.4: exact agreement in ordinary coordinates at the penultimate center. -/
namespace SignalY.PenultimateCorrespondence
open SignalY.AffineSections SignalY.NestedAffineFibers SignalY.PrivateTerminalDirections
open SignalY.PrimarySocleObservation SignalY.InvisibleEndomorphisms
open SignalY.OrderLoweringFiltration SignalY.InvisibleAutomorphismFiltration
open SignalY.SplitSocleLifting SignalY.ExactGroupCommutator
open SignalY.UniformMaximalExponent SignalY.UniqueMaximalExponent
open scoped SignalY.AffineSections
variable {G : Type u} [Carrier G]

local instance : Std.Associative (Carrier.add : G → G → G) := ⟨Carrier.assoc⟩
local instance : Std.Commutative (Carrier.add : G → G → G) := ⟨Carrier.comm⟩

theorem diff_zero_level (p k : Nat) (f : Observation G G) :
    ShortLevel p 0 k (diffEnd f f) := by
  constructor
  · intro x _
    exact diff_refl (f.map x)
  · intro x
    change steps p (0+1-k) (diff (f.map x) (f.map x)) = _
    rw [diff_refl,SignalY.FlagCompatiblePrivateAlignment.steps_zero]

theorem short_zero_diff (p b k : Nat) (f : Observation G G) :
    ShortLevel p b k (diffEnd f f) := by
  refine ⟨(diff_zero_level p k f).1,fun x => ?_⟩
  change steps p (b+1-k) (diff (f.map x) (f.map x)) = _
  rw [diff_refl,SignalY.FlagCompatiblePrivateAlignment.steps_zero]

theorem combine_delta (a b c : Observation G G) :
    (addEnd (diffEnd a b) (diffEnd b c)).map = (diffEnd a c).map :=
  funext (fun x => diff_trans (a.map x) (b.map x) (c.map x))

theorem ring_delta (a b n : Observation G G) :
    (diffEnd (ringBracket a n) (ringBracket b n)).map =
      (ringBracket (diffEnd a b) n).map := by
  funext x
  have h (y : G) : a.map y = b.map y ⋆ₐ diff (a.map y) (b.map y) := by
    rw [Carrier.comm,diff_recovers]
  change diff (diff (a.map (n.map x)) (n.map (a.map x)))
    (diff (b.map (n.map x)) (n.map (b.map x))) =
    diff (diff (a.map (n.map x)) (b.map (n.map x))) (n.map (diff (a.map x) (b.map x)))
  rw [h (n.map x),h x,n.mapAdd,diff_add]
  have cancel (c d : G) : diff (c ⋆ₐ d) c = d := by
    rw [Carrier.comm c d,diff,Carrier.assoc,Carrier.rightInv,Carrier.rightZero]
  simp only [cancel]

theorem inverse_tail_delta (p a : Nat) (all : ∀ x : G, Killed p a x)
    (n m : InvisibleMap p G) :
    let t := nearUnit p a all n.val n.property
    let s := nearUnit p a all m.val m.property
    KillsLevel p 1 (diffEnd (inverseTail t s) ident) := by
  let t := nearUnit p a all n.val n.property
  let s := nearUnit p a all m.val m.property
  apply (fixes_iff_difference p 1 (inverseTail t s)).1
  intro x hx
  change t.backward.map (s.backward.map x) = x
  rw [inverse_fixes_level (fun _ h => near_on_level m.property h) s.left x hx,
    inverse_fixes_level (fun _ h => near_on_level n.property h) t.left x hx]

theorem exact_step_delta (p a : Nat) (all : ∀ x : G, Killed p a x)
    (n m : InvisibleMap p G) :
    let t := nearUnit p a all n.val n.property
    let s := nearUnit p a all m.val m.property
    (diffEnd (groupStep p a all n m).val (ringBracket n.val m.val)).map =
      (compEnd (ringBracket n.val m.val) (diffEnd (inverseTail t s) ident)).map := by
  let t := nearUnit p a all n.val n.property
  let s := nearUnit p a all m.val m.property
  funext x
  change diff ((groupDisplacement t s).map x) ((ringBracket n.val m.val).map x) =
    (ringBracket n.val m.val).map (diff ((inverseTail t s).map x) x)
  rw [exact_identity t s _ _ rfl rfl,map_diff]

theorem standard_comparison (p a : Nat) (all : ∀ x : G, Killed p a x)
    (n : InvisibleMap p G) (r : Observation G G) (k : Nat)
    (hn : KillsLevel p k n.val) (err : KillsLevel p (k+1) (diffEnd n.val r))
    (fs : List (InvisibleMap p G)) :
    KillsLevel p (k+fs.length+1)
      (diffEnd (groupChain p a all n fs).val (ringChain r (fs.map Subtype.val))) := by
  induction fs generalizing n r k with
  | nil => exact err
  | cons m more ih =>
    let next := groupStep p a all n m
    have hk : KillsLevel p (k+1) next.val :=
      group_displacement_level _ _ rfl rfl hn m.property
    have er₁ := product_level (additive_commutator_level hn m.property)
      (inverse_tail_delta p a all n m)
    have er₂ := additive_commutator_level err m.property
    have l₁ : KillsLevel p (k+1+1) (diffEnd next.val (ringBracket n.val m.val)) :=
      fun x hx => (congrFun (exact_step_delta p a all n m) x).trans (er₁ x hx)
    have l₂ : KillsLevel p (k+1+1)
        (diffEnd (ringBracket n.val m.val) (ringBracket r m.val)) :=
      fun x hx => (congrFun (ring_delta n.val r m.val) x).trans (er₂ x hx)
    have ec : KillsLevel p (k+1+1) (diffEnd next.val (ringBracket r m.val)) :=
      fun x hx => (congrFun (combine_delta next.val (ringBracket n.val m.val) (ringBracket r m.val)) x).symm.trans
        (add_level l₁ l₂ x hx)
    have h := ih next (ringBracket r m.val) (k+1) hk ec
    simpa [next,groupChain,ringChain,List.length_cons,Nat.add_assoc,Nat.add_comm 1] using h

theorem same_at_uniform_cutoff (p a : Nat) (all : ∀ x : G, Killed p a x)
    (n : InvisibleMap p G) (fs : List (InvisibleMap p G)) (h : a ≤ 2+fs.length) :
    (groupChain p a all n fs).val.map = (ringChain n.val (fs.map Subtype.val)).map := by
  have er := standard_comparison p a all n n.val 1 n.property (short_zero_diff p 0 2 n.val).1 fs
  funext x
  apply diff_eq_zero.1
  exact descending (by omega) er x (all x)

section Coordinates
variable (p q : Nat) [BigBase p] (e : Fin q → Nat)
local notation "hp" => BigBase.gt (p := p)
local instance : Carrier (PrimaryProduct p q e) := productCarrier p q e (Nat.zero_lt_of_lt hp)
local notation "O" => PrimaryProduct p q e

theorem short_comparison (j : Fin q) (a b : Nat) (ha : e j+1=a) (upper : ∀ i, e i+1 ≤ a)
    (bound : ∀ i ≠ j, e i+1 ≤ b) (n : InvisibleMap p O) (r : Observation O O) (k : Nat)
    (hn : ShortLevel p b k n.val) (err : ShortLevel p b (k+1) (diffEnd n.val r))
    (fs : List (InvisibleMap p O)) :
    let all := mixed_uniform_exponent p q e (Nat.zero_lt_of_lt hp) a upper
    ShortLevel p b (k+fs.length+1)
      (diffEnd (groupChain p a all n fs).val (ringChain r (fs.map Subtype.val))) := by
  let all := mixed_uniform_exponent p q e (Nat.zero_lt_of_lt hp) a upper
  let P := topAxis p q e j
  let Q := shortAxis p q e j
  have split := axis_split p q e j
  have small := short_axis_bound p q e j b bound
  have top := top_is_multiple p q e j a ha upper
  induction fs generalizing n r k with
  | nil => exact err
  | cons m more ih =>
    let next := groupStep p a all n m
    let t := nearUnit p a all n.val n.property
    let s := nearUnit p a all m.val m.property
    let u : InvisibleMap p O := ⟨diffEnd (inverseTail t s) ident,inverse_tail_delta p a all n m⟩
    have hb := short_bracket_step hn m.property split small (top m)
    have hnext : ShortLevel p b (k+1) next.val := short_for_group t s rfl rfl hb
    have h₁ := short_times_right hb u.property split small (top u)
    have h₂ := short_bracket_step err m.property split small (top m)
    have errs := short_add (short_congr (exact_step_delta p a all n m).symm h₁)
      (short_congr (ring_delta n.val r m.val).symm h₂)
    have ec := short_congr (combine_delta next.val (ringBracket n.val m.val) (ringBracket r m.val)) errs
    have h := ih next (ringBracket r m.val) (k+1) hnext ec
    simpa [next,groupChain,ringChain,List.length_cons,Nat.add_assoc,Nat.add_comm 1] using h

theorem same_at_short_cutoff (j : Fin q) (a b : Nat) (ha : e j+1=a) (upper : ∀ i, e i+1 ≤ a)
    (bound : ∀ i ≠ j, e i+1 ≤ b) (n : InvisibleMap p O) (fs : List (InvisibleMap p O))
    (cutoff : b ≤ 1+fs.length) :
    let all := mixed_uniform_exponent p q e (Nat.zero_lt_of_lt hp) a upper
    (groupChain p a all n fs).val.map = (ringChain n.val (fs.map Subtype.val)).map := by
  let all := mixed_uniform_exponent p q e (Nat.zero_lt_of_lt hp) a upper
  cases fs with
  | nil => rfl
  | cons m more =>
    let next := groupStep p a all n m
    let t := nearUnit p a all n.val n.property
    let s := nearUnit p a all m.val m.property
    let u : InvisibleMap p O := ⟨diffEnd (inverseTail t s) ident,inverse_tail_delta p a all n m⟩
    have hb := base_image_level p q e j a b ha upper bound n m
    have hnext : ShortLevel p b 2 next.val := short_for_group t s rfl rfl hb
    have err := short_congr (exact_step_delta p a all n m).symm
      (short_times_right hb u.property (axis_split p q e j) (short_axis_bound p q e j b bound)
        (top_is_multiple p q e j a ha upper u))
    have er := short_comparison p q e j a b ha upper bound next (ringBracket n.val m.val) 2 hnext err more
    have z : b+1-(2+more.length+1) = 0 := by simp at cutoff; omega
    funext x
    have hx := er.2 x
    rw [z] at hx
    exact diff_eq_zero.1 hx

end Coordinates

def LieCenter (p : Nat) : Nat → Observation G G → Prop
  | 0, n => ∀ x, n.map x = Carrier.z
  | k+1, n => ∀ m : InvisibleMap p G, LieCenter p k (ringBracket n m.val)

def GroupCenter (p a : Nat) (all : ∀ x : G, Killed p a x) : Nat → InvisibleMap p G → Prop
  | 0, n => ∀ x, (near n.val).map x = x
  | k+1, n => ∀ m : InvisibleMap p G, GroupCenter p a all k (groupStep p a all n m)

theorem lie_center_chain (p k : Nat) (n : Observation G G) :
    LieCenter p k n ↔ ∀ fs : List (InvisibleMap p G), fs.length=k →
      ∀ x, (ringChain n (fs.map Subtype.val)).map x = Carrier.z := by
  induction k generalizing n with
  | zero =>
    constructor
    · intro h fs hf
      cases fs with
      | nil => exact h
      | cons f fs => simp at hf
    · intro h
      exact h [] rfl
  | succ k ih =>
    constructor
    · intro h fs hf
      cases fs with
      | nil => simp at hf
      | cons m more =>
        exact (ih (ringBracket n m.val)).1 (h m) more (by simpa using hf)
    · intro h m
      exact (ih (ringBracket n m.val)).2 (fun fs hf => h (m::fs) (by simp [hf]))

theorem group_center_chain (p a : Nat) (all : ∀ x : G, Killed p a x)
    (k : Nat) (n : InvisibleMap p G) :
    GroupCenter p a all k n ↔ ∀ fs : List (InvisibleMap p G), fs.length=k →
      ∀ x, (groupChain p a all n fs).val.map x = Carrier.z := by
  induction k generalizing n with
  | zero =>
    have hz : (∀ x, (near n.val).map x = x) ↔ ∀ x, n.val.map x = Carrier.z := by
      constructor
      · intro h x
        have eq : x ⋆ₐ n.val.map x = x := h x
        have eq' := congrArg (fun y => diff y x) eq
        rw [Carrier.comm x _,diff,Carrier.assoc,Carrier.rightInv,Carrier.rightZero] at eq'
        exact eq'.trans (diff_refl x)
      · intro h x
        change x ⋆ₐ n.val.map x = x
        rw [h x,Carrier.rightZero]
    constructor
    · intro h fs hf
      cases fs with
      | nil => exact hz.1 h
      | cons f fs => simp at hf
    · intro h
      exact hz.2 (h [] rfl)
  | succ k ih =>
    constructor
    · intro h fs hf
      cases fs with
      | nil => simp at hf
      | cons m more => exact (ih (groupStep p a all n m)).1 (h m) more (by simpa using hf)
    · intro h m
      exact (ih (groupStep p a all n m)).2 (fun fs hf => h (m::fs) (by simp [hf]))

theorem centers_agree_when_chains_agree (p a : Nat) (all : ∀ x : G, Killed p a x)
    (k : Nat) (n : InvisibleMap p G) (agree : ∀ fs : List (InvisibleMap p G), fs.length=k →
      (groupChain p a all n fs).val.map = (ringChain n.val (fs.map Subtype.val)).map) :
    GroupCenter p a all k n ↔ LieCenter p k n.val := by
  rw [group_center_chain,lie_center_chain]
  exact ⟨fun h fs hf x => (congrFun (agree fs hf) x).symm.trans (h fs hf x),
    fun h fs hf x => (congrFun (agree fs hf) x).trans (h fs hf x)⟩

theorem uniform_penultimate (p a : Nat) (all : ∀ x : G, Killed p a x) (n : InvisibleMap p G) :
    GroupCenter p a all (a-2) n ↔ LieCenter p (a-2) n.val :=
  centers_agree_when_chains_agree p a all (a-2) n
    (fun fs hf => same_at_uniform_cutoff p a all n fs (by omega))

theorem unique_penultimate (p q : Nat) [BigBase p] (e : Fin q → Nat) (j : Fin q) (a b : Nat)
    (ha : e j+1=a) (upper : ∀ i, e i+1 ≤ a) (bound : ∀ i ≠ j, e i+1 ≤ b) :
    letI := productCarrier p q e (Nat.zero_lt_of_lt (BigBase.gt (p := p)))
    let all := mixed_uniform_exponent p q e (Nat.zero_lt_of_lt (BigBase.gt (p := p))) a upper
    ∀ n : InvisibleMap p (PrimaryProduct p q e),
      GroupCenter p a all (b-1) n ↔ LieCenter p (b-1) n.val := by
  letI := productCarrier p q e (Nat.zero_lt_of_lt (BigBase.gt (p := p)))
  let all := mixed_uniform_exponent p q e (Nat.zero_lt_of_lt (BigBase.gt (p := p))) a upper
  change ∀ n : InvisibleMap p (PrimaryProduct p q e),
    GroupCenter p a all (b-1) n ↔ LieCenter p (b-1) n.val
  intro n
  exact centers_agree_when_chains_agree p a all (b-1) n
    (fun fs hf => same_at_short_cutoff p q e j a b ha upper bound n fs (by omega))

theorem combined_penultimate (p q : Nat) [BigBase p] (e : Fin q → Nat) (j i : Fin q)
    (a b : Nat) (ha : e j+1=a) (hi : e i+1=b)
    (upper : ∀ l, e l+1 ≤ a) (bound : ∀ l ≠ j, e l+1 ≤ b) :
    letI := productCarrier p q e (Nat.zero_lt_of_lt (BigBase.gt (p := p)))
    let all := mixed_uniform_exponent p q e (Nat.zero_lt_of_lt (BigBase.gt (p := p))) a upper
    ∀ n : InvisibleMap p (PrimaryProduct p q e),
      GroupCenter p a all (min (a-1) b - 1) n ↔ LieCenter p (min (a-1) b - 1) n.val := by
  letI := productCarrier p q e (Nat.zero_lt_of_lt (BigBase.gt (p := p)))
  let all := mixed_uniform_exponent p q e (Nat.zero_lt_of_lt (BigBase.gt (p := p))) a upper
  change ∀ n : InvisibleMap p (PrimaryProduct p q e),
    GroupCenter p a all (min (a-1) b - 1) n ↔ LieCenter p (min (a-1) b - 1) n.val
  intro n
  by_cases same : a=b
  · rw [Nat.min_eq_left (by omega),show a-1-1=a-2 by omega]
    exact uniform_penultimate p a all n
  · have h := upper i
    rw [Nat.min_eq_right (by omega)]
    exact unique_penultimate p q e j a b ha upper bound n

#print axioms same_at_uniform_cutoff
#print axioms same_at_short_cutoff
#print axioms uniform_penultimate
#print axioms unique_penultimate
#print axioms combined_penultimate
end SignalY.PenultimateCorrespondence

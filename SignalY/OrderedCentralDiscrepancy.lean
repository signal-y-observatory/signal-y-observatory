import SignalY.UniformCentralStages

/-! §7.326.1: the fixed ordered discrepancy bundle has affine fibers;
a group-generating bundle detects the common centralizer in a quotient. -/
namespace SignalY.OrderedCentralDiscrepancy
open SignalY.AffineSections SignalY.NestedAffineFibers SignalY.PrivateTerminalDirections
open SignalY.InvisibleEndomorphisms SignalY.OrderLoweringFiltration
open SignalY.InvisibleAutomorphismFiltration SignalY.SplitSocleLifting SignalY.ExactGroupCommutator
open SignalY.UniformMaximalExponent
open scoped SignalY.AffineSections
variable {G : Type u} [Carrier G]

local instance : Std.Associative (Carrier.add : G → G → G) := ⟨Carrier.assoc⟩
local instance : Std.Commutative (Carrier.add : G → G → G) := ⟨Carrier.comm⟩

def lhs (s c n : Observation G G) :=
  diffEnd (compEnd n s) (compEnd (near c) (compEnd s n))

def rhs (s c : Observation G G) := compEnd c s

theorem balance (a b c d : G) : a ⋆ₐ b = c ⋆ₐ d ↔ diff b d = diff c a := by
  constructor
  · intro h
    have e : (a ⋆ₐ b) ⋆ₐ (∼a ⋆ₐ ∼d) = (c ⋆ₐ d) ⋆ₐ (∼a ⋆ₐ ∼d) :=
      congrArg (fun z => z ⋆ₐ (∼a ⋆ₐ ∼d)) h
    have l : (a ⋆ₐ b) ⋆ₐ (∼a ⋆ₐ ∼d) = (a ⋆ₐ ∼a) ⋆ₐ (b ⋆ₐ ∼d) := by ac_rfl
    have r : (c ⋆ₐ d) ⋆ₐ (∼a ⋆ₐ ∼d) = (d ⋆ₐ ∼d) ⋆ₐ (c ⋆ₐ ∼a) := by ac_rfl
    rw [l,r,Carrier.rightInv,Carrier.rightInv,Carrier.comm Carrier.z _,Carrier.rightZero,
      Carrier.comm Carrier.z _,Carrier.rightZero] at e
    exact e
  · intro h
    calc
      a ⋆ₐ b = a ⋆ₐ (diff b d ⋆ₐ d) := by rw [diff_recovers]
      _ = a ⋆ₐ (diff c a ⋆ₐ d) := by rw [h]
      _ = (diff c a ⋆ₐ a) ⋆ₐ d := by ac_rfl
      _ = c ⋆ₐ d := by rw [diff_recovers]

theorem point_affine (s c n : Observation G G) (x : G) :
    (near n).map (s.map x) = (near c).map (s.map ((near n).map x)) ↔
      (lhs s c n).map x = (rhs s c).map x := by
  change s.map x ⋆ₐ n.map (s.map x) = (near c).map (s.map (x ⋆ₐ n.map x)) ↔
    diff (n.map (s.map x)) ((near c).map (s.map (n.map x))) = c.map (s.map x)
  rw [s.mapAdd,(near c).mapAdd,balance]
  have h : diff ((near c).map (s.map x)) (s.map x) = c.map (s.map x) := by
    change diff (s.map x ⋆ₐ c.map (s.map x)) (s.map x) = _
    rw [Carrier.comm (s.map x),diff,Carrier.assoc,Carrier.rightInv,Carrier.rightZero]
  rw [h]

theorem lhs_sub (s c n m : Observation G G) (x : G) :
    (lhs s c (diffEnd n m)).map x =
      diff ((lhs s c n).map x) ((lhs s c m).map x) := by
  change diff (diff (n.map (s.map x)) (m.map (s.map x)))
    ((near c).map (s.map (diff (n.map x) (m.map x)))) = _
  rw [map_diff,map_diff]
  change diff (diff (n.map (s.map x)) (m.map (s.map x)))
      (diff ((near c).map (s.map (n.map x))) ((near c).map (s.map (m.map x)))) =
    diff (diff (n.map (s.map x)) ((near c).map (s.map (n.map x))))
      (diff (m.map (s.map x)) ((near c).map (s.map (m.map x))))
  have rotate (a b c d : G) : diff (diff a b) (diff c d) = diff (a ⋆ₐ d) (b ⋆ₐ c) := by
    rw [diff_add,diff_symm d c]
    rfl
  rw [rotate,rotate,Carrier.comm (m.map (s.map x))]

theorem lhs_add (s c n m : Observation G G) (x : G) :
    (lhs s c (addEnd n m)).map x =
      (lhs s c n).map x ⋆ₐ (lhs s c m).map x := by
  change diff (n.map (s.map x) ⋆ₐ m.map (s.map x))
    ((near c).map (s.map (n.map x ⋆ₐ m.map x))) = _
  rw [s.mapAdd,(near c).mapAdd,diff_add]
  rfl

def Fiber {I : Type v} (p : Nat) (S : I → Lift (G := G)) (C : I → Observation G G)
    (n : Observation G G) :=
  KillsLevel p 1 n ∧ ∀ i x, (lhs (S i).forward (C i) n).map x = (rhs (S i).forward (C i)).map x

def CommonKernel {I : Type v} (p : Nat) (S : I → Lift (G := G)) (C : I → Observation G G)
    (n : Observation G G) :=
  KillsLevel p 1 n ∧ ∀ i x, (lhs (S i).forward (C i) n).map x = Carrier.z

theorem common_kernel_add {I : Type v} (p : Nat) (S : I → Lift (G := G)) (C : I → Observation G G)
    {n k : Observation G G} (hn : CommonKernel p S C n) (hk : CommonKernel p S C k) :
    CommonKernel p S C (addEnd n k) := by
  refine ⟨add_level hn.1 hk.1,fun i x => ?_⟩
  rw [lhs_add,hn.2 i x,hk.2 i x,Carrier.rightZero]

theorem common_kernel_sub {I : Type v} (p : Nat) (S : I → Lift (G := G)) (C : I → Observation G G)
    {n k : Observation G G} (hn : CommonKernel p S C n) (hk : CommonKernel p S C k) :
    CommonKernel p S C (diffEnd n k) := by
  refine ⟨diff_level hn.1 hk.1,fun i x => ?_⟩
  rw [lhs_sub,hn.2 i x,hk.2 i x,diff_refl]

theorem anchor_coset {I : Type v} (p : Nat) (S : I → Lift (G := G)) (C : I → Observation G G)
    (n anchor : Observation G G) (h : Fiber p S C anchor) :
    Fiber p S C n ↔ KillsLevel p 1 n ∧ CommonKernel p S C (diffEnd n anchor) := by
  constructor
  · intro hn
    refine ⟨hn.1,diff_level hn.1 h.1,fun i x => ?_⟩
    rw [lhs_sub,hn.2 i x,h.2 i x,diff_refl]
  · rintro ⟨hn,_,hd⟩
    refine ⟨hn,fun i x => ?_⟩
    have eq := hd i x
    rw [lhs_sub] at eq
    exact (diff_eq_zero.1 eq).trans (h.2 i x)

theorem translate_kernel {I : Type v} (p : Nat) (S : I → Lift (G := G)) (C : I → Observation G G)
    (n k : Observation G G) (hn : Fiber p S C n) (hk : CommonKernel p S C k) :
    Fiber p S C (addEnd n k) := by
  have h : (diffEnd (addEnd n k) n).map = k.map := by
    funext x
    change diff (n.map x ⋆ₐ k.map x) (n.map x) = k.map x
    rw [Carrier.comm (n.map x),diff,Carrier.assoc,Carrier.rightInv,Carrier.rightZero]
  apply (anchor_coset p S C _ n hn).2
  refine ⟨add_level hn.1 hk.1,?_,?_⟩
  · intro x hx
    rw [h]
    exact hk.1 x hx
  · intro i x
    change diff ((diffEnd (addEnd n k) n).map ((S i).forward.map x))
      ((near (C i)).map ((S i).forward.map ((diffEnd (addEnd n k) n).map x))) = _
    rw [h]
    exact hk.2 i x

theorem fiber_fork {I : Type v} (p : Nat) (S : I → Lift (G := G)) (C : I → Observation G G) :
    (∀ n, ¬ Fiber p S C n) ∨
      ∃ anchor, Fiber p S C anchor ∧ ∀ n, Fiber p S C n ↔
        ∃ k, CommonKernel p S C k ∧ n.map = (addEnd anchor k).map := by
  classical
  by_cases h : ∃ n, Fiber p S C n
  · obtain ⟨a,ha⟩ := h
    refine Or.inr ⟨a,ha,fun n => ⟨?_,?_⟩⟩
    · intro hn
      refine ⟨diffEnd n a,((anchor_coset p S C n a ha).1 hn).2,funext (fun x => ?_)⟩
      change n.map x = a.map x ⋆ₐ diff (n.map x) (a.map x)
      rw [Carrier.comm,diff_recovers]
    · rintro ⟨k,hk,eq⟩
      have h := translate_kernel p S C a k ha hk
      have he : n=addEnd a k := by cases n; cases k; cases a; cases eq; rfl
      exact he.symm ▸ h
  · exact Or.inl (fun n hn => h ⟨n,hn⟩)

def liftMul (t s : Lift (G := G)) : Lift (G := G) where
  forward := compEnd t.forward s.forward
  backward := compEnd s.backward t.backward
  left := by intro x; change s.backward.map (t.backward.map (t.forward.map (s.forward.map x))) = x; rw [t.left,s.left]
  right := by intro x; change t.forward.map (s.forward.map (s.backward.map (t.backward.map x))) = x; rw [s.right,t.right]

def liftInv (t : Lift (G := G)) : Lift (G := G) :=
  ⟨t.backward,t.forward,t.right,t.left⟩

def liftId : Lift (G := G) := ⟨ident,ident,fun _ => rfl,fun _ => rfl⟩

theorem point_discrepancy (t s : Lift (G := G)) (c : Observation G G)
    (hc : ∀ x, t.forward.map (s.forward.map x) = (near c).map (s.forward.map (t.forward.map x))) :
    c.map = (groupDisplacement t s).map := by
  funext y
  have h := hc (t.backward.map (s.backward.map y))
  rw [t.right,s.right] at h
  change (bracket t s).map y = y ⋆ₐ c.map y at h
  change c.map y = diff ((bracket t s).map y) y
  rw [h,Carrier.comm y,diff,Carrier.assoc,Carrier.rightInv,Carrier.rightZero]

theorem distinct_fibers {I : Type v} (p a : Nat) (all : ∀ x : G, Killed p a x)
    (S : I → Lift (G := G)) (C D : I → Observation G G) (n : Observation G G)
    (hn : Fiber p S C n) (hd : Fiber p S D n) : ∀ i, (C i).map = (D i).map := by
  intro i
  let t := nearUnit p a all n hn.1
  exact (point_discrepancy t (S i) (C i) (fun x => (point_affine _ _ _ x).2 (hn.2 i x))).trans
    (point_discrepancy t (S i) (D i) (fun x => (point_affine _ _ _ x).2 (hd.2 i x))).symm

/-- Only multiplication by elements of the chosen ambient subgroup is
needed: a quotient by a normal subgroup supplies this interface. -/
structure QuotientTest (G : Type u) [Carrier G] where
  member : Lift (G := G) → Prop
  one : member liftId
  mul : ∀ t s, member t → member s → member (liftMul t s)
  inv : ∀ t, member t → member (liftInv t)
  rel : (G → G) → (G → G) → Prop
  equiv : Equivalence rel
  pre : ∀ t : Lift (G := G), member t → ∀ {f g}, rel f g → rel (t.forward.map ∘ f) (t.forward.map ∘ g)
  post : ∀ t : Lift (G := G), member t → ∀ {f g}, rel f g → rel (f ∘ t.forward.map) (g ∘ t.forward.map)

def CommutesMod (Q : QuotientTest G) (t s : Lift (G := G)) :=
  Q.rel (t.forward.map ∘ s.forward.map) (s.forward.map ∘ t.forward.map)

theorem commutes_inverse (Q : QuotientTest G) (t s : Lift (G := G)) (hs : Q.member s)
    (h : CommutesMod Q t s) : CommutesMod Q t (liftInv s) := by
  have hh := Q.pre (liftInv s) (Q.inv s hs) (Q.post (liftInv s) (Q.inv s hs) h)
  have l : s.backward.map ∘ ((t.forward.map ∘ s.forward.map) ∘ s.backward.map) =
      s.backward.map ∘ t.forward.map := by funext x; simp [Function.comp_def,s.right]
  have r : s.backward.map ∘ ((s.forward.map ∘ t.forward.map) ∘ s.backward.map) =
      t.forward.map ∘ s.backward.map := by funext x; simp [Function.comp_def,s.left]
  change Q.rel (s.backward.map ∘ ((t.forward.map ∘ s.forward.map) ∘ s.backward.map))
      (s.backward.map ∘ ((s.forward.map ∘ t.forward.map) ∘ s.backward.map)) at hh
  rw [l,r] at hh
  exact Q.equiv.symm hh

theorem commutes_product (Q : QuotientTest G) (t s r : Lift (G := G))
    (hs : Q.member s) (hr : Q.member r)
    (cs : CommutesMod Q t s) (cr : CommutesMod Q t r) :
    CommutesMod Q t (liftMul s r) :=
  Q.equiv.trans (Q.post r hr cs) (Q.pre s hs cr)

def word {I : Type v} (S : I → Lift (G := G)) : List (Sum I I) → Lift (G := G)
  | [] => liftId
  | Sum.inl i :: w => liftMul (S i) (word S w)
  | Sum.inr i :: w => liftMul (liftInv (S i)) (word S w)

theorem generating_test {I : Type v} (Q : QuotientTest G) (S : I → Lift (G := G))
    (mem : ∀ i, Q.member (S i))
    (gen : ∀ s : Lift (G := G), Q.member s → ∃ w, (word S w).forward.map = s.forward.map)
    (t : Lift (G := G)) :
    (∀ i, CommutesMod Q t (S i)) ↔ ∀ s, Q.member s → CommutesMod Q t s := by
  constructor
  · intro h s hs
    have hh (w : List (Sum I I)) : Q.member (word S w) ∧ CommutesMod Q t (word S w) := by
      induction w with
      | nil => exact ⟨Q.one,Q.equiv.refl _⟩
      | cons x w ih =>
        cases x with
        | inl i => exact ⟨Q.mul _ _ (mem i) ih.1,commutes_product Q t (S i) (word S w) (mem i) ih.1 (h i) ih.2⟩
        | inr i =>
          have mi := Q.inv (S i) (mem i)
          exact ⟨Q.mul _ _ mi ih.1, commutes_product Q t (liftInv (S i)) (word S w) mi ih.1
            (commutes_inverse Q t (S i) (mem i) (h i)) ih.2⟩
    obtain ⟨w,hw⟩ := gen s hs
    have hh := (hh w).2
    unfold CommutesMod at *
    rwa [hw] at hh
  · exact fun h i => h (S i) (mem i)

theorem commutes_iff_discrepancy_neutral (Q : QuotientTest G) (t s : Lift (G := G))
    (ht : Q.member t) (hs : Q.member s) : CommutesMod Q t s ↔ Q.rel (bracket t s).map id := by
  constructor
  · intro h
    have hh := Q.post (liftMul (liftInv t) (liftInv s)) (Q.mul _ _ (Q.inv t ht) (Q.inv s hs)) h
    have r : (s.forward.map ∘ t.forward.map) ∘
        (t.backward.map ∘ s.backward.map) = id := by
      funext x; simp [Function.comp_def,t.right,s.right]
    change Q.rel (bracket t s).map ((s.forward.map ∘ t.forward.map) ∘
      (t.backward.map ∘ s.backward.map)) at hh
    rwa [r] at hh
  · intro h
    have hh := Q.post (liftMul s t) (Q.mul _ _ hs ht) h
    change Q.rel ((bracket t s).map ∘ (s.forward.map ∘ t.forward.map))
      (s.forward.map ∘ t.forward.map) at hh
    have l : (bracket t s).map ∘ (s.forward.map ∘ t.forward.map) =
        t.forward.map ∘ s.forward.map := by
      funext x
      change t.forward.map (s.forward.map (t.backward.map (s.backward.map
        (s.forward.map (t.forward.map x))))) = _
      rw [s.left,t.left]
      rfl
    rwa [l] at hh

theorem actual_discrepancy_replays (t s : Lift (G := G)) (x : G) :
    t.forward.map (s.forward.map x) =
      (near (groupDisplacement t s)).map (s.forward.map (t.forward.map x)) := by
  rw [groupDisplacement,near_recovers]
  change _ = t.forward.map (s.forward.map (t.backward.map (s.backward.map (s.forward.map (t.forward.map x)))))
  rw [s.left,t.left]

theorem exact_reconstruction {I : Type v} (p a : Nat) (all : ∀ x : G, Killed p a x)
    (n : InvisibleMap p G) (S : I → InvisibleMap p G) (Q : QuotientTest G)
    (mem : ∀ c : InvisibleMap p G, Q.member (nearUnit p a all c.val c.property))
    (gen : ∀ s : Lift (G := G), Q.member s →
      ∃ w, (word (fun i => nearUnit p a all (S i).val (S i).property) w).forward.map = s.forward.map) :
    let tests := fun i => nearUnit p a all (S i).val (S i).property
    let t := nearUnit p a all n.val n.property
    (∀ s, Q.member s → CommutesMod Q t s) ↔
    ∃ C : I → Observation G G, Fiber p tests C n.val ∧
      ∀ i, KillsLevel p 1 (C i) ∧ Q.rel (near (C i)).map id := by
  let tests := fun i => nearUnit p a all (S i).val (S i).property
  let t := nearUnit p a all n.val n.property
  change (∀ s, Q.member s → CommutesMod Q t s) ↔ _
  rw [← generating_test Q tests (fun i => mem (S i)) gen]
  constructor
  · intro center
    let C := fun i => groupDisplacement t (tests i)
    refine ⟨C,⟨n.property,fun i x => (point_affine _ _ _ x).1 (actual_discrepancy_replays t (tests i) x)⟩,
      fun i => ⟨(groupStep p a all n (S i)).property,?_⟩⟩
    have eq : (near (C i)).map = (bracket t (tests i)).map :=
      funext (fun x => near_recovers _ x)
    rw [eq]
    exact (commutes_iff_discrepancy_neutral Q t (tests i) (mem n) (mem (S i))).1 (center i)
  · rintro ⟨C,fiber,neutral⟩ i
    have he := point_discrepancy t (tests i) (C i) (fun x => (point_affine _ _ _ x).2 (fiber.2 i x))
    have h : Q.rel (near (C i)).map id := (neutral i).2
    have eq : (near (C i)).map = (bracket t (tests i)).map := by
      funext x
      change x ⋆ₐ (C i).map x = _
      rw [he]
      exact near_recovers _ x
    rw [eq] at h
    exact (commutes_iff_discrepancy_neutral Q t (tests i) (mem n) (mem (S i))).2 h

#print axioms point_affine
#print axioms fiber_fork
#print axioms distinct_fibers
#print axioms generating_test
#print axioms exact_reconstruction
#print axioms commutes_iff_discrepancy_neutral
end SignalY.OrderedCentralDiscrepancy

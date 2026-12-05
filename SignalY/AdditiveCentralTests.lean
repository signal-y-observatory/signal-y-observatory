import SignalY.OrderedCentralDiscrepancy

/-! §7.326.2: the additive bundle is a quotient-valued observation;
single-test deletion retains a private witness exactly when it changes the kernel. -/
namespace SignalY.AdditiveCentralTests
open SignalY.AffineSections SignalY.NestedAffineFibers SignalY.PrivateTerminalDirections
open SignalY.InvisibleEndomorphisms SignalY.OrderLoweringFiltration
open SignalY.InvisibleAutomorphismFiltration SignalY.ExactGroupCommutator
open SignalY.UniformMaximalExponent SignalY.PenultimateCorrespondence
open SignalY.OrderedCentralDiscrepancy
open scoped SignalY.AffineSections

variable {G : Type u} [Carrier G]

theorem obs_ext {f g : Observation G G} (h : ∀ x, f.map x = g.map x) : f=g := by
  have h' := funext h
  cases f; cases g; cases h'; rfl

theorem minus_map (f : Observation G G) (x : G) : (minus f).map x = ∼(f.map x) := by
  change Carrier.z ⋆ₐ ∼(f.map x) = _
  rw [Carrier.comm,Carrier.rightZero]

@[instance_reducible] def endCarrier : Carrier (Observation G G) where
  z := zeroEnd
  add := addEnd
  neg := minus
  assoc := fun f g h => obs_ext (fun x => Carrier.assoc (f.map x) (g.map x) (h.map x))
  comm := fun f g => obs_ext (fun x => Carrier.comm (f.map x) (g.map x))
  rightZero := fun f => obs_ext (fun x => Carrier.rightZero (f.map x))
  rightInv := fun f => obs_ext (fun x => by
    change f.map x ⋆ₐ (minus f).map x = Carrier.z
    rw [minus_map,Carrier.rightInv])

@[instance_reducible] def invisibleCarrier (p : Nat) : Carrier (InvisibleMap p G) where
  z := ⟨zeroEnd,zero_level p 1⟩
  add f g := ⟨addEnd f.val g.val,add_level f.property g.property⟩
  neg f := ⟨minus f.val,minus_level f.property⟩
  assoc f g h := Subtype.ext (@Carrier.assoc _ endCarrier f.val g.val h.val)
  comm f g := Subtype.ext (@Carrier.comm _ endCarrier f.val g.val)
  rightZero f := Subtype.ext (@Carrier.rightZero _ endCarrier f.val)
  rightInv f := Subtype.ext (@Carrier.rightInv _ endCarrier f.val)

theorem bracket_add_left (f g x : Observation G G) :
    ringBracket (addEnd f g) x = addEnd (ringBracket f x) (ringBracket g x) := by
  apply obs_ext
  intro y
  change diff (f.map (x.map y) ⋆ₐ g.map (x.map y)) (x.map (f.map y ⋆ₐ g.map y)) = _
  rw [x.mapAdd,diff_add]
  rfl

theorem bracket_add_right (n x y : Observation G G) :
    ringBracket n (addEnd x y) = addEnd (ringBracket n x) (ringBracket n y) := by
  apply obs_ext
  intro z
  change diff (n.map (x.map z ⋆ₐ y.map z)) (x.map (n.map z) ⋆ₐ y.map (n.map z)) = _
  rw [n.mapAdd,diff_add]
  rfl

theorem bracket_sub_left (f g x : Observation G G) :
    ringBracket (diffEnd f g) x = diffEnd (ringBracket f x) (ringBracket g x) :=
  obs_ext (fun y => (congrFun (ring_delta f g x) y).symm)

theorem bracket_zero_left (x : Observation G G) : ringBracket zeroEnd x = zeroEnd := by
  apply obs_ext
  intro y
  change diff Carrier.z (x.map Carrier.z) = Carrier.z
  rw [x.mapZero,diff_refl]

theorem bracket_zero_right (x : Observation G G) : ringBracket x zeroEnd = zeroEnd := by
  apply obs_ext
  intro y
  change diff (x.map Carrier.z) Carrier.z = Carrier.z
  rw [x.mapZero,diff_refl]

theorem bracket_sub_right (n x y : Observation G G) :
    ringBracket n (diffEnd x y) = diffEnd (ringBracket n x) (ringBracket n y) := by
  apply obs_ext
  intro z
  change diff (n.map (diff (x.map z) (y.map z))) (diff (x.map (n.map z)) (y.map (n.map z))) = _
  rw [map_diff]
  change diff (diff (n.map (x.map z)) (n.map (y.map z))) (diff (x.map (n.map z)) (y.map (n.map z))) =
    diff (diff (n.map (x.map z)) (x.map (n.map z))) (diff (n.map (y.map z)) (y.map (n.map z)))
  have swap (a b c d : G) : diff (diff a b) (diff c d) = diff (a ⋆ₐ d) (b ⋆ₐ c) := by
    rw [diff_add,diff_symm d c]
    rfl
  rw [swap,swap,Carrier.comm (n.map (y.map z))]

theorem lie_zero (p : Nat) (k : Nat) : LieCenter p k (zeroEnd : Observation G G) := by
  induction k with
  | zero => exact fun _ => rfl
  | succ k ih => intro x; rw [bracket_zero_left]; exact ih

theorem lie_add (p k : Nat) {n m : Observation G G} :
    LieCenter p k n → LieCenter p k m → LieCenter p k (addEnd n m) := by
  induction k generalizing n m with
  | zero =>
    intro hn hm x
    change n.map x ⋆ₐ m.map x = _
    rw [hn x,hm x,Carrier.rightZero]
  | succ k ih =>
    intro hn hm x
    rw [bracket_add_left]
    exact ih (hn x) (hm x)

theorem lie_sub (p k : Nat) {n m : Observation G G} :
    LieCenter p k n → LieCenter p k m → LieCenter p k (diffEnd n m) := by
  induction k generalizing n m with
  | zero =>
    intro hn hm x
    change diff (n.map x) (m.map x) = _
    rw [hn x,hm x,diff_refl]
  | succ k ih =>
    intro hn hm x
    rw [bracket_sub_left]
    exact ih (hn x) (hm x)

def layer (p k : Nat) : @Subgroup (InvisibleMap p G) (invisibleCarrier p) := by
  letI := invisibleCarrier (G := G) p
  exact ⟨fun n => LieCenter p k n.val,lie_zero p k,
    fun {_f _g} hf hg => lie_add p k hf hg,fun {_x} hx => lie_sub p k (lie_zero p k) hx⟩

def bracketInvisible (p : Nat) (n x : InvisibleMap p G) : InvisibleMap p G :=
  ⟨ringBracket n.val x.val,descending (show 1≤1+1 by decide)
    (additive_commutator_level n.property x.property)⟩

def quotientAdd {A : Type v} [Carrier A] (L : Subgroup A) :
    Quotient (cosetSetoid L) → Quotient (cosetSetoid L) → Quotient (cosetSetoid L) :=
  fun x y => Quotient.liftOn₂ x y (fun a b => residue L (a ⋆ₐ b)) (by
    intro a b c d hab hcd
    apply Quotient.sound
    change L.mem (diff (a ⋆ₐ b) (c ⋆ₐ d))
    rw [diff_add]
    exact L.add hab hcd)

def observe {I : Type v} (p k : Nat) (tests : I → InvisibleMap p G)
    (n : InvisibleMap p G) :
    letI := invisibleCarrier (G := G) p
    I → Quotient (cosetSetoid (layer (G := G) p k)) := by
  letI := invisibleCarrier (G := G) p
  exact fun i => residue (layer p k) (bracketInvisible p n (tests i))

theorem observe_add {I : Type v} (p k : Nat) (tests : I → InvisibleMap p G) :
    letI := invisibleCarrier (G := G) p
    ∀ n m, observe p k tests (n ⋆ₐ m) = fun i =>
      quotientAdd (layer p k) (observe p k tests n i) (observe p k tests m i) := by
  letI := invisibleCarrier (G := G) p
  intro n m
  funext i
  apply congrArg (residue (layer p k))
  apply Subtype.ext
  exact bracket_add_left n.val m.val (tests i).val

inductive Generated {I : Type v} (p : Nat) (test : I → InvisibleMap p G) : Observation G G → Prop
  | atom (i : I) : Generated p test (test i).val
  | zero : Generated p test zeroEnd
  | sum {n m} : Generated p test n → Generated p test m → Generated p test (addEnd n m)
  | sub {n m} : Generated p test n → Generated p test m → Generated p test (diffEnd n m)

theorem additive_generators_suffice {I : Type v} (p k : Nat) (tests : I → InvisibleMap p G)
    (gen : ∀ n : InvisibleMap p G, Generated p tests n.val) (n : Observation G G) :
    (∀ i, LieCenter p k (ringBracket n (tests i).val)) ↔ LieCenter p (k+1) n := by
  constructor
  · intro h x
    have lift {y : Observation G G} (hy : Generated p tests y) :
        LieCenter p k (ringBracket n y) := by
      induction hy with
      | atom i => exact h i
      | zero => rw [bracket_zero_right]; exact lie_zero p k
      | sum _ _ ih jh => rw [bracket_add_right]; exact lie_add p k ih jh
      | sub _ _ ih jh => rw [bracket_sub_right]; exact lie_sub p k ih jh
    exact lift (gen x)
  · exact fun h i => h (tests i)

theorem center_is_quotient_kernel {I : Type v} (p k : Nat) (tests : I → InvisibleMap p G)
    (gen : ∀ n : InvisibleMap p G, Generated p tests n.val) :
    letI := invisibleCarrier (G := G) p
    ∀ n, (∀ i, observe p k tests n i = residue (layer p k) Carrier.z) ↔ LieCenter p (k+1) n.val := by
  letI := invisibleCarrier (G := G) p
  intro n
  have e (i : I) :
      observe p k tests n i = residue (layer p k) Carrier.z ↔
      LieCenter p k (ringBracket n.val (tests i).val) :=
    residue_zero_iff (layer p k) (bracketInvisible p n (tests i))
  exact ⟨fun h => (additive_generators_suffice p k tests gen n.val).1 (fun i => (e i).1 (h i)),
    fun h i => (e i).2 ((additive_generators_suffice p k tests gen n.val).2 h i)⟩

section KernelSelection
variable {I : Type v} {A : Type w}

def Passes (ok : I → A → Prop) (keep : I → Prop) (x : A) := ∀ i, keep i → ok i x
def SameKernel (ok : I → A → Prop) (keep all : I → Prop) := ∀ x, Passes ok keep x ↔ Passes ok all x

def PrivateWitness (ok : I → A → Prop) (keep : I → Prop) (j : I) (x : A) :=
  Passes ok (fun i => keep i ∧ i≠j) x ∧ ¬ ok j x

theorem deletion_iff_no_private (ok : I → A → Prop) (keep : I → Prop) (j : I) (hj : keep j) :
    SameKernel ok (fun i => keep i ∧ i≠j) keep ↔ ¬ ∃ x, PrivateWitness ok keep j x := by
  classical
  constructor
  · rintro agree ⟨x,yes,no⟩
    exact no ((agree x).1 yes j hj)
  · intro no x
    refine ⟨?_,fun h i hi => h i hi.1⟩
    intro h i hi
    by_cases eq : i=j
    · subst i
      exact Classical.byContradiction (fun fail => no ⟨x,h,fail⟩)
    · exact h i ⟨hi,eq⟩

theorem reduced_family_iff_no_false_admission (ok : I → A → Prop) (keep all : I → Prop)
    (sub : ∀ i, keep i → all i) :
    SameKernel ok keep all ↔ ¬ ∃ x j, Passes ok keep x ∧ all j ∧ ¬ ok j x := by
  constructor
  · rintro h ⟨x,j,hx,hj,fail⟩
    exact fail ((h x).1 hx j hj)
  · intro no x
    exact ⟨fun h j hj => Classical.byContradiction (fun fail => no ⟨x,j,h,hj,fail⟩),
      fun h i hi => h i (sub i hi)⟩

def InclusionMinimal (ok : I → A → Prop) (keep : I → Prop) :=
  ∀ less : I → Prop, (∀ i, less i → keep i) → (∃ j, keep j ∧ ¬ less j) →
    ¬ SameKernel ok less keep

theorem minimal_iff_private_for_each (ok : I → A → Prop) (keep : I → Prop) :
    InclusionMinimal ok keep ↔ ∀ j, keep j → ∃ x, PrivateWitness ok keep j x := by
  classical
  constructor
  · intro h j hj
    apply Classical.byContradiction
    intro no
    exact h (fun i => keep i ∧ i≠j) (fun _ hi => hi.1) ⟨j,hj,fun hc => hc.2 rfl⟩
      ((deletion_iff_no_private ok keep j hj).2 no)
  · rintro h less sub ⟨j,hj,absent⟩ same
    obtain ⟨x,yes,no⟩ := h j hj
    have hx : Passes ok less x := fun i hi => yes i ⟨sub i hi,fun eq => absent (eq ▸ hi)⟩
    exact no ((same x).1 hx j hj)

end KernelSelection

theorem width_two_empty_tests_suffice (p : Nat) (all : ∀ x : G, Killed p 2 x)
    (n : InvisibleMap p G) : LieCenter p 1 n.val :=
  fun m x => additive_commutator_level n.property m.property x (all x)

theorem empty_does_not_generate {I : Type v} (p : Nat) (tests : I → InvisibleMap p G)
    (empty : ∀ _i : I, False) (n : InvisibleMap p G) (nonzero : ∃ x, n.val.map x ≠ Carrier.z) :
    ¬ Generated p tests n.val := by
  intro h
  have z {m : Observation G G} (hm : Generated p tests m) : LieCenter p 0 m := by
    induction hm with
    | atom i => exact (empty i).elim
    | zero => exact lie_zero p 0
    | sum _ _ h j => exact lie_add p 0 h j
    | sub _ _ h j => exact lie_sub p 0 h j
  obtain ⟨x,hx⟩ := nonzero
  exact hx (z h x)

/-- For a nonabelian test carrier, a single self-commuting test is
never sufficient: either the test itself is a false admission, or it is
central and admits any noncentral witness. -/
theorem singleton_not_sufficient {A : Type v} (ok : A → A → Prop)
    (self : ∀ x, ok x x) (symm : ∀ x y, ok x y → ok y x)
    (noncentral : ∃ x y, ¬ ok x y) (t : A) :
    ¬ ∀ x, ok x t → ∀ y, ok x y := by
  rintro complete
  have c := complete t (self t)
  obtain ⟨x,y,fail⟩ := noncentral
  exact fail (complete x (symm t x (c x)) y)

open SignalY.PrimarySocleObservation in
theorem empty_detector_nongenerator_example :
    let e : Fin 2 → Nat := fun _ => 1
    letI := productCarrier 2 2 e (by decide)
    let F : Fin 0 → InvisibleMap 2 (PrimaryProduct 2 2 e) := fun i => Fin.elim0 i
    (∀ n : InvisibleMap 2 (PrimaryProduct 2 2 e), LieCenter 2 1 n.val) ∧
      ¬ (∀ n : InvisibleMap 2 (PrimaryProduct 2 2 e), Generated 2 F n.val) := by
  letI : BigBase 2 := ⟨by decide⟩
  let e : Fin 2 → Nat := fun _ => 1
  letI := productCarrier 2 2 e (by decide)
  let F : Fin 0 → InvisibleMap 2 (PrimaryProduct 2 2 e) := fun i => Fin.elim0 i
  let n : InvisibleMap 2 (PrimaryProduct 2 2 e) :=
    ⟨cell 2 2 e 0 0 rfl 2,cell_p_invisible 2 2 e 0 0 rfl⟩
  refine ⟨fun r => width_two_empty_tests_suffice 2 (mixed_uniform_exponent 2 2 e (by decide) 2
    (fun i => by simp [e])) r,fun h => ?_⟩
  exact empty_does_not_generate 2 F (fun i => Fin.elim0 i) n
    ⟨ambientUnit 2 2 (by decide) e 0,coordinate_survives 2 2 e 0 0 rfl 0 (by simp [e])⟩ (h n)

#print axioms observe_add
#print axioms center_is_quotient_kernel
#print axioms deletion_iff_no_private
#print axioms reduced_family_iff_no_false_admission
#print axioms minimal_iff_private_for_each
#print axioms empty_detector_nongenerator_example
#print axioms singleton_not_sufficient
#print axioms width_two_empty_tests_suffice
end SignalY.AdditiveCentralTests

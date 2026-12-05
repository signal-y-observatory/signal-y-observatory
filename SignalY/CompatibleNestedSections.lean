import SignalY.AffineSections

/-! §7.320.4: projected section equations and the finite-branching
condition needed to choose one coherent family at every depth. -/
namespace SignalY.CompatibleNestedSections

open SignalY.AffineSections
open scoped SignalY.AffineSections

section Square
variable {CU : Type u} {DU : Type v} {CL : Type w} {DL : Type z}
  [Carrier CU] [Carrier DU] [Carrier CL] [Carrier DL]
variable (f : Observation CU DU) (g : Observation CL DL)
  (p : Observation CU CL) (q : Observation DU DL)

def Compatible (s : Section f) (t : Section g) : Prop :=
  ∀ b, p.map (s.lift b) = t.lift (q.map b)

private theorem isolate {G : Type u} [Carrier G] (a b c : G) :
    a ⋆ₐ b = c ↔ a = c ⋆ₐ ∼b := by
  constructor
  · intro h
    have hh := congrArg (fun x => x ⋆ₐ ∼b) h
    rw [Carrier.assoc, Carrier.rightInv, Carrier.rightZero] at hh
    exact hh
  · intro h
    rw [h, Carrier.assoc, Carrier.comm (∼b) b, Carrier.rightInv, Carrier.rightZero]

def alignment (s : Section f) (t : Section g)
    (commutes : ∀ x, g.map (p.map x) = q.map (f.map x)) (b : DU) : Kernel g :=
  ⟨t.lift (q.map b) ⋆ₐ ∼(p.map (s.lift b)), by
    rw [g.mapAdd, map_neg, t.lock, commutes, s.lock, Carrier.rightInv]⟩

theorem compatible_iff_correction (s : Section f) (t : Section g)
    (commutes : ∀ x, g.map (p.map x) = q.map (f.map x))
    (h : DU → Kernel f) :
    Compatible f g p q (correct f s h) t ↔
      ∀ b, p.map (h b).val = (alignment f g p q s t commutes b).val := by
  unfold Compatible
  simp only [correct, translate, alignment, p.mapAdd]
  exact ⟨fun h b => (isolate _ _ _).mp (h b), fun h b => (isolate _ _ _).mpr (h b)⟩

theorem compatible_additive_iff (s : Section f) (t : Section g)
    (commutes : ∀ x, g.map (p.map x) = q.map (f.map x)) :
    (∃ s' : Section f, Compatible f g p q s' t ∧ Additive f s') ↔
    ∃ h : DU → Kernel f,
      (∀ b, p.map (h b).val = (alignment f g p q s t commutes b).val) ∧
      (∀ b c, (defect f s b c).val ⋆ₐ (h b).val ⋆ₐ (h c).val ⋆ₐ
        ∼((h (b ⋆ₐ c)).val) = Carrier.z) := by
  constructor
  · rintro ⟨s', hc, ha⟩
    let h := correctionFrom f s s'
    have hpoint (b : DU) : (correct f s h).lift b = s'.lift b :=
      correctionFrom_recovers f s s' b
    refine ⟨h, (compatible_iff_correction f g p q s t commutes h).mp ?_, ?_⟩
    · intro b
      rw [hpoint]
      exact hc b
    · intro b c
      rw [← change_defect]
      apply (additive_iff_zero_defect f _).mp ?_ b c
      intro x y
      simp only [hpoint]
      exact ha x y
  · rintro ⟨h, hc, ha⟩
    exact ⟨correct f s h, (compatible_iff_correction f g p q s t commutes _).mpr hc,
      (additive_iff_zero_defect f _).mpr
        (fun b c => (change_defect f s h b c).trans (ha b c))⟩
end Square

section Counterexample
local instance bitCarrier : Carrier Bool where
  z := false
  add := xor
  neg := id
  assoc a b c := show xor (xor a b) c = xor a (xor b c) from by
    cases a <;> cases b <;> cases c <;> decide
  comm a b := show xor a b = xor b a from by cases a <;> cases b <;> decide
  rightZero a := show xor a false = a from by cases a <;> decide
  rightInv a := show xor a a = false from by cases a <;> decide

local instance productCarrier {X Y : Type} [Carrier X] [Carrier Y] : Carrier (X × Y) where
  z := (Carrier.z, Carrier.z)
  add a b := (a.1 ⋆ₐ b.1, a.2 ⋆ₐ b.2)
  neg a := (∼a.1, ∼a.2)
  assoc a b c := Prod.ext (Carrier.assoc a.1 b.1 c.1) (Carrier.assoc a.2 b.2 c.2)
  comm a b := Prod.ext (Carrier.comm a.1 b.1) (Carrier.comm a.2 b.2)
  rightZero a := Prod.ext (Carrier.rightZero a.1) (Carrier.rightZero a.2)
  rightInv a := Prod.ext (Carrier.rightInv a.1) (Carrier.rightInv a.2)

abbrev Bits := Bool × Bool
def ident : Observation Bits Bits := ⟨id, rfl, fun _ _ => rfl⟩
def first : Observation Bits Bool := ⟨Prod.fst, rfl, fun _ _ => rfl⟩

theorem counterexample_commutes (x : Bits) :
    first.map (ident.map x) = first.map (ident.map x) := rfl

theorem counterexample_projections_surjective :
    (∀ a, ∃ b, ident.map b = a) ∧ (∀ a, ∃ b, first.map b = a) :=
  ⟨fun a => ⟨a, rfl⟩, fun a => ⟨(a,false), rfl⟩⟩

theorem separate_sections_incompatible :
    (∃ s : Section ident, Additive ident s) ∧
    (∃ t : Section first, Additive first t) ∧
    ¬ ∃ (s : Section ident) (t : Section first), Compatible ident first ident first s t := by
  refine ⟨⟨⟨id, fun _ => rfl⟩, fun _ _ => rfl⟩,
    ⟨⟨fun b => (b,false), fun _ => rfl⟩, fun _ _ => rfl⟩, ?_⟩
  rintro ⟨s,t,h⟩
  have h0 : (false,false) = t.lift false := (s.lock (false,false)).symm.trans (h (false,false))
  have h1 : (false,true) = t.lift false := (s.lock (false,true)).symm.trans (h (false,true))
  have bad := congrArg Prod.snd (h0.trans h1.symm)
  contradiction
end Counterexample

section FeasibleTree
variable {X : Type u} (child : X → X → Prop)

/-- There is a chain of exactly n child steps out of a. -/
def Reach : Nat → X → Prop
  | 0, _ => True
  | n+1,a => ∃ b, child a b ∧ Reach n b

def Live (a : X) : Prop := ∀ n, Reach child n a

private theorem reach_pred (n : Nat) (a : X) :
    Reach child (n+1) a → Reach child n a := by
  induction n generalizing a with
  | zero => exact fun _ => True.intro
  | succ n ih =>
    rintro ⟨b,hb,hr⟩
    exact ⟨b,hb,ih b hr⟩

private theorem reach_le {m n : Nat} (hmn : m ≤ n) (a : X) :
    Reach child n a → Reach child m a := by
  induction hmn with
  | refl => exact id
  | step _ ih => exact fun h => ih (reach_pred child _ a h)

private theorem uniform_dead (xs : List X)
    (h : ∀ b ∈ xs, ∃ n, ¬ Reach child n b) :
    ∃ n, ∀ b ∈ xs, ¬ Reach child n b := by
  induction xs with
  | nil => exact ⟨0, by simp⟩
  | cons x xs ih =>
    obtain ⟨j,hj⟩ := h x (by simp)
    obtain ⟨k,hk⟩ := ih (fun b hb => h b (by simp [hb]))
    refine ⟨max j k, ?_⟩
    intro b hb hr
    rcases List.mem_cons.mp hb with (rfl | ht)
    · exact hj (reach_le child (Nat.le_max_left _ _) b hr)
    · exact hk b ht (reach_le child (Nat.le_max_right _ _) b hr)

theorem live_child (children : X → List X)
    (covers : ∀ a b, child a b → b ∈ children a) (a : X) (ha : Live child a) :
    ∃ b, child a b ∧ Live child b := by
  classical
  by_cases yes : ∃ b, child a b ∧ Live child b
  · exact yes
  · exfalso
    let xs := (children a).filter (fun b => decide (child a b))
    have dead : ∀ b ∈ xs, ∃ n, ¬ Reach child n b := by
      intro b hb
      have edge : child a b := of_decide_eq_true (List.mem_filter.mp hb).2
      by_cases deadWitness : ∃ n, ¬ Reach child n b
      · exact deadWitness
      · exact False.elim (yes ⟨b,edge,fun n => Classical.byContradiction
          (fun h => deadWitness ⟨n,h⟩)⟩)
    obtain ⟨n,hn⟩ := uniform_dead child xs dead
    obtain ⟨b,hb,hr⟩ := ha (n+1)
    exact hn b (List.mem_filter.mpr ⟨covers a b hb, decide_eq_true hb⟩) hr

/-- Coherent infinite branch from finite-prefix feasibility and finite branching. -/
theorem coherent_branch (children : X → List X)
    (covers : ∀ a b, child a b → b ∈ children a) (a : X)
    (prefixFeasible : ∀ n, Reach child n a) :
    ∃ branch : Nat → X, branch 0 = a ∧ ∀ n, child (branch n) (branch (n+1)) := by
  let advance (x : {a : X // Live child a}) : {a : X // Live child a} :=
    ⟨Classical.choose (live_child child children covers x.val x.property),
      (Classical.choose_spec (live_child child children covers x.val x.property)).2⟩
  let run : Nat → {a : X // Live child a} := Nat.rec ⟨a,prefixFeasible⟩ (fun _ x => advance x)
  refine ⟨fun n => (run n).val, rfl, ?_⟩
  intro n
  exact (Classical.choose_spec (live_child child children covers (run n).val (run n).property)).1

end FeasibleTree


section Tower
variable {S : Nat → Type u} (step : ∀ n, S n → S (n+1) → Prop)

def LayerEdge (a b : Sigma S) : Prop :=
  ∃ h : a.1 + 1 = b.1, step a.1 a.2 (h.symm ▸ b.2)

private theorem layer_aligned {a b : Sigma S} {n : Nat}
    (ha : a.1 = n) (hb : b.1 = n+1) (he : LayerEdge step a b) :
    step n (ha ▸ a.2) (hb ▸ b.2) := by
  cases a with | mk m x =>
    cases b with | mk k y =>
      change m = n at ha
      cases ha
      change k = n+1 at hb
      cases hb
      obtain ⟨h, hs⟩ := he
      exact hs

/-- Apply the branch theorem to dependent choices indexed by depth. -/
theorem coherent_family (children : Sigma S → List (Sigma S))
    (covers : ∀ a b, LayerEdge step a b → b ∈ children a) (root : S 0)
    (feasible : ∀ n, Reach (LayerEdge step) n ⟨0,root⟩) :
    ∃ family : (n : Nat) → S n, family 0 = root ∧ ∀ n, step n (family n) (family (n+1)) := by
  obtain ⟨branch, h0, he⟩ := coherent_branch (LayerEdge step) children covers ⟨0,root⟩ feasible
  have level (n : Nat) : (branch n).1 = n := by
    induction n with
    | zero => rw [h0]
    | succ n ih =>
      obtain ⟨h,_⟩ := he n
      exact h.symm.trans (congrArg (· + 1) ih)
  let family (n : Nat) : S n := level n ▸ (branch n).2
  refine ⟨family, ?_, fun n => layer_aligned step (level n) (level (n+1)) (he n)⟩
  have origin (a : Sigma S) (eq : a = ⟨0,root⟩) (l : a.1 = 0) : (l ▸ a.2) = root := by
    cases eq
    rfl
  exact origin (branch 0) h0 (level 0)
end Tower

section Iteration
variable {C : Nat → Type u} {D : Nat → Type v}
variable (p : ∀ n, C (n+1) → C n) (q : ∀ n, D (n+1) → D n)

def project {X : Nat → Type u} (π : ∀ n, X (n+1) → X n) (base : Nat) :
    (depth : Nat) → X (base+depth) → X base
  | 0, x => x
  | n+1, x => project π base n (π (base+n) x)

theorem all_depths (s : ∀ n, D n → C n)
    (adjacent : ∀ n b, p n (s (n+1) b) = s n (q n b))
    (base depth : Nat) (b : D (base+depth)) :
    project p base depth (s (base+depth) b) = s base (project q base depth b) := by
  induction depth with
  | zero => rfl
  | succ n ih =>
    simp only [project]
    change project p base n (p (base+n) (s ((base+n)+1) b)) = _
    rw [adjacent]
    exact ih (q (base+n) b)
end Iteration

section ActualSections
variable {C : Nat → Type u} {D : Nat → Type v}
  [∀ n, Carrier (C n)] [∀ n, Carrier (D n)]
variable (f : ∀ n, Observation (C n) (D n))
  (p : ∀ n, Observation (C (n+1)) (C n)) (q : ∀ n, Observation (D (n+1)) (D n))

abbrev ChoiceAt (n : Nat) := {s : Section (f n) // Additive (f n) s}

def sectionStep (n : Nat) (lo : ChoiceAt f n) (hi : ChoiceAt f (n+1)) : Prop :=
  Compatible (f (n+1)) (f n) (p n) (q n) hi.val lo.val

theorem coherent_additive_sections (children : Sigma (ChoiceAt f) → List (Sigma (ChoiceAt f)))
    (covers : ∀ a b, LayerEdge (sectionStep f p q) a b → b ∈ children a)
    (root : ChoiceAt f 0)
    (feasible : ∀ n, Reach (LayerEdge (sectionStep f p q)) n ⟨0,root⟩) :
    ∃ s : (n : Nat) → Section (f n),
      s 0 = root.val ∧ (∀ n, Additive (f n) (s n)) ∧
      ∀ base depth b, project (fun n => (p n).map) base depth ((s (base+depth)).lift b) =
        (s base).lift (project (fun n => (q n).map) base depth b) := by
  obtain ⟨fam, hroot, hstep⟩ := coherent_family (sectionStep f p q) children covers root feasible
  refine ⟨fun n => (fam n).val, congrArg Subtype.val hroot, fun n => (fam n).property, ?_⟩
  exact all_depths (fun n => (p n).map) (fun n => (q n).map)
    (fun n => (fam n).val.lift) hstep
end ActualSections

#print axioms compatible_additive_iff
#print axioms separate_sections_incompatible
#print axioms coherent_branch
#print axioms coherent_additive_sections
end SignalY.CompatibleNestedSections

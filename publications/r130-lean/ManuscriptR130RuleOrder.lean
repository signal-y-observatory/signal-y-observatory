import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.Find

/-! R130 §3.5.1: affine composition and termination for every permitted history. -/
namespace SignalY.ManuscriptR130RuleOrder

section Affine

variable {K V : Type*} [Semiring K] [AddCommGroup V] [Module K V]

def affine (M : V →ₗ[K] V) (t x : V) : V := M x + t

theorem affine_orders (M N : V →ₗ[K] V) (t u : V) :
    (∀ x, affine M t (affine N u x) = affine N u (affine M t x)) ↔
      M.comp N = N.comp M ∧ M u + t = N t + u := by
  constructor
  · intro h
    have h0 : M u + t = N t + u := by simpa [affine] using h 0
    refine ⟨?_,h0⟩
    apply LinearMap.ext
    intro x
    have hx := h x
    simp only [affine, map_add, add_assoc, h0, add_left_inj] at hx
    exact hx
  · rintro ⟨h,h0⟩ x
    have hx := LinearMap.congr_fun h x
    change M (N x) = N (M x) at hx
    simpa only [affine, map_add, add_assoc, h0, add_left_inj] using hx

theorem translations_commute (t u x : V) :
    affine (LinearMap.id : V →ₗ[K] V) t (affine (LinearMap.id : V →ₗ[K] V) u x) =
      affine (LinearMap.id : V →ₗ[K] V) u (affine (LinearMap.id : V →ₗ[K] V) t x) := by
  simp [affine, add_right_comm]

def lockLift (r : V) (f : V → V) (p : V × V) : V × V :=
  (f p.1, f p.1 + r)

theorem lift_preserves_r (r : V) (f : V → V) (p : V × V) :
    (lockLift r f p).2 - (lockLift r f p).1 = r := by
  simp [lockLift]

end Affine

theorem order_counterexample (r : ZMod 3) :
    let f : ZMod 3 → ZMod 3 := affine (LinearMap.id : ZMod 3 →ₗ[ZMod 3] ZMod 3) 1
    let g : ZMod 3 → ZMod 3 := affine ((2 : ZMod 3) • (LinearMap.id : ZMod 3 →ₗ[ZMod 3] ZMod 3)) 0
    let p : ZMod 3 × ZMod 3 := (0,r)
    (lockLift r f (lockLift r g p)).1 = 1 ∧
      (lockLift r g (lockLift r f p)).1 = 2 ∧
      lockLift r f (lockLift r g p) ≠ lockLift r g (lockLift r f p) ∧
      (lockLift r f (lockLift r g p)).2 - (lockLift r f (lockLift r g p)).1 = r ∧
      (lockLift r g (lockLift r f p)).2 - (lockLift r g (lockLift r f p)).1 = r := by
  refine ⟨by simp [affine, lockLift], by simp [affine, lockLift], ?_, lift_preserves_r _ _ _, lift_preserves_r _ _ _⟩
  intro h
  apply (by decide : (1 : ZMod 3) ≠ 2)
  simpa [affine, lockLift] using congrArg Prod.fst h

section Graph

variable {X : Type*} (E : X → X → Prop)

def Reach (a b : X) : Prop := Relation.ReflTransGen E a b

def CycleFrom (a : X) : Prop :=
  ∃ b, Reach E a b ∧ Relation.TransGen E b b

def InfiniteFrom (a : X) : Prop :=
  ∃ f : ℕ → X, f 0 = a ∧ ∀ j, E (f j) (f (j+1))

def Terminates (a : X) : Prop := ¬ InfiniteFrom E a

/-- If no infinite path starts here, the reverse-edge relation is accessible here. -/
private theorem terminates_acc {a : X} (h : Terminates E a) :
    Acc (fun b a => E a b) a := by
  classical
  by_contra bad
  let Bad := {x : X // ¬ Acc (fun b a => E a b) x}
  have hStep : ∀ b : Bad, ∃ c : Bad, E b.val c.val := by
    intro b
    by_contra hn
    apply b.property
    constructor
    intro c he
    by_contra hc
    exact hn ⟨⟨c,hc⟩,he⟩
  let next (b : Bad) : Bad := Classical.choose (hStep b)
  let path : ℕ → Bad := Nat.rec ⟨a,bad⟩ (fun _ b => next b)
  exact h ⟨fun j => (path j).val, rfl,
    fun j => Classical.choose_spec (hStep (path j))⟩

private theorem acc_at_reached {a b : X} (h : Reach E a b)
    (ha : Acc (fun y x => E x y) a) : Acc (fun y x => E x y) b := by
  induction h with
  | refl => exact ha
  | tail _ he ih => exact ih.inv he

private theorem no_cycle_at_acc {a : X} (ha : Acc (fun y x => E x y) a) :
    ¬ Relation.TransGen E a a := by
  have hg : Acc (Relation.TransGen (fun y x => E x y)) a := ha.transGen
  have noSelf : ∀ x : X, Acc (Relation.TransGen (fun y x => E x y)) x →
      ¬ Relation.TransGen (fun y x => E x y) x x := by
    intro x hx
    induction hx with
    | intro _ _ ih => exact fun h => ih _ h h
  have flip : ∀ {p q : X}, Relation.TransGen E p q →
      Relation.TransGen (fun y x => E x y) q p := by
    intro p q h
    induction h with
    | single he => exact .single he
    | tail _ he ih => exact ih.head he
  exact fun h => noSelf a hg (flip h)

theorem terminates_no_cycle {a : X} (h : Terminates E a) : ¬ CycleFrom E a := by
  rintro ⟨b,hb,hc⟩
  exact no_cycle_at_acc E (acc_at_reached E hb (terminates_acc E h)) hc

/-- Extract a nonempty walk from a witnessed interval of a trace. -/
private theorem segment (f : ℕ → X) {j : ℕ} (steps : ∀ k < j, E (f k) (f (k+1))) :
    ∀ i < j, Relation.TransGen E (f i) (f j) := by
  induction j with
  | zero => intro i hi; omega
  | succ j ih =>
    intro i hi
    by_cases he : i = j
    · subst i
      exact .single (steps j (by omega))
    · refine .tail (ih (fun k hk => steps k (by omega)) i (by omega)) (steps j (by omega))

private theorem prefix_reach (f : ℕ → X) {j : ℕ}
    (h : ∀ k < j, E (f k) (f (k+1))) : Reach E (f 0) (f j) := by
  by_cases hz : j = 0
  · subst j
    exact .refl
  · exact (segment E f h 0 (by omega)).to_reflTransGen

theorem infinite_has_cycle [Finite X] {a : X} (h : InfiniteFrom E a) : CycleFrom E a := by
  obtain ⟨f, h0, hs⟩ := h
  obtain ⟨i,j,hne,he⟩ := Finite.exists_ne_map_eq_of_infinite f
  have aux : ∀ i j, i < j → f i = f j → CycleFrom E a := by
    intro i j hi hEq
    have hp := prefix_reach E f (j := i) (fun k _ => hs k)
    have hc := segment E f (fun k (_ : k < j) => hs k) i hi
    exact ⟨f i,h0 ▸ hp,hEq ▸ hc⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact aux i j hlt he
  · exact aux j i hgt he.symm

theorem termination_iff [Finite X] (a : X) :
    Terminates E a ↔ ¬ CycleFrom E a :=
  ⟨terminates_no_cycle E, fun h hi => h (infinite_has_cycle E hi)⟩

theorem no_terminal {I : Type*} [Nonempty I] (rule : I → X → X) (a : X) :
    ∃ b, ∃ i, rule i a = b := by
  obtain ⟨i⟩ : Nonempty I := inferInstance
  exact ⟨rule i a,i,rfl⟩

theorem total_rule_never_terminates {I : Type*} [Nonempty I]
    (rule : I → X → X) (a : X) :
    InfiniteFrom (fun x y => ∃ i, rule i x = y) a := by
  classical
  let i : I := Classical.choice inferInstance
  exact ⟨Nat.rec a (fun _ x => rule i x), rfl, fun _ => ⟨i,rfl⟩⟩

def HasLength (a : X) (m : ℕ) : Prop :=
  ∃ f : ℕ → X, f 0 = a ∧ ∀ k < m, E (f k) (f (k+1))

theorem acyclic_length_bound [Fintype X] {a : X} (hc : ¬ CycleFrom E a)
    {m : ℕ} (hm : HasLength E a m) : m+1 ≤ Fintype.card X := by
  obtain ⟨f,h0,hs⟩ := hm
  have hj : Function.Injective (fun i : Fin (m+1) => f i.val) := by
    intro i j he
    apply Fin.ext
    have aux : ∀ p q, p < q → q ≤ m → f p = f q → False := by
      intro p q hp hq hEq
      have hr := prefix_reach E f (j := p) (fun k hk => hs k (by omega))
      have ht := segment E f (fun k (hk : k < q) => hs k (by omega)) p hp
      exact hc ⟨f p,h0 ▸ hr,hEq ▸ ht⟩
    have hi := i.isLt
    have hk := j.isLt
    by_contra hn
    rcases lt_or_gt_of_ne hn with hlt | hgt
    · exact aux i.val j.val hlt (by omega) he
    · exact aux j.val i.val hgt (by omega) he.symm
  simpa using Fintype.card_le_of_injective _ hj

noncomputable def maxPathLength [Fintype X] (a : X) : ℕ := by
  classical
  exact Nat.findGreatest (HasLength E a) (Fintype.card X)

theorem max_length_attained [Fintype X] (a : X) :
    HasLength E a (maxPathLength E a) := by
  classical
  unfold maxPathLength
  exact Nat.findGreatest_spec (m := 0) (Nat.zero_le _) ⟨fun _ => a,rfl,by simp⟩

theorem max_length_upper [Fintype X] {a : X} (hc : ¬ CycleFrom E a)
    {m : ℕ} (h : HasLength E a m) : m ≤ maxPathLength E a := by
  classical
  unfold maxPathLength
  exact Nat.le_findGreatest (by have := acyclic_length_bound E hc h; omega) h

theorem rank_decreases [Fintype X] {a b : X} (hc : ¬ CycleFrom E a)
    (hab : E a b) : maxPathLength E b < maxPathLength E a := by
  obtain ⟨f,h0,hs⟩ := max_length_attained E b
  let g : ℕ → X
    | 0 => a
    | j+1 => f j
  have he : HasLength E a (maxPathLength E b + 1) := by
    refine ⟨g,rfl,?_⟩
    intro j hj
    cases j with
    | zero => simpa [g,h0] using hab
    | succ j => exact hs j (by omega)
  exact max_length_upper E hc he

theorem rank_decreases_on_reachable [Fintype X] {s a b : X} (hc : ¬ CycleFrom E s)
    (ha : Reach E s a) (hab : E a b) : maxPathLength E b < maxPathLength E a := by
  apply rank_decreases E _ hab
  rintro ⟨y,hy,hyc⟩
  exact hc ⟨y,ha.trans hy,hyc⟩

theorem decreasing_rank_terminates {s : X} (rank : X → ℕ)
    (hRank : ∀ a b, Reach E s a → E a b → rank b < rank a) : Terminates E s := by
  rintro ⟨f,h0,hs⟩
  have hBound : ∀ j, rank (f j) + j ≤ rank s := by
    intro j
    induction j with
    | zero => simp [h0]
    | succ j ih =>
      have hr := prefix_reach E f (j := j) (fun k _ => hs k)
      have hDec := hRank (f j) (f (j+1)) (h0 ▸ hr) (hs j)
      omega
  have := hBound (rank s + 1)
  omega

end Graph

#print axioms affine_orders
#print axioms translations_commute
#print axioms lift_preserves_r
#print axioms order_counterexample
#print axioms termination_iff
#print axioms no_terminal
#print axioms total_rule_never_terminates
#print axioms acyclic_length_bound
#print axioms max_length_attained
#print axioms max_length_upper
#print axioms rank_decreases_on_reachable
#print axioms decreasing_rank_terminates

end SignalY.ManuscriptR130RuleOrder

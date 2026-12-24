import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Data.Int.Basic

/-! Exact discrete balls for constrained site graphs. Unlike the unconstrained
additive ball, vertices carry original membership at every intermediate step.
The finite cutoff is the number of genuine sites minus one, not a residue count. -/
namespace SignalY.PolytopeGraphBall
open SimpleGraph

variable {V W : Type*} (G : SimpleGraph V)

def Ball (a : V) (t : ℕ) : Set V :=
  {b | ∃ w : G.Walk a b, w.length ≤ t}

theorem ball_zero (a b : V) : b ∈ Ball G a 0 ↔ b = a := by
  constructor
  · rintro ⟨w,hw⟩
    cases w with
    | nil => rfl
    | cons h w => simp at hw
  · rintro rfl
    exact ⟨Walk.nil, by simp⟩

theorem ball_succ (a b : V) (t : ℕ) :
    b ∈ Ball G a (t+1) ↔ b = a ∨ ∃ c, G.Adj a c ∧ b ∈ Ball G c t := by
  constructor
  · rintro ⟨w,hw⟩
    cases w with
    | nil => exact Or.inl rfl
    | cons h w => exact Or.inr ⟨_,h,w,by simpa using hw⟩
  · rintro (rfl | ⟨c,h,w,hw⟩)
    · exact ⟨Walk.nil, by simp⟩
    · exact ⟨Walk.cons h w, by simpa using hw⟩

theorem ball_monotone (a : V) {t u : ℕ} (h : t ≤ u) :
    Ball G a t ⊆ Ball G a u := by
  rintro b ⟨w,hw⟩
  exact ⟨w,hw.trans h⟩

theorem reachable_iff_ball (a b : V) :
    G.Reachable a b ↔ ∃ t, b ∈ Ball G a t := by
  constructor
  · rintro ⟨w⟩
    exact ⟨w.length,w,le_rfl⟩
  · rintro ⟨_,w,_⟩
    exact ⟨w⟩

theorem exact_finite_ball [Fintype V] (a b : V) :
    G.Reachable a b ↔ b ∈ Ball G a (Fintype.card V - 1) := by
  constructor
  · intro hr
    obtain ⟨w,hw⟩ := hr.exists_isPath
    exact ⟨w,by have h := hw.length_lt; omega⟩
  · rintro ⟨w,_⟩
    exact ⟨w⟩

theorem finite_preconnected [Fintype V] :
    G.Preconnected ↔ ∀ a b, b ∈ Ball G a (Fintype.card V - 1) := by
  exact forall_congr' fun a => forall_congr' fun b => exact_finite_ball G a b

theorem one_anchor_test [Fintype V] (a : V) :
    G.Preconnected ↔ Ball G a (Fintype.card V - 1) = Set.univ := by
  constructor
  · intro h
    apply Set.eq_univ_of_forall
    intro b
    exact (exact_finite_ball G a b).mp (h a b)
  · intro h p q
    have hp : G.Reachable a p := (exact_finite_ball G a p).mpr (h ▸ Set.mem_univ p)
    have hq : G.Reachable a q := (exact_finite_ball G a q).mpr (h ▸ Set.mem_univ q)
    exact hp.symm.trans hq

theorem stabilized [Fintype V] (a : V) {t : ℕ} (ht : Fintype.card V - 1 ≤ t) :
    Ball G a t = Ball G a (Fintype.card V - 1) := by
  ext b
  constructor
  · rintro ⟨w,hw⟩
    exact (exact_finite_ball G a b).mp ⟨w⟩
  · intro hb
    exact ball_monotone G a ht hb

theorem iso_ball (H : SimpleGraph W) (e : G ≃g H) (a b : V) (t : ℕ) :
    b ∈ Ball G a t ↔ e b ∈ Ball H (e a) t := by
  constructor
  · rintro ⟨w,hw⟩
    exact ⟨w.map e.toHom,by simpa using hw⟩
  · rintro ⟨w,hw⟩
    have h : e.symm (e b) ∈ Ball G (e.symm (e a)) t :=
      ⟨w.map e.symm.toHom, by simpa using hw⟩
    simpa using h

-- Transport a finite cutoff Boolean through an exact graph isomorphism.
theorem cutoff_ball [Fintype V] [Decidable G.Preconnected]
    (H : SimpleGraph W) (e : G ≃g H) :
    decide G.Preconnected = true ↔
      ∀ a b : W, b ∈ Ball H a (Fintype.card V - 1) := by
  rw [decide_eq_true_eq, finite_preconnected]
  constructor
  · intro h a b
    obtain ⟨a',rfl⟩ := e.surjective a
    obtain ⟨b',rfl⟩ := e.surjective b
    exact (iso_ball G H e a' b' _).mp (h a' b')
  · intro h a b
    exact (iso_ball G H e a b _).mpr (h (e a) (e b))

section Sites
variable {A : Type*} [AddCommGroup A] {X : Set A} (H : SimpleGraph X)

-- The existing additive displacement lock is retained at every original vertex.
theorem path_original_membership {a b : X} (w : H.Walk a b) (r : A) :
    ∀ z ∈ w.support, z.val ∈ X ∧ (z.val + r) - z.val = r := by
  intro z _
  exact ⟨z.property,by simp⟩

theorem exact_bounded_witness (a b : X) (t : ℕ) (r : A)
    (hf : b ∈ Ball H a t) :
    ∃ w : H.Walk a b, w.length ≤ t ∧
      ∀ z ∈ w.support, z.val ∈ X ∧ (z.val+r)-z.val=r := by
  obtain ⟨w,hw⟩ := hf
  exact ⟨w,hw,path_original_membership H w r⟩
end Sites

section Integer
def unitStep {n : ℕ} (p q : Fin n → ℤ) : Prop :=
  ∃ i, (p i+1=q i ∨ q i+1=p i) ∧ ∀ j, j ≠ i → p j=q j

theorem unit_displacement {n : ℕ} {p q : Fin n → ℤ} :
    unitStep p q ↔ ∃ i : Fin n, ∃ s : ℤ, (s=1 ∨ s=-1) ∧
      q-p=Pi.single i s := by
  classical
  constructor
  · rintro ⟨i,h,rest⟩
    rcases h with h|h
    · refine ⟨i,1,Or.inl rfl,?_⟩
      funext j
      by_cases e : j=i
      · subst j; simp; omega
      · simp [Pi.single_eq_of_ne e, rest j e]
    · refine ⟨i,-1,Or.inr rfl,?_⟩
      funext j
      by_cases e : j=i
      · subst j; simp; omega
      · simp [Pi.single_eq_of_ne e, rest j e]
  · rintro ⟨i,s,hs,he⟩
    refine ⟨i,?_,?_⟩
    · have hi := congrFun he i
      simp at hi
      rcases hs with rfl|rfl <;> omega
    · intro j hj
      have h := congrFun he j
      simp [Pi.single_eq_of_ne hj] at h
      omega
end Integer

#print axioms ball_zero
#print axioms ball_succ
#print axioms ball_monotone
#print axioms reachable_iff_ball
#print axioms exact_finite_ball
#print axioms finite_preconnected
#print axioms one_anchor_test
#print axioms stabilized
#print axioms iso_ball
#print axioms cutoff_ball
#print axioms path_original_membership
#print axioms exact_bounded_witness
#print axioms unit_displacement
end SignalY.PolytopeGraphBall

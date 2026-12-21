import Mathlib.Analysis.Convex.Hull
import Mathlib.Data.Real.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Data.Finset.Card

namespace MinimalPolygonCover

def Covers {X I : Type*} (target : Set X) (piece : I → Set X) : Prop :=
  ∀ x ∈ target, ∃ i, x ∈ piece i

def Nonremovable {X I : Type*} (target : Set X) (piece : I → Set X) : Prop :=
  ∀ i, ¬ ∀ x ∈ target, ∃ j, j ≠ i ∧ x ∈ piece j

def PrivatePoint {X I : Type*} (target : Set X) (piece : I → Set X) (i : I)
    (x : X) : Prop :=
  x ∈ target ∧ x ∈ piece i ∧ ∀ j, j ≠ i → x ∉ piece j

abbrev Point := ℝ × ℝ

def square : Set Point := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1

/-- A closed, nondegenerate convex polygon in the real affine plane. -/
def IsPolygon (P : Set Point) : Prop :=
  (∃ vertices : Finset Point, P = convexHull ℝ (↑vertices : Set Point)) ∧
    IsClosed P ∧ (interior P).Nonempty

def affineLine (a b c : ℝ) : Set Point := {p | a * p.1 + b * p.2 = c}

noncomputable def lineHits {X I : Type*} [Fintype I]
    (piece : I → Set X) (line : Set X) : Finset I := by
  classical
  exact Finset.univ.filter (fun i => ∃ x ∈ line, x ∈ piece i)

def LineBudget {I : Type*} [Fintype I] (piece : I → Set Point) (k : ℕ) : Prop :=
  ∀ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) → (lineHits piece (affineLine a b c)).card ≤ k

def ValidCover {n : ℕ} (piece : Fin n → Set Point) (k : ℕ) : Prop :=
  (∀ i, IsPolygon (piece i)) ∧ Covers square piece ∧ Nonremovable square piece ∧
    LineBudget piece k

/-- The full planar question, as a proposition, not a claimed theorem. -/
def UniformBound : Prop :=
  ∀ k : ℕ, ∃ M : ℕ, ∀ (n : ℕ) (piece : Fin n → Set Point),
    ValidCover piece k → n ≤ M

/-- The fixed-budget counterexample route, with the same cover conditions. -/
def ArbitrarilyLargeAtFixedBudget : Prop :=
  ∃ k : ℕ, ∀ M : ℕ, ∃ (n : ℕ) (piece : Fin n → Set Point),
    ValidCover piece k ∧ M < n

theorem not_uniformBound_iff : ¬ UniformBound ↔ ArbitrarilyLargeAtFixedBudget := by
  classical
  simp only [UniformBound, ArbitrarilyLargeAtFixedBudget, not_forall, not_exists,
    exists_prop, Nat.not_le]

theorem nonremovable_iff_private {X I : Type*} {target : Set X} {piece : I → Set X}
    (hcover : Covers target piece) :
    Nonremovable target piece ↔ ∀ i, ∃ x, PrivatePoint target piece i x := by
  classical
  constructor
  · intro h i
    by_contra hn
    apply h i
    intro x hx
    obtain ⟨j, hj⟩ := hcover x hx
    by_cases hji : j = i
    · subst j
      by_contra hother
      exact hn ⟨x, hx, hj, fun j hne hjx => hother ⟨j, hne, hjx⟩⟩
    · exact ⟨j, hji, hj⟩
  · intro h i hremove
    obtain ⟨x, hx, _, honly⟩ := h i
    obtain ⟨j, hne, hjx⟩ := hremove x hx
    exact honly j hne hjx

theorem private_points_injective {X I : Type*} {target : Set X} {piece : I → Set X}
    {w : I → X} (hw : ∀ i, PrivatePoint target piece i (w i)) :
    Function.Injective w := by
  intro i j hij
  by_contra hne
  apply (hw i).2.2 j (Ne.symm hne)
  rw [hij]
  exact (hw j).2.1

noncomputable def privateHits {X I : Type*} [Fintype I]
    (w : I → X) (line : Set X) : Finset I := by
  classical
  exact Finset.univ.filter (fun i => w i ∈ line)

theorem private_hits_le {X I : Type*} [Fintype I] {target : Set X} {piece : I → Set X}
    {w : I → X} (hw : ∀ i, PrivatePoint target piece i (w i)) (line : Set X) :
    (privateHits w line).card ≤ (lineHits piece line).card := by
  classical
  apply Finset.card_le_card
  intro i hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, w i,
    (Finset.mem_filter.mp hi).2, (hw i).2.1⟩

theorem validCover_private_witness {n k : ℕ} {piece : Fin n → Set Point}
    (h : ValidCover piece k) :
    ∃ w : Fin n → Point, (∀ i, PrivatePoint square piece i (w i)) ∧
      Function.Injective w ∧
      ∀ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) → (privateHits w (affineLine a b c)).card ≤ k := by
  classical
  let w := fun i => Classical.choose ((nonremovable_iff_private h.2.1).mp h.2.2.1 i)
  have hw i : PrivatePoint square piece i (w i) :=
    Classical.choose_spec ((nonremovable_iff_private h.2.1).mp h.2.2.1 i)
  exact ⟨w, hw, private_points_injective hw, fun a b c hnonzero =>
    (private_hits_le hw _).trans (h.2.2.2 a b c hnonzero)⟩

noncomputable def horizontalBoundary {I : Type*} [Fintype I]
    (w : I → Point) : Finset I := by
  classical
  exact privateHits w (affineLine 0 1 0) ∪ privateHits w (affineLine 0 1 1)

/-- The two horizontal boundary lines account for at most 2k private witnesses. -/
theorem horizontal_boundary_le {I : Type*} [Fintype I] {piece : I → Set Point}
    {w : I → Point} {k : ℕ} (hw : ∀ i, PrivatePoint square piece i (w i))
    (h : LineBudget piece k) : (horizontalBoundary w).card ≤ 2 * k := by
  classical
  have h0 : (privateHits w (affineLine 0 1 0)).card ≤ k :=
    (private_hits_le hw _).trans (h 0 1 0 (Or.inr one_ne_zero))
  have h1 : (privateHits w (affineLine 0 1 1)).card ≤ k :=
    (private_hits_le hw _).trans (h 0 1 1 (Or.inr one_ne_zero))
  have hb := Finset.card_union_le (privateHits w (affineLine 0 1 0))
    (privateHits w (affineLine 0 1 1))
  unfold horizontalBoundary
  omega

#print axioms not_uniformBound_iff
#print axioms nonremovable_iff_private
#print axioms validCover_private_witness
#print axioms horizontal_boundary_le

end MinimalPolygonCover

import PolytopeGraphBall
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! One-coordinate jumps in a polytope refine into exact unit walks.
The original feasible sites are retained throughout; connectivity, not the
number of jumps, is preserved. -/
namespace SignalY.PolytopeCoordinatePaths

open SimpleGraph
open SignalY.PolytopeGraphBall (unitStep)
open scoped BigOperators

abbrev Point (n : ℕ) := Fin n → ℤ

def rowValue {n : ℕ} (c : Fin n → ℚ) (p : Point n) : ℚ :=
  ∑ j, c j * (p j : ℚ)

def feasible {ι : Type*} {n : ℕ} (c : ι → Fin n → ℚ) (b : ι → ℚ) :
    Set (Point n) := {p | ∀ j, rowValue (c j) p ≤ b j}

def AxisClosed {n : ℕ} (P : Set (Point n)) : Prop :=
  ∀ (p : Point n) (i : Fin n) (u v k : ℤ),
    Function.update p i u ∈ P → Function.update p i v ∈ P →
    u ≤ k → k ≤ v → Function.update p i k ∈ P

theorem row_update {n : ℕ} (c : Fin n → ℚ) (p : Point n) (i : Fin n) (k : ℤ) :
    rowValue c (Function.update p i k) = rowValue c p + c i * ((k : ℚ) - p i) := by
  have h : rowValue c (Function.update p i k) - rowValue c p =
      c i * ((k : ℚ) - p i) := by
    unfold rowValue
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
    · simp [Function.update_self]
      ring
    · intro j _ hj
      simp [Function.update_of_ne hj]
    · simp
  linarith

theorem row_between {n : ℕ} (c : Fin n → ℚ) (b : ℚ)
    (p : Point n) (i : Fin n) (u v k : ℤ)
    (hu : rowValue c (Function.update p i u) ≤ b)
    (hv : rowValue c (Function.update p i v) ≤ b)
    (huk : u ≤ k) (hkv : k ≤ v) :
    rowValue c (Function.update p i k) ≤ b := by
  rw [row_update] at hu hv ⊢
  have h1 : (u : ℚ) ≤ k := by exact_mod_cast huk
  have h2 : (k : ℚ) ≤ v := by exact_mod_cast hkv
  rcases le_total 0 (c i) with hp|hn
  · have w := mul_le_mul_of_nonneg_left (sub_le_sub_right h2 (p i : ℚ)) hp
    linarith
  · have w := mul_le_mul_of_nonpos_left (sub_le_sub_right h1 (p i : ℚ)) hn
    linarith

theorem feasible_axisClosed {ι : Type*} {n : ℕ} (c : ι → Fin n → ℚ) (b : ι → ℚ) :
    AxisClosed (feasible c b) := by
  intro p i u v k hu hv huk hkv j
  exact row_between (c j) (b j) p i u v k (hu j) (hv j) huk hkv

def unitGraph {n : ℕ} (P : Set (Point n)) : SimpleGraph P where
  Adj p q := unitStep p.val q.val
  symm := by
    constructor
    rintro a b ⟨i,h,rest⟩
    exact ⟨i,h.symm,fun j hj => (rest j hj).symm⟩
  loopless := by
    constructor
    intro a
    rintro ⟨i,h,_⟩
    rcases h with h|h <;> omega

def jumpGraph {n : ℕ} (P : Set (Point n)) : SimpleGraph P where
  Adj p q := p ≠ q ∧ ∃ i : Fin n, ∀ j, j ≠ i → p.val j = q.val j
  symm := by
    constructor
    rintro a b ⟨h,i,rest⟩
    exact ⟨Ne.symm h,i,fun j hj => (rest j hj).symm⟩
  loopless := ⟨fun a h => h.1 rfl⟩

theorem chain_walk {V : Type*} (G : SimpleGraph V) (f : ℕ → V) (d : ℕ)
    (h : ∀ k < d, G.Adj (f k) (f (k+1))) :
    ∃ w : G.Walk (f 0) (f d), w.length = d := by
  induction d with
  | zero => exact ⟨Walk.nil,rfl⟩
  | succ d ih =>
    obtain ⟨w,hw⟩ := ih (fun k hk => h k (by omega))
    refine ⟨w.append (Walk.cons (h d (by omega)) Walk.nil),?_⟩
    simp [hw]

theorem update_endpoints {n : ℕ} (p q : Point n) (i : Fin n)
    (h : ∀ j, j ≠ i → p j = q j) :
    Function.update p i (p i) = p ∧ Function.update p i (q i) = q := by
  constructor
  · simp
  · funext j
    by_cases e : j=i
    · subst j; simp
    · simp [Function.update_of_ne e,h j e]

theorem ascending_unit_walk {n : ℕ} {P : Set (Point n)}
    (hc : AxisClosed P) (a b : P) (i : Fin n)
    (h : ∀ j, j ≠ i → a.val j = b.val j)
    (hle : a.val i ≤ b.val i) :
    ∃ w : (unitGraph P).Walk a b, w.length = (b.val i - a.val i).natAbs := by
  classical
  let d := (b.val i - a.val i).natAbs
  have hd : (d : ℤ) = b.val i - a.val i := by
    exact Int.natAbs_of_nonneg (sub_nonneg.mpr hle)
  have he := update_endpoints a.val b.val i h
  let f : ℕ → P := fun k =>
    ⟨Function.update a.val i (a.val i + (min k d : ℕ)),
      hc a.val i (a.val i) (b.val i) (a.val i + (min k d : ℕ))
        (by rw [he.1]; exact a.property) (by rw [he.2]; exact b.property)
        (by omega) (by have hm := min_le_right k d; omega)⟩
  have hfa : f 0 = a := by
    apply Subtype.ext
    simp [f]
  have hfb : f d = b := by
    apply Subtype.ext
    have hval : a.val i + (d : ℤ) = b.val i := by omega
    simpa [f, hval] using he.2
  have hs : ∀ k < d, (unitGraph P).Adj (f k) (f (k+1)) := by
    intro k hk
    change unitStep (f k).val (f (k+1)).val
    refine ⟨i,Or.inl ?_,?_⟩
    · have hk' : k+1 ≤ d := by omega
      simp [f,Nat.min_eq_left hk.le,Nat.min_eq_left hk']
      omega
    · intro j hj
      simp [f,Function.update_of_ne hj]
  have hw := chain_walk (unitGraph P) f d hs
  rw [hfa,hfb] at hw
  exact hw

theorem axis_unit_walk {n : ℕ} {P : Set (Point n)}
    (hc : AxisClosed P) (a b : P) (i : Fin n)
    (h : ∀ j, j ≠ i → a.val j = b.val j) :
    ∃ w : (unitGraph P).Walk a b, w.length = (b.val i - a.val i).natAbs := by
  rcases le_total (a.val i) (b.val i) with hle|hle
  · exact ascending_unit_walk hc a b i h hle
  · obtain ⟨w,hw⟩ := ascending_unit_walk hc b a i (fun j hj => (h j hj).symm) hle
    refine ⟨w.reverse,?_⟩
    rw [Walk.length_reverse,hw,show a.val i - b.val i = -(b.val i - a.val i) by omega,
      Int.natAbs_neg]

theorem unit_is_jump {n : ℕ} {P : Set (Point n)} {a b : P}
    (h : (unitGraph P).Adj a b) : (jumpGraph P).Adj a b := by
  obtain ⟨i,hi,rest⟩ := h
  refine ⟨?_,i,rest⟩
  intro e
  subst b
  rcases hi with hi|hi <;> omega

theorem jump_is_unit_reachable {n : ℕ} {P : Set (Point n)}
    (hc : AxisClosed P) {a b : P} (h : (jumpGraph P).Adj a b) :
    (unitGraph P).Reachable a b := by
  obtain ⟨_,i,he⟩ := h
  obtain ⟨w,_⟩ := axis_unit_walk hc a b i he
  exact ⟨w⟩

theorem reachability_iff {n : ℕ} {P : Set (Point n)}
    (hc : AxisClosed P) (a b : P) :
    (jumpGraph P).Reachable a b ↔ (unitGraph P).Reachable a b := by
  constructor
  · rintro ⟨w⟩
    induction w with
    | nil => exact ⟨Walk.nil⟩
    | cons h w ih => exact (jump_is_unit_reachable hc h).trans ih
  · rintro ⟨w⟩
    induction w with
    | nil => exact ⟨Walk.nil⟩
    | cons h w ih => exact (unit_is_jump h).reachable.trans ih

theorem preconnected_iff {n : ℕ} {P : Set (Point n)} (hc : AxisClosed P) :
    (jumpGraph P).Preconnected ↔ (unitGraph P).Preconnected := by
  exact forall_congr' fun a => forall_congr' fun b => reachability_iff hc a b

theorem polytope_connectivity {ι : Type*} {n : ℕ} (c : ι → Fin n → ℚ) (b : ι → ℚ) :
    (jumpGraph (feasible c b)).Preconnected ↔ (unitGraph (feasible c b)).Preconnected :=
  preconnected_iff (feasible_axisClosed c b)

#print axioms row_update
#print axioms row_between
#print axioms feasible_axisClosed
#print axioms chain_walk
#print axioms update_endpoints
#print axioms ascending_unit_walk
#print axioms axis_unit_walk
#print axioms unit_is_jump
#print axioms jump_is_unit_reachable
#print axioms reachability_iff
#print axioms preconnected_iff
#print axioms polytope_connectivity

end SignalY.PolytopeCoordinatePaths

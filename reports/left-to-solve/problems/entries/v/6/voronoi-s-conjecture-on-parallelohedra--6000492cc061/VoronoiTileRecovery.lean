import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! From local facet bisectors to the complete lattice inequalities. Actual crossing
paths with original centers and oriented facets are retained as geometric witnesses.
The boundary limit is proved algebraically by contracting to the center. -/
namespace SignalY.Voronoi.TileRecovery

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
abbrev Form (V : Type*) [AddCommGroup V] [Module ℝ V] := V →ₗ[ℝ] V →ₗ[ℝ] ℝ
variable (Q : Form V)

def score (x a : V) : ℝ := Q (x-a) (x-a)
def side (x a b : V) : ℝ := 2 * Q (x-a) (b-a) - Q (b-a) (b-a)
def segment (x y : V) (t : ℝ) : V := x + t • (y-x)

theorem score_difference (hQ : ∀ x y, Q x y = Q y x) (x a b : V) :
    score Q x a - score Q x b = side Q x a b := by
  unfold score side
  have h : x-b = (x-a)-(b-a) := by abel
  rw [h]
  generalize x-a = X
  generalize b-a = D
  simp only [map_sub, LinearMap.sub_apply]
  rw [hQ D X]
  ring

theorem side_iff_score (hQ : ∀ x y, Q x y = Q y x) (x a b : V) :
    side Q x a b ≤ 0 ↔ score Q x a ≤ score Q x b := by
  rw [← score_difference Q hQ]
  exact sub_nonpos

theorem scaled_side (hQ : ∀ x y, Q x y = Q y x)
    (p : V →ₗ[ℝ] ℝ) (s : ℝ) (a b x : V)
    (hm : ∀ z, Q (b-a) z = s * p z) :
    side Q x a b = s * (2 * p (x-a) - p (b-a)) := by
  unfold side
  rw [hQ (x-a) (b-a), hm, hm]
  ring

theorem facet_test (hQ : ∀ x y, Q x y = Q y x)
    (p : V →ₗ[ℝ] ℝ) (s : ℝ) (hs : 0 < s) (a b x : V)
    (hm : ∀ z, Q (b-a) z = s * p z) :
    score Q x a ≤ score Q x b ↔ 2 * p (x-a) ≤ p (b-a) := by
  rw [← side_iff_score Q hQ, scaled_side Q hQ p s a b x hm]
  constructor
  · intro hh
    by_contra! hn
    have hb := mul_pos hs (sub_pos.mpr hn)
    linarith
  · intro hh
    exact mul_nonpos_of_nonneg_of_nonpos hs.le (sub_nonpos.mpr hh)

theorem affine_side (a b x y : V) (t : ℝ) :
    side Q (segment x y t) a b = side Q x a b + t * (2 * Q (y-x) (b-a)) := by
  unfold side segment
  have e : x + t • (y-x) - a = (x-a) + t • (y-x) := by abel
  rw [e]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  ring

theorem earlier_side (c k t u : ℝ) (ht : 0 ≤ t) (htu : t < u)
    (he : c+t*k=0) (hu : 0 ≤ c+u*k) : c ≤ 0 := by
  have hmul : 0 ≤ (u-t)*k := by
    rw [sub_mul]
    linarith
  have hk : 0 ≤ k := by
    by_contra! hn
    have bad := mul_neg_of_pos_of_neg (sub_pos.mpr htu) hn
    linarith
  linarith [mul_nonneg ht hk]

-- At t the segment is on the common bisector; at u>t it is on the later side.
-- N records actual allowed oriented neighboring displacements.
def Crossing (N : Set V) (x y a b : V) : Prop :=
  b-a ∈ N ∧ ∃ t u : ℝ, 0 ≤ t ∧ t < u ∧ u ≤ 1 ∧
    side Q (segment x y t) a b = 0 ∧ 0 ≤ side Q (segment x y u) a b

theorem normal_crossing (hQ : ∀ x y, Q x y = Q y x)
    {N : Set V} {x y a b : V} (hn : b-a ∈ N)
    (p : V →ₗ[ℝ] ℝ) (s : ℝ) (hs : 0 < s)
    (hm : ∀ z, Q (b-a) z = s * p z)
    {t u : ℝ} (ht : 0 ≤ t) (htu : t < u) (hu : u ≤ 1)
    (he : 2 * p (segment x y t-a) = p (b-a))
    (hp : p (b-a) ≤ 2 * p (segment x y u-a)) :
    Crossing Q N x y a b := by
  refine ⟨hn,t,u,ht,htu,hu,?_,?_⟩
  · rw [scaled_side Q hQ p s a b _ hm, he, sub_self, mul_zero]
  · rw [scaled_side Q hQ p s a b _ hm]
    exact mul_nonneg hs.le (sub_nonneg.mpr hp)

theorem crossing_comparison (hQ : ∀ x y, Q x y = Q y x)
    {N : Set V} {x y a b : V} (h : Crossing Q N x y a b) :
    score Q x a ≤ score Q x b := by
  obtain ⟨_,t,u,ht,htu,_,he,hu⟩ := h
  rw [affine_side Q] at he hu
  exact (side_iff_score Q hQ _ _ _).mp (earlier_side _ _ _ _ ht htu he hu)

-- The exact center-to-center walk is retained, not replaced by an endpoint count.
inductive Walk (N : Set V) (x y : V) : V → V → Prop where
  | stay (a) : Walk N x y a a
  | step {a b c} : Walk N x y a b → Crossing Q N x y b c → Walk N x y a c

theorem walk_comparison (hQ : ∀ x y, Q x y = Q y x)
    {N : Set V} {x y a b : V} (w : Walk Q N x y a b) :
    score Q x a ≤ score Q x b := by
  induction w with
  | stay => exact le_rfl
  | step _ h ih => exact ih.trans (crossing_comparison Q hQ h)

def localClosed (N : Set V) (x : V) : Prop :=
  ∀ v ∈ N, 2 * Q x v ≤ Q v v

def localStrict (N : Set V) (x : V) : Prop :=
  ∀ v ∈ N, v ≠ 0 → 2 * Q x v < Q v v

def metricCell (L : Set V) (x : V) : Prop :=
  ∀ v ∈ L, score Q x 0 ≤ score Q x v

theorem origin_halfspace (hQ : ∀ x y, Q x y = Q y x) (x v : V) :
    score Q x 0 ≤ score Q x v ↔ 2 * Q x v ≤ Q v v := by
  rw [← side_iff_score Q hQ]
  simp only [side, sub_zero, sub_nonpos]

theorem strict_recovery (hQ : ∀ x y, Q x y = Q y x) {N L : Set V}
    (hp : ∀ x, localStrict Q N x → ∀ v ∈ L, ∃ y, Walk Q N x y 0 v)
    {x : V} (hx : localStrict Q N x) : metricCell Q L x := by
  intro v hv
  obtain ⟨y,w⟩ := hp x hx v hv
  exact walk_comparison Q hQ w

theorem contract_strict (hpos : ∀ v : V, v ≠ 0 → 0 < Q v v)
    {N : Set V} {x : V} (hx : localClosed Q N x) {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) :
    localStrict Q N (r • x) := by
  intro v hv hn
  have h : 2 * Q (r • x) v = r * (2 * Q x v) := by
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    ring
  rw [h]
  calc
    _ ≤ r * Q v v := mul_le_mul_of_nonneg_left (hx v hv) hr
    _ < Q v v := by simpa using mul_lt_mul_of_pos_right hr' (hpos v hn)

-- Algebraic closure of halfspaces: all contracted readings imply the endpoint reading.
theorem close_scalar (a b : ℝ) (hb : 0 ≤ b)
    (h : ∀ r : ℝ, 0 ≤ r → r < 1 → r*a ≤ b) : a ≤ b := by
  by_contra! bad
  have ha : 0 < a := lt_of_le_of_lt hb bad
  let r := (b+a)/(2*a)
  have hr : 0 ≤ r := div_nonneg (add_nonneg hb ha.le) (by positivity)
  have hr' : r < 1 := (div_lt_one (by positivity : 0 < 2*a)).2 (by linarith)
  have hh := h r hr hr'
  have he : r*a = (b+a)/2 := by
    dsimp [r]
    field_simp [ne_of_gt ha]
  rw [he] at hh
  linarith

theorem boundary_recovery (hQ : ∀ x y, Q x y = Q y x)
    (hpos : ∀ v : V, v ≠ 0 → 0 < Q v v) {N L : Set V}
    (hp : ∀ x, localStrict Q N x → ∀ v ∈ L, ∃ y, Walk Q N x y 0 v)
    {x : V} (hx : localClosed Q N x) : metricCell Q L x := by
  intro v hv
  apply (origin_halfspace Q hQ x v).2
  by_cases hz : v = 0
  · simp [hz]
  apply close_scalar _ _ (hpos v hz).le
  intro r hr hr'
  have h := strict_recovery Q hQ hp (contract_strict Q hpos hx hr hr') v hv
  have e := (origin_halfspace Q hQ (r • x) v).1 h
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at e
  have ee : r * (2 * Q x v) = 2 * (r * Q x v) := by ring
  rw [ee]
  exact e

theorem exact_tile (hQ : ∀ x y, Q x y = Q y x)
    (hpos : ∀ v : V, v ≠ 0 → 0 < Q v v) {N L : Set V} (hsub : N ⊆ L)
    (hp : ∀ x, localStrict Q N x → ∀ v ∈ L, ∃ y, Walk Q N x y 0 v) :
    {x | localClosed Q N x} = {x | metricCell Q L x} := by
  ext x
  constructor
  · exact boundary_recovery Q hQ hpos hp
  · intro hx v hv
    exact (origin_halfspace Q hQ x v).1 (hx v (hsub hv))

#print axioms score_difference
#print axioms side_iff_score
#print axioms scaled_side
#print axioms facet_test
#print axioms affine_side
#print axioms earlier_side
#print axioms normal_crossing
#print axioms crossing_comparison
#print axioms walk_comparison
#print axioms origin_halfspace
#print axioms strict_recovery
#print axioms contract_strict
#print axioms close_scalar
#print axioms boundary_recovery
#print axioms exact_tile

end SignalY.Voronoi.TileRecovery

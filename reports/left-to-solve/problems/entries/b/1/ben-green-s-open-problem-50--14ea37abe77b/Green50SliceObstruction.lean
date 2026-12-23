import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Pi
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! An information set for the original affine slice, rather than
a coordinate slice assumed in advance. Its projection bounds the
number of low-weight points in any translated affine flat. -/
namespace Green50SliceObstruction
open scoped Classical
open Finset Module
local notation "K" => ZMod 2
local instance : Fact (Nat.Prime 2) := ⟨by decide⟩
variable {m n : ℕ}
local notation "Y" => Fin m → K
local notation "X" => Fin n → K

def weight (x : X) : ℕ := (Finset.univ.filter (fun i => x i ≠ 0)).card
def ball (r : ℕ) : Finset X := Finset.univ.filter (fun x => weight x ≤ r)

/-- An injective coordinate map admits a set of exactly m ambient
coordinates which still determines every local address. -/
theorem information_set (e : Y →ₗ[K] X) (he : Function.Injective e) :
    ∃ j : Fin m → Fin n, Function.Injective j ∧
      Function.Injective (fun x : Y => fun i => e x (j i)) := by
  classical
  let row : Fin n → Module.Dual K Y := fun i => (LinearMap.proj i).comp e
  let d := finrank K (Submodule.span K (Set.range row))
  obtain ⟨f,hf,hs,hli⟩ := Submodule.exists_fun_fin_finrank_span_eq K (Set.range row)
  choose j hj using hf
  have hjinj : Function.Injective j := by
    intro a b hab
    apply hli.injective
    rw [← hj a, ← hj b, hab]
  have hdet : Function.Injective (fun x : Y => fun i : Fin d => e x (j i)) := by
    intro x y hxy
    have hr : ∀ i, f i x = f i y := by
      intro i
      rw [← hj i]
      exact congrFun hxy i
    have hh (g : Module.Dual K Y) (hg : g ∈ Submodule.span K (Set.range f)) : g x = g y := by
      induction hg using Submodule.span_induction with
      | mem g hg =>
        obtain ⟨i,rfl⟩ := hg
        exact hr i
      | zero => rfl
      | add g h hg hh hg' hh' => simp only [LinearMap.add_apply,hg',hh']
      | smul a g hg hg' => simp only [LinearMap.smul_apply,hg']
    apply he
    funext i
    exact hh (row i) (by rw [hs]; exact Submodule.subset_span ⟨i,rfl⟩)
  have hdle : d ≤ m := by
    have h := hli.fintype_card_le_finrank
    simpa [d,Module.finrank_fin_fun] using h
  have hmle : m ≤ d := by
    have h := Fintype.card_le_of_injective _ hdet
    simp only [Fintype.card_fun,Fintype.card_fin,ZMod.card] at h
    by_contra! hb
    have hlt : 2^d < 2^m := Nat.pow_lt_pow_right (by decide) hb
    omega
  have hdm : d=m := le_antisymm hdle hmle
  let j' : Fin m → Fin n := fun i => j (Fin.cast hdm.symm i)
  refine ⟨j',?_,?_⟩
  · intro a b hab
    apply Fin.ext
    exact congrArg (fun i : Fin d => i.val) (hjinj hab)
  · intro x y hxy
    apply hdet
    funext i
    have h := congrFun hxy (Fin.cast hdm i)
    simpa [j'] using h

/-- Reading distinct coordinates never creates new support. -/
theorem reading_weight (j : Fin m → Fin n) (hj : Function.Injective j) (z : X) :
    weight (fun i => z (j i)) ≤ weight z := by
  classical
  unfold weight
  apply Finset.card_le_card_of_injOn j
  · intro i hi
    simpa using hi
  · exact hj.injOn

/-- The affine anchor does not interfere with exact coordinate
recovery; density in any affine slice is bounded by the ball
of the same radius on the local coordinate carrier. -/
theorem slice_card_bound (e : Y →ₗ[K] X) (he : Function.Injective e)
    (v : X) (B : Finset Y) (r : ℕ)
    (hB : ∀ b∈B, weight (v+e b)≤r) :
    B.card ≤ (ball (n:=m) r).card := by
  obtain ⟨j,hj,hdet⟩ := information_set e he
  let read : Y → Y := fun b i => (v+e b) (j i)
  have hinj : Function.Injective read := by
    intro b c h
    apply hdet
    funext i
    exact add_left_cancel (congrFun h i)
  apply Finset.card_le_card_of_injOn read
  · intro b hb
    have hh := (reading_weight j hj (v+e b)).trans (hB b hb)
    simpa [ball,read] using hh
  · exact hinj.injOn

/-- Numerical consequence of the binomial variance bound. For a
local dimension s, radius r and threshold 1/5, the explicit
Chebyshev estimate rules out a dense slice whenever 5s<(s-2r)^2.
The variance estimate itself is not asserted as a Lean theorem. -/
theorem variance_excludes_dense (s r b : ℕ)
    (_hs : 2*r < s)
    (hvar : b*(s-2*r)^2 ≤ s*2^s)
    (hgap : 5*s < (s-2*r)^2) :
    5*b < 2^s := by
  by_contra! h
  have hpos : 0 < 2^s := by positivity
  have h1 := Nat.mul_le_mul_right ((s-2*r)^2) h
  have h2 := Nat.mul_le_mul_left 5 hvar
  have h3 := Nat.mul_lt_mul_of_pos_right hgap hpos
  nlinarith only [h1,h2,h3]

/-- The actual source membership is retained. Only the ordinary
binomial second-moment inequality is supplied from outside Lean. -/
theorem no_dense_slice (e : Y →ₗ[K] X) (he : Function.Injective e)
    (v : X) (B : Finset Y) (r : ℕ)
    (hB : ∀ b∈B, weight (v+e b)≤r)
    (hm : 2*r < m)
    (hvar : (ball (n:=m) r).card*(m-2*r)^2 ≤ m*2^m)
    (hgap : 5*m < (m-2*r)^2) :
    5*B.card < 2^m :=
  (Nat.mul_le_mul_left 5 (slice_card_bound e he v B r hB)).trans_lt
    (variance_excludes_dense m r _ hm hvar hgap)

/-- For the previously used Hamming family, even a loss of t³
coordinates cannot create a one-fifth-dense slice when t≥4. -/
theorem family_gap (t c : ℕ) (ht : 4≤t) (hc : c≤t^3) :
    let r := t^4-t^3
    let m := 2*t^4-c
    2*r<m ∧ 5*m<(m-2*r)^2 := by
  dsimp
  have hp : t^3 ≤ t^4 := Nat.pow_le_pow_right (by omega) (by decide)
  have hpos : 0 < t^3 := by positivity
  have hgap : t^3 ≤ (2*t^4-c)-2*(t^4-t^3) := by omega
  refine ⟨by omega,?_⟩
  have hsq := Nat.pow_le_pow_left hgap 2
  have hb : 10 < t^2 := by nlinarith
  have ht4pos : 0 < t^4 := by positivity
  have hmul := Nat.mul_lt_mul_of_pos_left hb ht4pos
  have heq : t^4*t^2=(t^3)^2 := by ring
  rw [heq] at hmul
  have hf : 5*(2*t^4-c) ≤ 10*t^4 := by omega
  have hmul' : 10*t^4<(t^3)^2 := by simpa [Nat.mul_comm] using hmul
  exact hf.trans_lt (hmul'.trans_le hsq)

#print axioms family_gap
#print axioms no_dense_slice
#print axioms information_set
#print axioms reading_weight
#print axioms slice_card_bound
#print axioms variance_excludes_dense
end Green50SliceObstruction

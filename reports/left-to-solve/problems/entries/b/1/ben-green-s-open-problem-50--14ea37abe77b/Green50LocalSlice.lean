import Green50ResidualDensity
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! A dense local source must be recovered in the original tenfold
sumset, not merely counted in a coordinate model. Even sums cancel
the common affine anchor. The residual Kneser bound is still an
explicit input. -/
namespace Green50LocalSlice
open scoped Pointwise Classical
open Module
local notation "K" => ZMod 2
local instance : Fact (Nat.Prime 2) := ⟨by decide⟩
variable {m n : ℕ}
local notation "Y" => Fin m → K
local notation "X" => Fin n → K

/-- Each pair of source addresses is recovered by two original points
in the chosen affine slice. -/
theorem pair_lift (A : Set X) (B : Set Y) (e : Y →ₗ[K] X)
    (v : X) (h : ∀ b ∈ B, v + e b ∈ A) :
    e '' (2 • B) ⊆ 2 • A := by
  rintro _ ⟨z,hz,rfl⟩
  rw [two_nsmul] at hz ⊢
  obtain ⟨b,hb,c,hc,rfl⟩ := Set.mem_add.mp hz
  refine Set.mem_add.mpr ⟨v+e b,h b hb,v+e c,h c hc,?_⟩
  rw [map_add]
  calc
    v+e b+(v+e c) = (v+v)+(e b+e c) := by abel
    _ = e b+e c := by rw [Green50PeriodKernel.add_self_zero,zero_add]

theorem multiple_mono (S T : Set X) (h : S ⊆ T) (k : ℕ) :
    k • S ⊆ k • T := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [succ_nsmul,succ_nsmul]
    intro x hx
    obtain ⟨a,ha,b,hb,rfl⟩ := Set.mem_add.mp hx
    exact Set.mem_add.mpr ⟨a,ih ha,b,h hb,rfl⟩

/-- All even local sums lift, with no change of the original source. -/
theorem even_lift (A : Set X) (B : Set Y) (e : Y →ₗ[K] X)
    (v : X) (h : ∀ b ∈ B, v + e b ∈ A) (k : ℕ) :
    e '' ((k*2) • B) ⊆ (k*2) • A := by
  rw [Nat.mul_comm k 2,mul_nsmul,mul_nsmul,Green50PeriodKernel.image_multiple]
  exact multiple_mono _ _ (pair_lift A B e v h) k

/-- The original ambient codimension is the sum of the slice
codimension and the local direction codimension. -/
theorem codim_transport (e : Y →ₗ[K] X) (he : Function.Injective e)
    (U : Submodule K Y) :
    finrank K (X ⧸ U.map e) = (n-m) + finrank K (Y ⧸ U) := by
  have hd := U.finrank_quotient_add_finrank
  have hd' := (U.map e).finrank_quotient_add_finrank
  have hmap : finrank K U = finrank K (U.map e) :=
    (Submodule.equivMapOfInjective e he U).finrank_eq
  have hm : m ≤ n := by
    have hf := LinearMap.finrank_le_finrank_of_injective he
    simpa only [Module.finrank_fin_fun] using hf
  rw [Module.finrank_fin_fun] at hd hd'
  omega

/-- Given a dense actual affine slice, its complete local period
space lifts to the original set of tenfold sums. The quantitative
loss is at most three dimensions beyond the slice itself. -/
theorem local_dense_flat (A : Set X) (B : Finset Y) (hB : B.Nonempty)
    (e : Y →ₗ[K] X) (he : Function.Injective e)
    (v : X) (h : ∀ b ∈ (B : Set Y), v + e b ∈ A)
    (U : Submodule K Y) [Fintype U] [Fintype (Y ⧸ U)]
    [DecidableEq (Y ⧸ U)]
    (hU : U = Green50PeriodKernel.periods (10 • (B : Set Y)))
    (hd : Fintype.card Y ≤ 5 * B.card)
    (hK : 10 * (B.image U.mkQ).card ≤ Fintype.card (Y ⧸ U) + 9) :
    (∀ x ∈ U.map e, x ∈ 10 • A) ∧
      finrank K (X ⧸ U.map e) ≤ n-m+3 := by
  obtain ⟨hmem,hcodim⟩ := Green50ResidualDensity.dense_actual_flat B hB U hU hd hK
  refine ⟨?_,?_⟩
  · intro x hx
    obtain ⟨u,hu,rfl⟩ := Submodule.mem_map.mp hx
    have ht := even_lift A (B : Set Y) e v h 5
    exact ht ⟨u,hmem u hu,rfl⟩
  · rw [codim_transport e he U]
    omega

/-- A slice containing at least 2^(-k) of the ambient mass
automatically has codimension at most k. -/
theorem slice_mass_budget (B : Finset Y) (k : ℕ)
    (hmass : 2^n ≤ 2^k * B.card) : n-m ≤ k := by
  have hb : B.card ≤ 2^m := by
    have h := Finset.card_le_univ B
    simpa only [Fintype.card_fun,Fintype.card_fin,ZMod.card] using h
  have hpow : 2^n ≤ 2^(k+m) := by
    rw [pow_add]
    exact hmass.trans (Nat.mul_le_mul_left _ hb)
  by_contra! hbad
  have hlt : k+m < n := by omega
  have hf : 2^(k+m) < 2^n := Nat.pow_lt_pow_right (by decide) hlt
  omega

theorem local_dense_mass_flat (A : Set X) (B : Finset Y) (hB : B.Nonempty)
    (e : Y →ₗ[K] X) (he : Function.Injective e)
    (v : X) (h : ∀ b ∈ (B : Set Y), v + e b ∈ A)
    (U : Submodule K Y) [Fintype U] [Fintype (Y ⧸ U)]
    [DecidableEq (Y ⧸ U)]
    (hU : U = Green50PeriodKernel.periods (10 • (B : Set Y)))
    (hd : Fintype.card Y ≤ 5 * B.card)
    (hK : 10 * (B.image U.mkQ).card ≤ Fintype.card (Y ⧸ U) + 9)
    (k : ℕ) (hmass : 2^n ≤ 2^k * B.card) :
    (∀ x ∈ U.map e, x ∈ 10 • A) ∧
      finrank K (X ⧸ U.map e) ≤ k+3 := by
  obtain ⟨hmem,hcodim⟩ := local_dense_flat A B hB e he v h U hU hd hK
  have h := slice_mass_budget B k hmass
  exact ⟨hmem,by omega⟩

#print axioms slice_mass_budget
#print axioms local_dense_mass_flat
#print axioms pair_lift
#print axioms multiple_mono
#print axioms even_lift
#print axioms codim_transport
#print axioms local_dense_flat
end Green50LocalSlice

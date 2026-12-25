import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open scoped BigOperators
namespace PolygonMidlineCount

noncomputable def signWeight (x : ℝ) : ℤ := if 0<x then 1 else if x<0 then -1 else 0

theorem weight_pair_cancel (x y : ℝ)
    (h : (x=0 ∧ y=0) ∨ (x<0 ∧ 0<y) ∨ (0<x ∧ y<0)) :
    signWeight x+signWeight y=0 := by
  rcases h with ⟨rfl,rfl⟩|⟨hx,hy⟩|⟨hx,hy⟩
  · simp [signWeight]
  · simp [signWeight,hx,hy,not_lt.mpr hx.le]
  · simp [signWeight,hx,hy,not_lt.mpr hy.le]

/-- The exact two-way incidence count also transports signed
readings: every row has two vertices and every column occurs
twice. Opposite signed endpoints cancel in each row, so the
original vertex signs cancel exactly after dividing by two. -/
theorem signed_incidence {m : ℕ} (R : Fin m → Fin m → Prop)
    (s : Fin m → ℝ)
    (hrow : ∀ i, ∃ j l, j≠l ∧ (∀ x, R i x ↔ x=j ∨ x=l) ∧
      ((s j=0 ∧ s l=0) ∨ (s j<0 ∧ 0<s l) ∨ (0<s j ∧ s l<0)))
    (hcol : ∀ j, ∃ i k, i≠k ∧ ∀ x, R x j ↔ x=i ∨ x=k) :
    ∑ j : Fin m, signWeight (s j)=0 := by
  classical
  let w (j : Fin m) := signWeight (s j)
  have hR (i : Fin m) : ∑ j ∈ Finset.univ.filter (R i), w j=0 := by
    obtain ⟨j,l,hjl,he,hs⟩ := hrow i
    have hset : Finset.univ.filter (R i)={j,l} := by
      ext x; simp [he]
    rw [hset,Finset.sum_pair hjl]
    exact weight_pair_cancel _ _ hs
  have hC (j : Fin m) : ∑ i ∈ Finset.univ.filter (fun i=>R i j), w j=2*w j := by
    obtain ⟨i,k,hik,he⟩ := hcol j
    have hset : Finset.univ.filter (fun i=>R i j)={i,k} := by
      ext x; simp [he]
    rw [hset,Finset.sum_pair hik]
    ring
  have hswap : (∑ i : Fin m, ∑ j ∈ Finset.univ.filter (R i), w j)=
      ∑ j : Fin m, ∑ i ∈ Finset.univ.filter (fun i=>R i j), w j := by
    simp only [Finset.sum_filter]
    exact Finset.sum_comm
  simp only [hR,Finset.sum_const_zero,hC,two_mul,Finset.sum_add_distrib] at hswap
  change ∑ j : Fin m, w j=0
  linarith

theorem equal_sign_counts {m : ℕ} (s : Fin m → ℝ) (h : ∑ j,signWeight (s j)=0) :
    (Finset.univ.filter (fun j=>0<s j)).card=
    (Finset.univ.filter (fun j=>s j<0)).card := by
  classical
  have he (j : Fin m) : signWeight (s j)=(if 0<s j then (1:ℤ) else 0)-(if s j<0 then 1 else 0) := by
    unfold signWeight
    by_cases h₁ : 0<s j
    · simp [h₁,not_lt.mpr h₁.le]
    · by_cases h₂ : s j<0 <;> simp [h₁,h₂]
  simp only [he,Finset.sum_sub_distrib,← Finset.sum_filter,Finset.sum_const, nsmul_eq_mul, mul_one] at h
  exact_mod_cast sub_eq_zero.mp h

#print axioms weight_pair_cancel
#print axioms signed_incidence
#print axioms equal_sign_counts
end PolygonMidlineCount

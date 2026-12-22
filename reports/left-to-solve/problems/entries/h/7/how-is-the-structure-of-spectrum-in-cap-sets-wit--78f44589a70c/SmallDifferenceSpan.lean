import CommonSpectrumCover
import Mathlib.Combinatorics.Additive.PluenneckeRuzsa
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! Small difference sets have a small linear span. An independent subset
provides distinct fixed-length subset sums. The checked Plünnecke–Ruzsa
inequality bounds those same sums from above. -/

namespace SmallDifferenceSpan

open Finset Module
open scoped Pointwise

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [DecidableEq V]

theorem sum_mem_repeated (T s : Finset V) (hs : s ⊆ T) :
    (∑ x ∈ s, x) ∈ s.card • T := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [sum_insert ha, card_insert_of_notMem ha, succ_nsmul]
    exact mem_add.mpr ⟨∑ x ∈ s, x, ih (fun x hx => hs (mem_insert_of_mem hx)),
      a, hs (mem_insert_self a s), add_comm _ _⟩

theorem independent_subset_sums (T t : Finset V) (ht : t ⊆ T)
    (hli : LinearIndepOn F id (t : Set V)) (r : ℕ) :
    t.card.choose r ≤ (r • T).card := by
  classical
  rw [← card_powersetCard]
  apply card_le_card_of_injOn (fun s : Finset V => ∑ x ∈ s, x)
  · intro s hs
    have hs' : s ∈ t.powersetCard r := hs
    obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp hs'
    change (∑ x ∈ s, x) ∈ (r • T : Finset V)
    simpa only [hcard] using sum_mem_repeated T s (hsub.trans ht)
  · intro s hs u hu he
    obtain ⟨hs',_⟩ := mem_powersetCard.mp hs
    obtain ⟨hu',_⟩ := mem_powersetCard.mp hu
    let c (v : Finset V) (x : V) : F := if x ∈ v then 1 else 0
    have hsum (v : Finset V) (hv : v ⊆ t) :
        (∑ x ∈ t, c v x • id x) = ∑ x ∈ v, x := by
      rw [← sum_subset hv (fun i hi hni => by simp [c,hni])]
      apply sum_congr rfl
      intro i hi
      simp [c,hi]
    have hc : ∀ x ∈ t, c s x = c u x :=
      linearIndepOn_finset_iffₛ.mp hli (c s) (c u) (by rw [hsum s hs', hsum u hu']; exact he)
    ext x
    by_cases hx : x ∈ t
    · have hh := hc x hx
      by_cases hxs : x ∈ s <;> by_cases hxu : x ∈ u <;> simp [c,hxs,hxu] at hh ⊢
    · exact iff_of_false (fun h => hx (hs' h)) (fun h => hx (hu' h))

theorem repeated_upper (T : Finset V) (hT : T.Nonempty) {k : ℕ}
    (hk : (T-T).card ≤ k*T.card) (r : ℕ) :
    (r • T).card ≤ k^r*T.card := by
  have hd : (#(T-T) / #T : ℚ≥0) ≤ k := by
    apply (div_le_iff₀ (by exact_mod_cast card_pos.mpr hT)).mpr
    exact_mod_cast hk
  have h : ((r • T).card : ℚ≥0) ≤ (k : ℚ≥0)^r*T.card := calc
    _ ≤ (#(T-T) / #T : ℚ≥0)^r*T.card :=
      pluennecke_ruzsa_inequality_nsmul_sub hT T r
    _ ≤ _ := by gcongr
  exact_mod_cast h

/-- Pure numerical comparison; no asymptotics are hidden in the count. -/
theorem rank_budget {d k r a : ℕ} (hk : 0 < k) (hr : 0 < r)
    (ha : a < 2^r) (hc : d.choose r ≤ k^r*a) :
    d < (2*k+1)*r := by
  by_contra! hbig
  rw [Nat.add_mul, Nat.one_mul] at hbig
  have hx : 2*k*r ≤ d+1-r := by omega
  have hpow : (2*k*r)^r ≤ r^r*(k^r*a) := calc
    _ ≤ (d+1-r)^r := Nat.pow_le_pow_left hx _
    _ ≤ d.descFactorial r := d.pow_sub_le_descFactorial r
    _ = r.factorial * d.choose r := Nat.descFactorial_eq_factorial_mul_choose _ _
    _ ≤ _ := Nat.mul_le_mul (Nat.factorial_le_pow _) hc
  have hscaled : (k*r)^r * 2^r ≤ (k*r)^r * a := calc
    _ = (2*k*r)^r := by simp only [mul_pow]; ring
    _ ≤ _ := hpow
    _ = _ := by simp only [mul_pow]; ring
  exact (Nat.not_le_of_lt ha) (Nat.le_of_mul_le_mul_left hscaled (Nat.pow_pos (Nat.mul_pos hk hr)))

/-- An explicit Ruzsa/Freiman small-span estimate for a nonempty set.
The original points, rather than an arbitrary translated model, are spanned. -/
theorem small_span (T : Finset V) [Module.Finite F V] (hT : T.Nonempty)
    {k : ℕ} (hk : 0 < k) (hsmall : (T-T).card ≤ k*T.card) :
    finrank F (Submodule.span F (T : Set V)) <
      (2*k+1)*(Nat.log 2 T.card+1) := by
  obtain ⟨t,ht,hcard,_,hli⟩ := Submodule.exists_finset_span_eq_linearIndepOn F (T : Set V)
  let r := Nat.log 2 T.card+1
  have ht' : t ⊆ T := ht
  have hch := (independent_subset_sums T t ht' hli r).trans (repeated_upper T hT hsmall r)
  rw [hcard] at hch
  exact rank_budget hk (by simp) (Nat.lt_pow_succ_log_self (by decide) T.card) hch

#print axioms small_span

/-- Attach the small span to the selected original offset set. The exact
coverage witnesses and the distinct mass bound are not changed. -/
theorem common_cover_small_span {J : Type*} [Module.Finite F V]
    (I : Finset J) (P pool : Finset V) (K X : J → Finset V)
    {U k L : ℕ} (hI : I.Nonempty) (hU : 0 < U) (hu : pool.Nonempty) (hk : 0 < k)
    (hK : ∀ j ∈ I, K j ⊆ pool)
    (hX : ∀ j ∈ I, (X j).card ≤ U)
    (hnonempty : ∀ j ∈ I, (K j).Nonempty)
    (hsize : ∀ j ∈ I, (K j).card ≤ L)
    (hsmall : ∀ j ∈ I, (K j - K j).card ≤ k*(K j).card)
    (hc : P ⊆ I.biUnion (fun j => (X j).biUnion
      (fun x => SpectrumPieceExtraction.shift x (K j)))) :
    ∃ j ∈ I, ∃ D ⊆ P, ∃ H : Submodule F V,
      (∀ q ∈ K j, q ∈ H) ∧
      finrank F H < (2*k+1)*(Nat.log 2 L+1) ∧
      D ⊆ (I.biUnion X).biUnion (fun x => SpectrumPieceExtraction.shift x (K j)) ∧
      P.card^2 ≤ 4*pool.card*U*I.card*D.card := by
  obtain ⟨j,hj,D,hD,hcover,hmass⟩ :=
    CommonSpectrumCover.from_block_cover I P pool K X hI hU hu hK hX hc
  let H := Submodule.span F (K j : Set V)
  refine ⟨j,hj,D,hD,H,?_,?_,hcover,hmass⟩
  · intro q hq
    exact Submodule.subset_span hq
  · exact (small_span (F := F) (K j) (hnonempty j hj) hk (hsmall j hj)).trans_le
      (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.log_mono_right (hsize j hj)) 1))

#print axioms common_cover_small_span

end SmallDifferenceSpan

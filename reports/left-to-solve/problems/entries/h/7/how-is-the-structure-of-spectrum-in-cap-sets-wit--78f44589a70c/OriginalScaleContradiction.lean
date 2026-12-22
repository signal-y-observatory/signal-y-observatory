import CutoffSamePoolGap
import ScaleEnvelopeBridge
import Mathlib.Algebra.Order.Floor.Defs

/-! At the explicit scales, the canonical cutoff requires only original
density, spectrum and increment hypotheses. This does not derive the
hypotheses from the source structure theorem. -/

open Module FrequencyAnnihilator QuotientFrequencyChart OriginalSliceEnergy
open scoped Classical
noncomputable section

namespace OriginalScaleContradiction

open ScaleEnvelopeBridge (p)
open SamePoolContradiction (ambientChar)
open CutoffSamePoolGap (fiberCeiling deletionBudget)

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
local notation "K" => ZMod 3
variable {ι I : Type*} [Fintype ι] [Fintype I] [Nonempty I]
local notation "X" => ι → K

private theorem scale_pow (u : ℝ) (n : ℕ) :
    p u 48 ^ n = p u (48 * (n : ℤ)) := by
  unfold p
  rw [zpow_mul, zpow_natCast]

private theorem scale_inv_pow (u : ℝ) (n : ℕ) :
    1 / p u 48 ^ n = p u (-(48 * (n : ℤ))) := by
  rw [scale_pow]
  unfold p
  rw [zpow_neg, one_div]

set_option maxHeartbeats 2000000 in
theorem no_original_data_at_scale (H B : Submodule K X) (hB : IsCompl B (fineSpace H))
    [Fintype B] [Fintype (fineSpace H)] [Fintype (X ⧸ H)]
    (A : Finset X) (S : Finset X) (piece : X → Finset X)
    (d m L budget : ℕ) {u s : ℝ}
    (hu : 200 ≤ u)
    (hρlo : p u (-289) ≤ QuotientDensityCeiling.density A)
    (hρhi : QuotientDensityCeiling.density A ≤ p u (-287))
    (hh : (finrank K H : ℝ) ≤ u) (hL : 0 < L) (hLu : (L : ℝ) ≤ u)
    (hP : p u 575 ≤ (S.card : ℝ)) (hm : p u 287 ≤ (m : ℝ))
    (hs : QuotientDensityCeiling.density A * p u (-289) ≤ s)
    (hdlo : p u 192 / 2 ≤ (d : ℝ)) (hdhi : (d : ℝ) ≤ p u 192)
    (hM : p u 768 ≤ (Fintype.card I : ℝ))
    (hbudget : ⌊p u 288 / 2⌋₊ ≤ budget)
    (hdis : (S : Set X).PairwiseDisjoint piece)
    (hsize : ∀ i ∈ S, 2 * m ≤ (piece i).card)
    (hlarge : ∀ i ∈ S, ∀ x ∈ piece i, 2 * s ≤ ‖FourierRemoval.fourier A (ambientChar x)‖)
    (hsparse : ∀ W : Submodule K X, H ≤ W → finrank K W ≤ d + d + finrank K H →
      (S.filter (· ∈ W)).card ≤ finrank K W * L)
    (hlabel : ∀ i ∈ S, ∀ x ∈ piece i, H.mkQ x = H.mkQ i)
    (hno : ∀ N : Submodule K X, finrank K (X ⧸ N) ≤ budget → ∀ x,
      affineDensity A N x ≤ QuotientDensityCeiling.density A *
        (1 + (finrank K (X ⧸ N) : ℝ) * (20 * p u (-288)))) : False := by
  let ρ := QuotientDensityCeiling.density A
  let h := finrank K H
  let t := p u 48
  let τ := 20 * p u (-288)
  let b := p u (-280)
  let η := p u (-4)
  let q := ρ * p u (-100)
  have hu₀ : 0 < u := by linarith
  have hu₁ : 1 ≤ u := by linarith
  have pp (n : ℤ) : 0 < p u n := zpow_pos hu₀ _
  have hρ : 0 < ρ := (pp (-289)).trans_le hρlo
  have hdpos : 0 < d := by
    exact_mod_cast ((div_pos (pp 192) (by norm_num)).trans_le hdlo)
  have hm₀ : 0 < m := by exact_mod_cast (pp 287).trans_le hm
  have hs₀ : 0 < s := (mul_pos hρ (pp (-289))).trans_le hs
  have ht : 4 ≤ t := by
    have h1 : p u 1 ≤ p u 48 := zpow_le_zpow_right₀ hu₁ (by norm_num)
    have he : p u 1 = u := by simp [p]
    dsimp only [t]
    linarith
  have ht4 : t ^ 4 = p u 192 := by dsimp only [t]; rw [scale_pow] <;> norm_num
  have ht7 : t ^ 7 = p u 336 := by dsimp only [t]; rw [scale_pow] <;> norm_num
  have hi9 : 1 / t ^ 9 = p u (-432) := by dsimp only [t]; rw [scale_inv_pow] <;> norm_num
  have hi17 : 1 / t ^ 17 = p u (-816) := by dsimp only [t]; rw [scale_inv_pow] <;> norm_num
  have hi20 : 1 / t ^ 20 = p u (-960) := by dsimp only [t]; rw [scale_inv_pow] <;> norm_num
  have hτ : 0 ≤ τ := mul_nonneg (by norm_num) (pp (-288)).le
  have hη : 0 ≤ η := (pp (-4)).le
  have hq : 0 < q := mul_pos hρ (pp (-100))
  have margins := ScaleEnvelopeBridge.margins_from_envelopes hu hρlo hρhi
    (Nat.cast_nonneg h) hh (Nat.cast_nonneg L) hLu hP hm hs hdlo hdhi hM
  dsimp only at margins
  obtain ⟨⟨hb, hbHalf⟩, ⟨hbd, hb1⟩, hhi, hr, hc, he, he9, hp17, hp20⟩ := margins
  have hb1' : h + 1 ≤ budget :=
    (Nat.le_floor (by simpa only [Nat.cast_add, Nat.cast_one] using hb1)).trans hbudget
  have hbd' : h + d ≤ budget :=
    (Nat.le_floor (by simpa only [Nat.cast_add] using hbd)).trans hbudget
  refine CutoffSamePoolGap.no_data_at_cutoff (I := I) H B hB A S piece d m L budget
    (s := s) (t := t) (b := b) (τ := τ) (η := η) (q := q)
    ht (by simpa only [ht4] using hdhi) hm₀ hdpos hL hs₀ hb hbHalf hτ hη hq hb1' hbd'
    hdis hsize hlarge hsparse hlabel ?_ hno hρ hhi ?_ ?_ ?_ ?_
  · simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, ht7, deletionBudget]
    linarith only [hr]
  · simpa only [Nat.cast_add, Nat.cast_one, hi17] using hp17
  · rw [div_eq_mul_inv, ← one_div (t ^ 20), hi20]
    simpa only [Nat.cast_add, fiberCeiling] using hp20
  · simpa only [Nat.cast_add, fiberCeiling] using And.intro hc he
  · simpa only [hi9] using he9

#print axioms no_original_data_at_scale
end OriginalScaleContradiction

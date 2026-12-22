import OriginalScaleContradiction
import SourceScaleRounding
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Discharge the explicit scales from small real exponents and fixed
source constants, then apply the finite cutoff contradiction. The
existence of the original spectrum pieces remains a hypothesis. -/

open Module FrequencyAnnihilator QuotientFrequencyChart OriginalSliceEnergy
open scoped Classical

namespace SourceExponentContradiction
noncomputable section

open ScaleEnvelopeBridge (p)
open SourceScaleRounding
open SamePoolContradiction (ambientChar)

theorem small_power {v a : ℝ} (hv : 1 ≤ v) (ha : a ≤ 1 / 576) :
    0 < Real.rpow (v ^ 576) a ∧ Real.rpow (v ^ 576) a ≤ v := by
  have hv₀ : 0 < v := by linarith
  have he : Real.rpow (v ^ 576) (1 / 576) = v := by
    change (v ^ (576 : ℕ)) ^ (1 / 576 : ℝ) = v
    rw [← Real.rpow_natCast_mul hv₀.le 576]
    norm_num
  exact ⟨Real.rpow_pos_of_pos (pow_pos hv₀ _) _,
    (Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ hv) ha).trans_eq he⟩

/-- The rounded two-draw preimages fit the same finite dimension
limit used for the source sparsity estimate. -/
theorem draw_rank_fits {v : ℝ} {h d : ℕ} (hv : 4 ≤ v)
    (hh : (h : ℝ) ≤ v ^ 2) (hd : (d : ℝ) ≤ v ^ 384) :
    d + d + h ≤ ⌊v ^ 576 / 2⌋₊ := by
  have hv1 : 1 ≤ v := by linarith
  have hsq : 6 ≤ v ^ 2 := by nlinarith only [hv, mul_nonneg (sub_nonneg.mpr hv) (show 0 ≤ v + 4 by linarith)]
  have h192 : (6 : ℝ) ≤ v ^ 192 := hsq.trans (pow_le_pow_right₀ hv1 (by norm_num))
  have hv2 : v ^ 2 ≤ v ^ 384 := pow_le_pow_right₀ hv1 (by norm_num)
  have hv0 : 0 ≤ v ^ 384 := pow_nonneg (by linarith) _
  have hbig : 6 * v ^ 384 ≤ v ^ 576 := by
    calc
      6 * v ^ 384 ≤ v ^ 192 * v ^ 384 := mul_le_mul_of_nonneg_right h192 hv0
      _ = v ^ 576 := (pow_add v 192 384).symm
  apply Nat.le_floor
  push_cast
  linarith only [hh, hd, hv2, hbig]

private theorem p_nat (u : ℝ) (n : ℕ) : p u (n : ℤ) = u ^ n :=
  zpow_natCast u n

private theorem p_neg (u : ℝ) (n : ℕ) : p u (-(n : ℤ)) = 1 / u ^ n := by
  unfold p
  rw [zpow_neg, zpow_natCast, one_div]

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
local notation "K" => ZMod 3
variable {ι : Type*} [Fintype ι]
local notation "X" => ι → K
local notation "Ddim" => (Fintype.card ι : ℝ)

set_option maxHeartbeats 2200000 in
theorem no_data_at_small_exponents (H B : Submodule K X) (hB : IsCompl B (fineSpace H))
    [Fintype B] [Fintype (fineSpace H)] [Fintype (X ⧸ H)]
    (A : Finset X) (S : Finset X) (piece : X → Finset X) {v C e f : ℝ}
    (hN : v ^ 576 = Ddim) (hv200 : 200 ≤ v ^ 2)
    (hC : 1 ≤ C) (hvC : 4 * C ^ 2 ≤ v) (he : e ≤ 1 / 576) (hf : f ≤ 1 / 576)
    (hρlo : 1 / (C * Ddim * Real.rpow Ddim e) ≤ QuotientDensityCeiling.density A)
    (hρhi : QuotientDensityCeiling.density A ≤ C / Ddim)
    (hh : (finrank K H : ℝ) ≤ C * Real.rpow Ddim f)
    (hP : Ddim ^ 2 / (C * Real.rpow Ddim f) ≤ (S.card : ℝ))
    (hdis : (S : Set X).PairwiseDisjoint piece)
    (hsize : ∀ i ∈ S, Ddim / (C * Real.rpow Ddim f) ≤ ((piece i).card : ℝ))
    (hlarge : ∀ i ∈ S, ∀ x ∈ piece i,
      QuotientDensityCeiling.density A ^ 2 / C ≤ ‖FourierRemoval.fourier A (ambientChar x)‖)
    (hsparse : ∀ W : Submodule K X, H ≤ W → finrank K W ≤ ⌊Ddim / 2⌋₊ →
      ((S.filter (· ∈ W)).card : ℝ) ≤
      (finrank K W : ℝ) * (C * Real.rpow Ddim f))
    (hlabel : ∀ i ∈ S, ∀ x ∈ piece i, H.mkQ x = H.mkQ i)
    (hno : ∀ W : Submodule K X, finrank K (X ⧸ W) ≤ ⌊Ddim / 2⌋₊ → ∀ x,
      affineDensity A W x ≤ QuotientDensityCeiling.density A *
        (1 + (finrank K (X ⧸ W) : ℝ) * (20 / Ddim))) : False := by
  let u := v ^ 2
  let D := C ^ 2
  let ρ := QuotientDensityCeiling.density A
  let E := Real.rpow Ddim e
  let F := Real.rpow Ddim f
  let k := ⌈Ddim / (C * F)⌉₊
  let s := ρ / u ^ 289
  let β := ρ ^ 2 / C
  have hC₀ : 0 < C := by linarith
  have hCD : C ≤ D := by
    dsimp only [D]
    nlinarith only [mul_nonneg hC₀.le (sub_nonneg.mpr hC)]
  have hD : 1 ≤ D := hC.trans hCD
  have hv₁ : 1 ≤ v := by linarith only [hD, hvC]
  have hv₀ : 0 < v := by linarith
  have hp (n : ℕ) : 0 < v ^ n := pow_pos hv₀ _
  obtain ⟨hE, hEv⟩ : 0 < E ∧ E ≤ v := by
    change 0 < Real.rpow Ddim e ∧ Real.rpow Ddim e ≤ v
    rw [← hN]
    exact small_power hv₁ he
  obtain ⟨hF, hFv⟩ : 0 < F ∧ F ≤ v := by
    change 0 < Real.rpow Ddim f ∧ Real.rpow Ddim f ≤ v
    rw [← hN]
    exact small_power hv₁ hf
  have hk : Ddim / (C * F) ≤ (k : ℝ) := Nat.le_ceil _
  have e1152 : (v ^ 576) ^ 2 = v ^ 1152 := (pow_mul v 576 2).symm
  obtain ⟨hρ1, hρ2, hh', hP', hk'⟩ := normalize_source (ρ := ρ) (E := E) (F := F)
    hv₁ hC₀ hE hEv hF hFv
    (by rw [hN]; exact hρlo) (by rw [hN]; exact hρhi) hh
    (by rw [← e1152, hN]; exact hP) (by rw [hN]; exact hk)
  have widen (a : ℝ) (ha : 0 ≤ a) : a / D ≤ a / C :=
    div_le_div_of_nonneg_left ha hC₀ hCD
  have hrlo : 1 / (D * v ^ 577) ≤ ρ :=
    (one_div_le_one_div_of_le (mul_pos hC₀ (hp 577))
      (mul_le_mul_of_nonneg_right hCD (hp 577).le)).trans hρ1
  have hrhi : ρ ≤ D / v ^ 575 := hρ2.trans (div_le_div_of_nonneg_right hCD (hp 575).le)
  have hrk : (finrank K H : ℝ) ≤ D * v :=
    hh'.trans (mul_le_mul_of_nonneg_right hCD hv₀.le)
  have hnum : v ^ 1151 / D ≤ (S.card : ℝ) := (widen _ (hp 1151).le).trans hP'
  have hcount : v ^ 575 / D ≤ (k : ℝ) := (widen _ (hp 575).le).trans hk'
  have hmag : ρ / (D * v ^ 577) ≤ β :=
    magnitude_from_density hv₀ hC₀ hC₀ (le_of_eq (pow_two C).symm) hρ1 le_rfl
  have margins := exact_envelopes hv200 hv₁ hD hvC hrlo hrhi hrk hnum hcount hmag
  dsimp only at margins
  obtain ⟨hu, hrlo', hrhi', hrk', hL, hLu, hP'', hm, htwo, hβ, hdlo, hdhi, hM⟩ := margins
  have hM₀ : 0 < familySize v := by
    have hpos : 0 < (familySize v : ℝ) :=
      (pow_pos (pow_pos hv₀ 2) 768).trans_le hM
    exact_mod_cast hpos
  let : Nonempty (Fin (familySize v)) := ⟨⟨0, hM₀⟩⟩
  have en : p u 288 = Ddim := by
    rw [show p u 288 = u ^ 288 from p_nat u 288]
    change (v ^ 2) ^ 288 = _
    rw [← pow_mul]
    exact hN
  have e289 : p u (-289) = 1 / u ^ 289 := p_neg u 289
  have e287 : p u (-287) = 1 / u ^ 287 := p_neg u 287
  have eτ : 20 * p u (-288) = 20 / Ddim := by
    rw [show p u (-288) = 1 / u ^ 288 from p_neg u 288,
      ← show p u 288 = u ^ 288 from p_nat u 288, en, ← mul_div_assoc, mul_one]
  refine OriginalScaleContradiction.no_original_data_at_scale
    (I := Fin (familySize v)) H B hB A S piece
    (drawSize v) (pieceHalf v) (sparsity v D) ⌊Ddim / 2⌋₊
    (u := u) (s := s) hu ?_ ?_ hrk' hL hLu ?_ ?_ ?_ ?_ ?_ ?_ ?_
    hdis ?_ ?_ ?_ hlabel ?_
  · rw [e289]; exact hrlo'
  · rw [e287]; exact hrhi'
  · rw [show p u 575 = u ^ 575 from p_nat u 575]; exact hP''
  · rw [show p u 287 = u ^ 287 from p_nat u 287]; exact hm
  · rw [e289, ← div_eq_mul_one_div]
  · rw [show p u 192 = u ^ 192 from p_nat u 192]; exact hdlo
  · rw [show p u 192 = u ^ 192 from p_nat u 192]; exact hdhi
  · rw [show p u 768 = u ^ 768 from p_nat u 768, Fintype.card_fin]
    exact hM
  · rw [en]
  · intro i hi
    exact htwo.trans (Nat.ceil_le.mpr (hsize i hi))
  · intro i hi x hx
    exact hβ.trans (hlarge i hi x hx)
  · intro W hHW hW
    have hd' : (drawSize v : ℝ) ≤ v ^ 384 := by
      change (drawSize v : ℝ) ≤ (v ^ 2) ^ 192 at hdhi
      rw [← pow_mul] at hdhi
      exact hdhi
    have hr : drawSize v + drawSize v + finrank K H ≤ ⌊Ddim / 2⌋₊ := by
      rw [← hN]
      exact draw_rank_fits (by linarith only [hvC, hD]) hrk' hd'
    apply rounded_sparsity
    exact (hsparse W hHW (hW.trans hr)).trans <| mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left hFv hC₀.le).trans
        (mul_le_mul_of_nonneg_right hCD hv₀.le)) (Nat.cast_nonneg _)
  · simpa only [eτ] using hno

#print axioms small_power
#print axioms draw_rank_fits
#print axioms no_data_at_small_exponents
end
end SourceExponentContradiction

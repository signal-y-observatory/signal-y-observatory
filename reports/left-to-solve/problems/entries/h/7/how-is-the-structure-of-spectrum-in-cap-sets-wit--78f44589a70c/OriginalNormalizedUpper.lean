import OriginalPointwiseFourier

/-! Normalize the pointwise and sampled-span estimates against the same
nonzero Fourier mass and ordered-pair payoff. Empty fibers remain in the
average and contribute zero. -/

open Module FrequencyAnnihilator OriginalSliceEnergy RetainedFiberInputs
open TwoListSpanSampling TwoDrawFamilyBridge FourierOverlapPayoff ConcreteFourierGap
open scoped Classical BigOperators
noncomputable section

namespace OriginalNormalizedUpper

private theorem avg_le {U : Type*} [Fintype U] [Nonempty U]
    (f : U → ℝ) (D : ℝ) (h : ∀ u, f u ≤ D) :
    (∑ u, f u) / (Fintype.card U : ℝ) ≤ D := by
  apply (div_le_iff₀ (by exact_mod_cast Fintype.card_pos)).2
  simpa [nsmul_eq_mul, mul_comm] using
    (Finset.sum_le_sum (s := (Finset.univ : Finset U)) fun u _ => h u)

private theorem normalize {V : Type*} [AddCommGroup V] [Fintype V]
    (A : Finset V) (L : Finset (AddChar V ℂ)) {ρ cap : ℝ}
    (hρ : 0 < ρ) (hlo : ρ / 2 ≤ density A) (hhi : density A ≤ 1 / 2)
    (hn : 0 ≤ cap) (hc : spectrumMass A (L.erase 0) ≤ cap) :
    normalized A L ≤ 4 * cap / ρ := by
  calc
    _ ≤ cap / ((ρ / 2) * (1 - 1 / 2)) :=
      normalized_cap A L (by positivity) (by norm_num) hlo hhi hn hc
    _ = _ := by field_simp <;> ring

private theorem empty_normalized {V : Type*} [AddCommGroup V] [Fintype V]
    (L : Finset (AddChar V ℂ)) : normalized (∅ : Finset V) L = 0 := by
  simp [normalized, spectrumMass, FourierRemoval.fourier]

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
local notation "K" => ZMod 3
variable {ι : Type*} [Fintype ι]
local notation "X" => ι → K

set_option maxHeartbeats 1200000 in
theorem normalized_envelopes (H B : Submodule K X) (hB : IsCompl B (fineSpace H))
    [Fintype B] [Fintype (fineSpace H)] [Fintype (X ⧸ H)]
    (A : Finset X) (R : Finset B) (Ω pool : Finset (X ⧸ H))
    (d budget : ℕ) {b hi τ : ℝ}
    (hΩ : (0 : X ⧸ H) ∉ Ω) (hb : 0 ≤ b) (hhi : 0 ≤ hi) (hτ : 0 ≤ τ)
    (hbudget₁ : finrank K H + 1 ≤ budget) (hbudget : finrank K H + d ≤ budget)
    (hρ : 0 < QuotientDensityCeiling.density A)
    (hlo : ∀ u ∈ R, QuotientDensityCeiling.density A * (1 - b) ≤
      density (retained H B hB A R u))
    (hhalf : ∀ u ∈ R, QuotientDensityCeiling.density A / 2 ≤ density (retained H B hB A R u))
    (hupper : ∀ u, density (retained H B hB A R u) ≤ hi) (hhiHalf : hi ≤ 1 / 2)
    (hno : ∀ N : Submodule K X, finrank K (X ⧸ N) ≤ budget → ∀ x,
      affineDensity A N x ≤ QuotientDensityCeiling.density A *
        (1 + (finrank K (X ⧸ N) : ℝ) * τ)) :
    let ρ := QuotientDensityCeiling.density A
    let γ := ((finrank K H + 1 : ℕ) : ℝ) * τ + b
    let ζ := ((finrank K H + d : ℕ) : ℝ) * τ + b
    let F := retained H B hB A R
    let w := avgWeight (label H B hB) F
    (∀ y ∈ Ω, w y ≤ 4 * ρ * γ ^ 2) ∧
    (∀ a, 0 < sampleLaw pool d (start : State K (X ⧸ H)) a →
      payoff Ω w a a ≤ 4 * hi * ζ) ∧
    (∀ t M : ℝ, 0 < M → 4 * ρ * γ ^ 2 ≤ 1 / t ^ 17 →
      4 * hi * ζ ≤ M / t ^ 20 →
      (∀ y ∈ Ω, w y ≤ 1 / t ^ 17) ∧
      ∀ a, 0 < sampleLaw pool d (start : State K (X ⧸ H)) a →
        payoff Ω w a a / M ≤ 1 / t ^ 20) := by
  let ρ := QuotientDensityCeiling.density A
  let γ := ((finrank K H + 1 : ℕ) : ℝ) * τ + b
  let ζ := ((finrank K H + d : ℕ) : ℝ) * τ + b
  let F := retained H B hB A R
  let φ := label H B hB
  let w := avgWeight φ F
  have hpoint := OriginalPointwiseFourier.pointwise_from_original H B hB A R budget
    hb hτ hbudget₁ hlo hno
  have hself := raw_cap_from_original H B hB A R Ω pool d budget hb hhi hτ
    hbudget hlo hupper hno
  have hweight (y : X ⧸ H) (hy : y ∈ Ω) : w y ≤ 4 * ρ * γ ^ 2 := by
    have hyn : y ≠ 0 := fun e => hΩ (by simpa only [e] using hy)
    have hφ0 : φ 0 = 0 := by
      simpa only [φ, map_zero] using (zero_iff H B hB (0 : X)).2 H.zero_mem
    have hφ : φ y ≠ 0 := fun e => hyn (φ.injective (e.trans hφ0.symm))
    change (∑ u : B, RetainedOverlapLower.weight (F u) (φ y)) /
      (Fintype.card B : ℝ) ≤ _
    apply avg_le
    intro u
    have hsingle := RetainedOverlapLower.sum_weight (F u) {φ y}
    simp only [Finset.sum_singleton] at hsingle
    rw [hsingle]
    by_cases hu : u ∈ R
    · have hraw : spectrumMass (F u) (({φ y} : Finset (AddChar (fineSpace H) ℂ)).erase 0) ≤
          (ρ * γ) ^ 2 := by
        simpa [F, φ, ρ, γ, spectrumMass, hφ, Ne.symm hφ] using
          pow_le_pow_left₀ (norm_nonneg _) (hpoint y hyn u) 2
      calc
        _ ≤ 4 * (ρ * γ) ^ 2 / ρ :=
          normalize _ _ hρ (hhalf u hu) ((hupper u).trans hhiHalf) (sq_nonneg _) hraw
        _ = _ := by
          have hr : ρ ≠ 0 := hρ.ne'
          field_simp <;> ring
    · have he : F u = ∅ := by simp [F, retained, hu]
      rw [he, empty_normalized]
      positivity
  have hdiag (a : Finset (X ⧸ H)) (ha : 0 < sampleLaw pool d (start : State K (X ⧸ H)) a) :
      payoff Ω w a a ≤ 4 * hi * ζ := by
    rw [show w = avgWeight φ F from rfl, payoff_as_fibers, Finset.inter_self]
    apply avg_le
    intro u
    by_cases hu : u ∈ R
    · have hn : 0 ≤ hi * (ρ * ζ) := by positivity
      calc
        _ ≤ 4 * (hi * (ρ * ζ)) / ρ :=
          normalize _ _ hρ (hhalf u hu) ((hupper u).trans hhiHalf) hn (hself a ha u)
        _ = _ := by
          have hr : ρ ≠ 0 := hρ.ne'
          field_simp <;> ring
    · have he : F u = ∅ := by simp [F, retained, hu]
      rw [he, empty_normalized]
      positivity
  refine ⟨hweight, hdiag, ?_⟩
  intro t M hM hpt hsp
  refine ⟨fun y hy => (hweight y hy).trans hpt, fun a ha => ?_⟩
  refine (div_le_div_of_nonneg_right (hdiag a ha) hM.le).trans ((div_le_iff₀ hM).2 ?_)
  simpa only [div_mul_eq_mul_div, one_mul] using hsp

#print axioms normalized_envelopes
end OriginalNormalizedUpper

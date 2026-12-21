import RetainedFiberInputs

/-! Upper bounds for a retained fiber using the same nonzero Fourier mass
normalization as the overlap lower bound. Raw estimates and scale margins are
hypotheses; no asymptotic constant from the source is assumed. -/

open scoped Classical
noncomputable section

namespace RetainedOverlapCaps

open RetainedFiberInputs

variable {V : Type*} [AddCommGroup V] [Fintype V] [DecidableEq V]

theorem scale (A : Finset V) (L : Finset (AddChar V ℂ)) {ρ k x z : ℝ}
    (hρ : 0 < ρ) (hlo : ρ / 2 ≤ density A) (hhi : density A ≤ 1 / 2)
    (hk : 0 ≤ k) (hx : 0 ≤ x) (hz : 0 < z)
    (hraw : spectrumMass A (L.erase 0) ≤ ρ ^ 2 * k * x / z) :
    normalized A L ≤ 4 * ρ * k * x / z := by
  calc
    _ ≤ (ρ ^ 2 * k * x / z) / ((ρ / 2) * (1 - 1 / 2)) :=
      normalized_cap A L (by positivity) (by norm_num) hlo hhi (by positivity) hraw
    _ = _ := by field_simp; ring

theorem point_cap (A : Finset V) (ψ : AddChar V ℂ) (hψ : ψ ≠ 0)
    {ρ K t : ℝ} (hρ : 0 < ρ) (ht : 0 < t)
    (hlo : ρ / 2 ≤ density A) (hhi : density A ≤ 1 / 2)
    (hρ' : ρ ≤ 1 / t ^ 6) (hK : 0 ≤ K) (hmargin : 4 * K ≤ t)
    (hraw : ‖FourierRemoval.fourier A ψ‖ ^ 2 ≤ ρ ^ 2 * K / t ^ 12) :
    normalized A {ψ} ≤ 1 / t ^ 17 := by
  have hmass : spectrumMass A (({ψ} : Finset (AddChar V ℂ)).erase 0) ≤
      ρ ^ 2 * K * 1 / t ^ 12 := by
    simpa [spectrumMass, hψ, Ne.symm hψ] using hraw
  calc
    _ ≤ 4 * ρ * K * 1 / t ^ 12 :=
      scale A {ψ} hρ hlo hhi hK zero_le_one (pow_pos ht _) hmass
    _ ≤ 4 * (1 / t ^ 6) * K * 1 / t ^ 12 := by gcongr
    _ = (4 * K) / t ^ 18 := by field_simp
    _ ≤ t / t ^ 18 := div_le_div_of_nonneg_right hmargin (pow_nonneg ht.le _)
    _ = _ := by field_simp

theorem self_cap (A : Finset V) (L : Finset (AddChar V ℂ))
    {ρ Q d M t : ℝ} (hρ : 0 < ρ) (ht : 0 < t) (hM : 0 < M)
    (hlo : ρ / 2 ≤ density A) (hhi : density A ≤ 1 / 2)
    (hρ' : ρ ≤ 1 / t ^ 6) (hQ : 0 ≤ Q) (hd₀ : 0 ≤ d) (hd : d ≤ t ^ 4)
    (hfamily : 4 * Q * t ^ 12 ≤ M)
    (hraw : spectrumMass A (L.erase 0) ≤ ρ ^ 2 * Q * d / t ^ 6) :
    normalized A L / M ≤ 1 / t ^ 20 := by
  have hu : normalized A L ≤ 4 * Q / t ^ 8 := by
    calc
      _ ≤ 4 * ρ * Q * d / t ^ 6 := scale A L hρ hlo hhi hQ hd₀ (pow_pos ht _) hraw
      _ ≤ 4 * (1 / t ^ 6) * Q * t ^ 4 / t ^ 6 := by gcongr
      _ = _ := by field_simp
  calc
    _ ≤ (4 * Q / t ^ 8) / M := div_le_div_of_nonneg_right hu hM.le
    _ ≤ _ := by
      apply (div_le_div_iff₀ hM (pow_pos ht 20)).2
      calc
        (4 * Q / t ^ 8) * t ^ 20 = 4 * Q * t ^ 12 := by field_simp
        _ ≤ 1 * M := by simpa using hfamily

#print axioms scale
#print axioms point_cap
#print axioms self_cap
end RetainedOverlapCaps

import AmbientFourierGap
import FrequencyAnnihilator

/-! State the finite contradiction with the ambient Fourier threshold on the
retained set itself. The frequency chart and its normalization are derived. -/

open Module RetainedFiberInputs QuotientFrequencyChart
open scoped Classical
noncomputable section

namespace RetainedAmbientThreshold

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
local notation "K" => ZMod 3

variable {ι I : Type*} [Fintype ι] [Fintype I] [Nonempty I]

set_option maxHeartbeats 400000 in
set_option backward.isDefEq.respectTransparency false in
theorem contradiction (H C : Submodule K (ι → K))
    (hC : IsCompl C (FrequencyAnnihilator.fineSpace H))
    [Fintype C] [Fintype (FrequencyAnnihilator.fineSpace H)]
    (S T : Finset (ι → K)) (R : Finset C) (d L m : ℕ)
    (piece : (ι → K) → Finset (ι → K))
    {t s q η lo hi B δ : ℝ}
    (ht : 4 ≤ t) (hd : (d : ℝ) ≤ t ^ 4) (hL : 0 < L)
    (hsparse : ∀ W : Submodule K (ι → K), (S.filter (· ∈ W)).card ≤ finrank K W * L)
    (hroom : ((((finrank K H + 1) * L : ℕ) : ℝ) *
      ((d : ℝ) + 1 + (((d + d + finrank K H) * L : ℕ) : ℝ) * t ^ 7) ≤
        ((S.card - finrank K H * L : ℕ) : ℝ)))
    (hsize : ∀ a ∈ S, m ≤ (piece a).card)
    (hlabel : ∀ a ∈ S, ∀ x ∈ piece a, H.mkQ x = H.mkQ a)
    (hcoeff : ∀ a ∈ S, ∀ x ∈ piece a, s ≤ ‖FourierRemoval.fourier T (charOf (dotPair ι x))‖)
    (hs : 0 ≤ s) (hη : 0 ≤ η) (hq : 0 < q)
    (hlo : 0 < lo) (hhi₀ : 0 < hi) (hhi : hi < 1)
    (hB : q * hi < B)
    (hincidence : q * hi + η * (B - q * hi) ≤ ((d : ℝ) * (m : ℝ)) * s ^ 2)
    (hprod : 1 / t ^ 9 ≤ η * q)
    (hδ₀ : 0 ≤ δ) (hδ : δ ≤ 1 / t ^ 17)
    (hdiag : (B / (lo * (1 - hi))) / (Fintype.card I : ℝ) ≤ 1 / t ^ 20) :
    let A := sourceFibers (FrequencyAnnihilator.splitting H C hC) T
    let φ := FrequencyAnnihilator.label H C hC
    (∀ u ∈ R, lo ≤ density (A u)) →
    (∀ u, density (A u) ≤ hi) →
    (∀ u ∉ R, A u = ∅) →
    (∀ J ⊆ QuotientOffsetPool.pool H.mkQ S, J.card = d → ∀ u ∈ R,
      spectrumMass (A u) ((ConcreteFourierGap.labels φ (Finset.univ.erase 0) J).erase 0) ≤ B) →
    (∀ u ∈ R, ∀ x : (ι → K) ⧸ H, x ≠ 0 →
      ‖FourierRemoval.fourier (A u) (φ x)‖ ^ 2 ≤ δ * (lo * (1 - hi))) → False := by
  intro A φ hlow hhigh hbad henergy hpoint
  have hφzero : φ 0 = 0 := by
    simpa only [map_zero] using (FrequencyAnnihilator.zero_iff H C hC 0).2 H.zero_mem
  let σ := FrequencyAnnihilator.splitting H C hC
  let e := bothLabels (dotPair ι) σ (dotPair_injective ι)
  have htransport : ∀ a ∈ S, ∀ x ∈ piece a,
      s ≤ ‖SpanFiberEnergy.globalCoeff (ambientSize C (FrequencyAnnihilator.fineSpace H))
        (@chart C (FrequencyAnnihilator.fineSpace H) (Classical.decEq _) A) (e x).2 (e x).1‖ := by
    intro a ha x hx
    change s ≤ ‖SpanFiberEnergy.globalCoeff (ambientSize C (FrequencyAnnihilator.fineSpace H))
      (@chart C (FrequencyAnnihilator.fineSpace H) (Classical.decEq _) (sourceFibers σ T)) (bothLabels (dotPair ι) σ (dotPair_injective ι) x).2
        (bothLabels (dotPair ι) σ (dotPair_injective ι) x).1‖
    exact Eq.mpr (congrArg (fun z : ℂ => s ≤ ‖z‖)
      (ambient_set_coeff (dotPair ι) σ (dotPair_injective ι) T x)) (hcoeff a ha x hx)
  exact AmbientFourierGap.ambient_gap (I := I) H S d L m A R
    φ hφzero e (FrequencyAnnihilator.labels_agree H C hC) piece ht hd hL hsparse hroom
    hsize hlabel htransport hs hη hq hlo hhi₀ hhi hlow hhigh hbad hB henergy hpoint
    hincidence hprod hδ₀ hδ hdiag

#print axioms contradiction
end RetainedAmbientThreshold

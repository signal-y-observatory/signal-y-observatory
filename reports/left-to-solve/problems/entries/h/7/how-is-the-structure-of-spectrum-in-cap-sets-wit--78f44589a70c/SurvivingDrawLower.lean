import ConcreteFourierGap

/-! Transfer distinct retained Fourier witnesses on supported draws to the
lower bound on the same ordered-pair payoff used by the two-list upper bound. -/

open Module TwoDrawFamilyBridge TwoListSpanSampling FourierOverlapPayoff ConcreteFourierGap
open scoped BigOperators Classical
noncomputable section

namespace SurvivingDrawLower

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
local notation "K" => ZMod 3

variable {U V E X I : Type*} [AddCommGroup U] [Fintype U] [AddCommGroup V] [Fintype V]
  [AddCommGroup E] [Module K E] [FiniteDimensional K E] [Fintype E] [DecidableEq E]
  [Fintype I] [Nonempty I]

set_option maxHeartbeats 800000 in
theorem expected_lower (φ : E ↪ AddChar V ℂ) (A : U → Finset V) (R : Finset U)
    (Ω pool : Finset E) (d m : ℕ) (π : X → E)
    (ν : X ↪ (AddChar V ℂ × AddChar U ℂ)) (amp : X → ℝ)
    {s η q lo hi C : ℝ}
    (hs : 0 ≤ s) (hη : 0 ≤ η) (hq : 0 < q) (hlo : 0 < lo)
    (hhi₀ : 0 < hi) (hhi : hi < 1) (ht : q * hi < C)
    (hd : d < pool.card)
    (h₁ : ∀ u ∈ R, lo ≤ RetainedFiberInputs.density (A u))
    (h₂ : ∀ u, RetainedFiberInputs.density (A u) ≤ hi)
    (hbad : ∀ u ∉ R, A u = ∅)
    (hC : ∀ a, 0 < sampleLaw pool d (start : State K E) a → ∀ u,
      RetainedFiberInputs.spectrumMass (A u) ((labels φ Ω a).erase 0) ≤ C)
    (hlabel : ∀ x, (ν x).1 = φ (π x))
    (hzero : φ 0 = 0)
    (hcoeff : ∀ x, amp x = ‖SpanFiberEnergy.globalCoeff
      (RetainedFiberInputs.ambientSize U V) (RetainedFiberInputs.chart A) (ν x).2 (ν x).1‖)
    (hdraw : ∀ a, 0 < sampleLaw pool d (start : State K E) a →
      ∃ P : Finset X, d * m ≤ P.card ∧ ∀ x ∈ P,
        s ≤ amp x ∧ π x ≠ 0 ∧ π x ∈ Ω ∧ π x ∈ lineSpan a)
    (henergy : q * hi + η * (C - q * hi) ≤ ((d : ℝ) * (m : ℝ)) * s ^ 2) :
    (Fintype.card I : ℝ) ^ 2 * (η * q) ^ 2 ≤
      ∑ f : I → Finset E, familyLaw pool d f *
        (∑ i, ∑ j, payoff Ω (avgWeight φ A) (f i) (f j)) := by
  let μ : (I → Finset E) → ℝ := familyLaw pool d
  let M := (Fintype.card I : ℝ)
  have hμ : ∑ f, μ f = 1 := by
    apply SampledSpanFamily.law_total
    exact sampleLaw_total pool d start (by simp [start]) (by simpa [start] using hd.le)
  have hnon (f : I → Finset E) : 0 ≤ μ f :=
    Finset.prod_nonneg fun i _ => sampleLaw_nonneg pool d start (f i)
  have hpoint (f : I → Finset E) (hf : 0 < μ f) (i : I) :
      0 < sampleLaw pool d (start : State K E) (f i) := by
    by_contra! h
    have hz := le_antisymm h (sampleLaw_nonneg pool d start (f i))
    have hz' : μ f = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hz
    linarith
  have hl (f : I → Finset E) (hf : 0 < μ f) :
      (η * q) ^ 2 ≤ RetainedOverlapLower.overlap A (fun i => labels φ Ω (f i)) := by
    choose P hc hp using fun i => hdraw (f i) (hpoint f hf i)
    apply RetainedOverlapLower.from_survivors A R _ (fun i => (P i).map ν)
      hs hη hq hlo hhi₀ hhi ht h₁ h₂ hbad
    · intro i p hz
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hz
      obtain ⟨_, hn, hΩ, hsp⟩ := hp i x hx
      refine Finset.mem_product.mpr ⟨Finset.mem_erase.mpr ⟨?_, ?_⟩, Finset.mem_univ _⟩
      · rw [hlabel, ← hzero]
        exact fun he => hn (φ.injective he)
      · rw [hlabel]
        exact Finset.mem_map.mpr ⟨π x, Finset.mem_filter.mpr ⟨hΩ, hsp⟩, rfl⟩
    · exact fun i u => hC (f i) (hpoint f hf i) u
    · intro i p hz
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hz
      rw [← hcoeff]
      exact (hp i x hx).1
    · intro i
      have hcast : (d : ℝ) * (m : ℝ) ≤ ((P i).card : ℝ) := by exact_mod_cast hc i
      rw [Finset.card_map]
      exact henergy.trans (mul_le_mul_of_nonneg_right hcast (sq_nonneg s))
  change M ^ 2 * (η * q) ^ 2 ≤ ∑ f, μ f * _
  calc
    _ = ∑ f, μ f * (M ^ 2 * (η * q) ^ 2) := by rw [← Finset.sum_mul, hμ, one_mul]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro f _
      rcases (hnon f).eq_or_lt with hz | hp
      · simp [← hz]
      · rw [family_as_fibers]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hl f hp) (sq_nonneg M)) hp.le

#print axioms expected_lower
end SurvivingDrawLower

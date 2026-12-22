import QuotientDensityCeiling
import RetainedFiberInputs
import QuotientDrawWitnesses
import ConcreteFourierGap

/-! Transport an affine subfiber density ceiling to the raw Fourier energy
used on supported draws. A quotient chart is supplied, not inferred. -/

open Module TwoDrawFamilyBridge TwoListSpanSampling FourierOverlapPayoff ConcreteFourierGap
open scoped BigOperators Classical
noncomputable section

namespace SupportedSpanCeiling

variable {V : Type*} [AddCommGroup V] [Fintype V]

/-- The selected nontrivial characters are counted once in the quotient energy. -/
theorem selected_coset_cap (A : Finset V) (N : AddSubgroup V) [Fintype N] [Fintype (V ⧸ N)]
    (L : Finset (AddChar V ℂ)) (j : AddChar (V ⧸ N) ℂ ↪ AddChar V ℂ)
    (hj : ∀ ψ x, j ψ x = ψ (QuotientAddGroup.mk' N x))
    (hL : L ⊆ (Finset.univ.erase 0).map j) (M : ℝ)
    (hsub : ∀ v : V ⧸ N,
      (AffineFiberEnergy.fiberSize A (QuotientAddGroup.mk' N) v : ℝ) /
        (Fintype.card N : ℝ) ≤ M) :
    RetainedFiberInputs.spectrumMass A L ≤
      RetainedFiberInputs.density A * (M - RetainedFiberInputs.density A) := by
  calc
    _ ≤ RetainedFiberInputs.spectrumMass A ((Finset.univ.erase 0).map j) :=
      Finset.sum_le_sum_of_subset_of_nonneg hL (fun _ _ _ => sq_nonneg _)
    _ = QuotientDensityCeiling.energy A (QuotientAddGroup.mk' N) := by
      simp only [RetainedFiberInputs.spectrumMass, Finset.sum_map, FourierRemoval.fourier,
        QuotientDensityCeiling.energy, QuotientDensityCeiling.coeff, hj]
    _ ≤ _ := by
      apply QuotientDensityCeiling.energy_cap A (QuotientAddGroup.mk' N)
      intro v
      rw [QuotientDensityCeiling.cellDensity_coset]
      change _ ≤ RetainedFiberInputs.density A + (M - RetainedFiberInputs.density A)
      rw [add_sub_cancel]
      exact hsub v

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
local notation "K" => ZMod 3

variable {U E : Type*} [AddCommGroup E] [Module K E] [FiniteDimensional K E]
  [Fintype E]

set_option maxHeartbeats 800000 in
theorem supported_raw_cap (A : U → Finset V) (R : Finset U) (φ : E ↪ AddChar V ℂ)
    (Ω pool : Finset E) (d h budget : ℕ) (N : Finset E → AddSubgroup V)
    [∀ a, Fintype (N a)] [∀ a, Fintype (V ⧸ N a)]
    (j : ∀ a, AddChar (V ⧸ N a) ℂ ↪ AddChar V ℂ)
    (hj : ∀ a ψ x, j a ψ x = ψ (QuotientAddGroup.mk' (N a) x))
    {ρ loLoss hi τ : ℝ} (hρ : 0 ≤ ρ) (hb : 0 ≤ loLoss) (hhi : 0 ≤ hi) (hτ : 0 ≤ τ)
    (hbudget : h + d ≤ budget)
    (hlo : ∀ u ∈ R, ρ * (1 - loLoss) ≤ RetainedFiberInputs.density (A u))
    (hupper : ∀ u, RetainedFiberInputs.density (A u) ≤ hi)
    (hbad : ∀ u ∉ R, A u = ∅)
    (hchart : ∀ a, ((labels φ Ω a).erase 0) ⊆ (Finset.univ.erase 0).map (j a))
    (hsub : ∀ a, h + finrank K (lineSpan a) ≤ budget → ∀ u ∈ R, ∀ v : V ⧸ N a,
      (AffineFiberEnergy.fiberSize (A u) (QuotientAddGroup.mk' (N a)) v : ℝ) /
        (Fintype.card (N a) : ℝ) ≤ ρ * (1 + ((h + finrank K (lineSpan a) : ℕ) : ℝ) * τ)) :
    ∀ a, 0 < sampleLaw pool d (start : State K E) a → ∀ u,
      RetainedFiberInputs.spectrumMass (A u) ((labels φ Ω a).erase 0) ≤
        hi * (ρ * (((h + d : ℕ) : ℝ) * τ + loLoss)) := by
  intro a ha u
  have hcard := (QuotientDrawWitnesses.support pool a d ha).2
  have hrank : finrank K (lineSpan a) ≤ d := by
    rw [← hcard]
    exact finrank_span_finset_le_card (R := K) a
  have hnat := Nat.add_le_add_left hrank h
  have hrc : ((h + finrank K (lineSpan a) : ℕ) : ℝ) ≤ ((h + d : ℕ) : ℝ) := by
    exact_mod_cast hnat
  have hlimit : ρ * (1 + ((h + finrank K (lineSpan a) : ℕ) : ℝ) * τ) ≤
      ρ * (1 + ((h + d : ℕ) : ℝ) * τ) :=
    mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_mul_of_nonneg_right hrc hτ) 1) hρ
  have hnon : 0 ≤ ρ * (((h + d : ℕ) : ℝ) * τ + loLoss) := by positivity
  by_cases hu : u ∈ R
  · let μ := RetainedFiberInputs.density (A u)
    have hμ : 0 ≤ μ := by unfold μ RetainedFiberInputs.density; positivity
    have hc : ρ * (1 + ((h + d : ℕ) : ℝ) * τ) - μ ≤
        ρ * (((h + d : ℕ) : ℝ) * τ + loLoss) := by
      have hl := hlo u hu
      change ρ * (1 - loLoss) ≤ μ at hl
      linarith only [hl]
    calc
      _ ≤ μ * (ρ * (1 + ((h + d : ℕ) : ℝ) * τ) - μ) :=
        selected_coset_cap (A u) (N a) _ (j a) (hj a) (hchart a) _
          (fun v => (hsub a (hnat.trans hbudget) u hu v).trans hlimit)
      _ ≤ μ * (ρ * (((h + d : ℕ) : ℝ) * τ + loLoss)) := mul_le_mul_of_nonneg_left hc hμ
      _ ≤ _ := mul_le_mul_of_nonneg_right (hupper u) hnon
  · rw [hbad u hu]
    simpa [RetainedFiberInputs.spectrumMass, FourierRemoval.fourier] using
      mul_nonneg hhi hnon

#print axioms selected_coset_cap
#print axioms supported_raw_cap
end SupportedSpanCeiling

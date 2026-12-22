import OriginalCutoffBudget
import SamePoolContradiction

/-! Use the canonical original-density cutoff in the finite same-pool
contradiction. No independent retained-density or deletion-mass hypothesis
is needed. The structure and finite scale margins are still explicit. -/

open Module FrequencyAnnihilator QuotientFrequencyChart OriginalSliceEnergy
open scoped Classical
noncomputable section

namespace CutoffSamePoolGap

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
local notation "K" => ZMod 3
variable {ι I : Type*} [Fintype ι] [Fintype I] [Nonempty I]
local notation "X" => ι → K

open SamePoolContradiction

def fiberCeiling (H : Submodule K X) (A : Finset X) (τ : ℝ) : ℝ :=
  QuotientDensityCeiling.density A * (1 + (finrank K H : ℝ) * τ)

def deletionBudget (H : Submodule K X) (A : Finset X) (b τ : ℝ) : ℝ :=
  let ε := (finrank K H : ℝ) * τ
  (ε / (ε + b)) * (QuotientDensityCeiling.density A * (1 - b))

set_option maxHeartbeats 1800000 in
theorem no_data_at_cutoff (H B : Submodule K X) (hB : IsCompl B (fineSpace H))
    [Fintype B] [Fintype (fineSpace H)] [Fintype (X ⧸ H)]
    (A : Finset X) (S : Finset X) (piece : X → Finset X)
    (d m L budget : ℕ) {s t b τ η q : ℝ}
    (ht : 4 ≤ t) (hd : (d : ℝ) ≤ t ^ 4) (hm : 0 < m) (hdpos : 0 < d) (hL : 0 < L) (hs : 0 < s)
    (hb : 0 < b) (hbHalf : b ≤ 1 / 2) (hτ : 0 ≤ τ) (hη : 0 ≤ η) (hq : 0 < q)
    (hbudget₁ : finrank K H + 1 ≤ budget) (hbudget : finrank K H + d ≤ budget)
    (hdis : (S : Set X).PairwiseDisjoint piece)
    (hsize : ∀ i ∈ S, 2 * m ≤ (piece i).card)
    (hlarge : ∀ i ∈ S, ∀ x ∈ piece i, 2 * s ≤ ‖FourierRemoval.fourier A (ambientChar x)‖)
    (hsparse : ∀ W : Submodule K X, H ≤ W → finrank K W ≤ d + d + finrank K H →
      (S.filter (· ∈ W)).card ≤ finrank K W * L)
    (hlabel : ∀ i ∈ S, ∀ x ∈ piece i, H.mkQ x = H.mkQ i)
    (hroom : ((((finrank K H + 1) * L : ℕ) : ℝ) *
      ((d : ℝ) + 1 + (((d + d + finrank K H) * L : ℕ) : ℝ) * t ^ 7) ≤
      (S.card : ℝ) - deletionBudget H A b τ / ((m : ℝ) * s ^ 2) - ((finrank K H * L : ℕ) : ℝ)))
    (hno : ∀ N : Submodule K X, finrank K (X ⧸ N) ≤ budget → ∀ x,
      affineDensity A N x ≤ QuotientDensityCeiling.density A *
        (1 + (finrank K (X ⧸ N) : ℝ) * τ))
    (hρ : 0 < QuotientDensityCeiling.density A)
    (hhiHalf : fiberCeiling H A τ ≤ 1 / 2)
    (hpt : 4 * QuotientDensityCeiling.density A *
      (((finrank K H + 1 : ℕ) : ℝ) * τ + b) ^ 2 ≤ 1 / t ^ 17)
    (hdiag : 4 * fiberCeiling H A τ * (((finrank K H + d : ℕ) : ℝ) * τ + b) ≤
      (Fintype.card I : ℝ) / t ^ 20)
    (henergy :
      let hi := fiberCeiling H A τ
      let C := hi * (QuotientDensityCeiling.density A * (((finrank K H + d : ℕ) : ℝ) * τ + b))
      q * hi < C ∧ q * hi + η * (C - q * hi) ≤ ((d : ℝ) * (m : ℝ)) * s ^ 2)
    (hηq : 1 / t ^ 9 ≤ η * q) : False := by
  let σ := splitting H B hB
  let ρ := QuotientDensityCeiling.density A
  let R := OriginalFiberDeficit.kept σ.toEquiv A (ρ * b)
  have hbase : finrank K H ≤ budget := (Nat.le_add_right _ _).trans hbudget
  obtain ⟨hlo, hhi, _, hmass⟩ :=
    OriginalCutoffBudget.cutoff_from_original H B hB A budget hb hbHalf hτ hbase hρ hno
  have hpos : 0 < fiberCeiling H A τ := by
    unfold fiberCeiling
    have he : 0 ≤ (finrank K H : ℝ) * τ := by positivity
    exact mul_pos hρ (by linarith only [he])
  exact no_shared_data (I := I) H B hB A R S piece d m L budget ht hd hm hdpos hL hs hb.le
    hpos.le hτ hη hq hbudget₁ hbudget hdis hsize hlarge hsparse hlabel hmass hroom
    hno hρ (fun u hu => (hlo u hu).1) (fun u hu => (hlo u hu).2)
    hhi hhiHalf hpt hdiag hpos henergy hηq

#print axioms no_data_at_cutoff
end CutoffSamePoolGap

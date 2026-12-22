import OriginalSliceEnergy
import OriginalFiberDeficit

/-! The same relative cutoff supplies the good-fiber density window and the
ambient deletion budget in the finite contradiction. -/

open Module FrequencyAnnihilator QuotientFrequencyChart OriginalSliceEnergy
open scoped Classical BigOperators
noncomputable section

namespace OriginalCutoffBudget

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
local notation "K" => ZMod 3
variable {ι : Type*} [Fintype ι]
local notation "X" => ι → K

theorem fiber_codim (H : Submodule K X) :
    finrank K (X ⧸ fineSpace H) = finrank K H := by
  have ha := (fineSpace H).finrank_quotient_add_finrank
  have hb := LinearMap.BilinForm.finrank_orthogonal
    (dot_nondegenerate (ι := ι)) H
  change finrank K (fineSpace H) = finrank K X - finrank K H at hb
  have hc := Submodule.finrank_le H
  omega

set_option maxHeartbeats 800000 in
theorem original_fiber_density (H B : Submodule K X) (hB : IsCompl B (fineSpace H))
    [Fintype (fineSpace H)] (A : Finset X) (u : B) :
    DeletedFiberDensity.density (splitting H B hB).toEquiv A u =
      affineDensity A (fineSpace H) (splitting H B hB (u,0)) := by
  let σ := splitting H B hB
  let S := DeletedFiberDensity.slice σ.toEquiv A u
  let j : fineSpace H ↪ X :=
    ⟨fun v => σ (u,v), fun v w hv => congrArg Prod.snd (σ.injective hv)⟩
  have hS (v : fineSpace H) : v ∈ S ↔ σ (u,v) ∈ A := by
    change v ∈ DeletedFiberDensity.slice σ.toEquiv A u ↔ _
    unfold DeletedFiberDensity.slice
    exact (@Finset.mem_filter _ _ (fun w =>
      @Finset.decidableMem X (Classical.decEq X) (σ (u,w)) A) _ _).trans
      (by simp only [Finset.mem_univ, true_and, LinearEquiv.coe_toEquiv])
  have hs (v : fineSpace H) : σ (u,v) - σ (u,0) = (v : X) := by
    rw [← map_sub]
    change σ (u - u, v - 0) = _
    rw [sub_self, sub_zero]
    change (↑(0 : B) : X) + ↑v = ↑v
    simp
  have hmap : S.map j = A.filter (fun x => x - σ (u,0) ∈ fineSpace H) := by
    ext x
    constructor
    · intro hx
      obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hx
      refine Finset.mem_filter.mpr ⟨(hS v).1 hv, ?_⟩
      change σ (u,v) - σ (u,0) ∈ fineSpace H
      rw [hs]
      exact v.property
    · intro hx
      obtain ⟨hA, hH⟩ := Finset.mem_filter.mp hx
      let v : fineSpace H := ⟨x - σ (u,0), hH⟩
      have he : σ (u,v) = x := by
        have hh := hs v
        change σ (u,v) - σ (u,0) = x - σ (u,0) at hh
        simpa only [sub_add_cancel] using congrArg (fun z : X => z + σ (u,0)) hh
      exact Finset.mem_map.mpr ⟨v, (hS v).2 (he.symm ▸ hA), he⟩
  have hcard : S.card = (A.filter (fun x => x - σ (u,0) ∈ fineSpace H)).card := by
    rw [← hmap, Finset.card_map]
  have hden : Nat.card (fineSpace H) = Fintype.card (fineSpace H) :=
    Nat.card_eq_fintype_card
  unfold affineDensity
  change (S.card : ℝ) / _ = _ / _
  rw [hcard, hden]

set_option maxHeartbeats 900000 in
theorem cutoff_from_original (H B : Submodule K X) (hB : IsCompl B (fineSpace H))
    [Fintype B] [Fintype (fineSpace H)] (A : Finset X) (budget : ℕ) {b τ : ℝ}
    (hb : 0 < b) (hbHalf : b ≤ 1 / 2) (hτ : 0 ≤ τ)
    (hbudget : finrank K H ≤ budget) (hρ : 0 < QuotientDensityCeiling.density A)
    (hno : ∀ N : Submodule K X, finrank K (X ⧸ N) ≤ budget → ∀ x,
      affineDensity A N x ≤ QuotientDensityCeiling.density A *
        (1 + (finrank K (X ⧸ N) : ℝ) * τ)) :
    let σ := splitting H B hB
    let ρ := QuotientDensityCeiling.density A
    let ε := (finrank K H : ℝ) * τ
    let R := OriginalFiberDeficit.kept σ.toEquiv A (ρ * b)
    let hi := ρ * (1 + ε)
    let F := retained H B hB A R
    (∀ u ∈ R, ρ * (1 - b) ≤ RetainedFiberInputs.density (F u) ∧
      ρ / 2 ≤ RetainedFiberInputs.density (F u)) ∧
    (∀ u, RetainedFiberInputs.density (F u) ≤ hi) ∧
    ((@SDiff.sdiff (Finset B) (@Finset.instSDiff B (Classical.decEq B)) Finset.univ R).card : ℝ) ≤
      (ε / (ε + b)) * (Fintype.card B : ℝ) ∧
    OriginalFiberDeficit.originalDensity
      (BadFiberSpectralSurvival.removed A (DeletedFiberDensity.coarse σ.toEquiv) R) ≤
      (ε / (ε + b)) * (ρ * (1 - b)) := by
  let σ := splitting H B hB
  let ρ := QuotientDensityCeiling.density A
  let ε := (finrank K H : ℝ) * τ
  let R := OriginalFiberDeficit.kept σ.toEquiv A (ρ * b)
  have hε : 0 ≤ ε := by positivity
  have horig (u : B) : DeletedFiberDensity.density σ.toEquiv A u ≤ ρ * (1 + ε) := by
    rw [original_fiber_density H B hB]
    have hh := hno (fineSpace H) (by rwa [fiber_codim H]) (σ (u,0))
    rwa [fiber_codim H] at hh
  have hkeep (u : B) (hu : u ∈ R) :
      RetainedFiberInputs.density (retained H B hB A R u) =
        DeletedFiberDensity.density σ.toEquiv A u := by
    rw [retained, if_pos hu]
    rfl
  have hρ₀ : 0 < OriginalFiberDeficit.originalDensity A := hρ
  have hbad := OriginalFiberDeficit.relative_budget σ.toEquiv A
    (ε := ε) (τ := b) hρ₀ hε hb (by linarith only [hbHalf]) horig
  refine ⟨?_, ?_, hbad.1, hbad.2⟩
  · intro u hu
    have hfloor : ρ - ρ * b < DeletedFiberDensity.density σ.toEquiv A u :=
      (Finset.mem_filter.mp hu).2
    rw [hkeep u hu]
    refine ⟨by linarith only [hfloor], ?_⟩
    have he := mul_le_mul_of_nonneg_left hbHalf hρ.le
    linarith only [hfloor, he]
  · intro u
    by_cases hu : u ∈ R
    · rw [hkeep u hu]
      exact horig u
    · rw [retained, if_neg hu]
      have hz : RetainedFiberInputs.density (∅ : Finset (fineSpace H)) = 0 := by
        simp [RetainedFiberInputs.density]
      rw [hz]
      exact mul_nonneg hρ.le (by linarith only [hε])

#print axioms original_fiber_density
#print axioms cutoff_from_original
end OriginalCutoffBudget

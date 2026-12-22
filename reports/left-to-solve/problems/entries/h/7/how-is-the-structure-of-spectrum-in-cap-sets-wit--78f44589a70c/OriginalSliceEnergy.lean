import SampledSpanQuotient
import SupportedSpanCeiling

/-! The original affine density hypothesis applies to the exact sampled
subfibers. Whole-fiber deletion changes none of the retained slice counts. -/

open Module FrequencyAnnihilator QuotientFrequencyChart SampledSpanQuotient
open TwoListSpanSampling TwoDrawFamilyBridge FourierOverlapPayoff ConcreteFourierGap
open scoped Classical
noncomputable section

namespace OriginalSliceEnergy

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
local notation "K" => ZMod 3

variable {ι : Type*} [Fintype ι]
local notation "X" => ι → K

def affineDensity (A : Finset X) (N : Submodule K X) (x : X) : ℝ :=
  ((A.filter (fun y => y - x ∈ N)).card : ℝ) / (Nat.card N : ℝ)

def retained (H B : Submodule K X) (hB : IsCompl B (fineSpace H))
    [Fintype (fineSpace H)] (A : Finset X) (R : Finset B) (u : B) :
    Finset (fineSpace H) :=
  if u ∈ R then sourceFibers (splitting H B hB) A u else ∅

set_option maxHeartbeats 800000 in
theorem subfiber_density (H B : Submodule K X) (hB : IsCompl B (fineSpace H))
    [Fintype (fineSpace H)] (A : Finset X) (W : Submodule K (X ⧸ H))
    [Fintype (localDir H W)] (R : Finset B) (u : B) (hu : u ∈ R)
    (w : fineSpace H) :
    (AffineFiberEnergy.fiberSize (retained H B hB A R u)
      (QuotientAddGroup.mk' (localDir H W).toAddSubgroup)
      (QuotientAddGroup.mk' (localDir H W).toAddSubgroup w) : ℝ) /
        (Fintype.card (localDir H W) : ℝ) =
    affineDensity A (sliceDir H W) (splitting H B hB (u,w)) := by
  let σ := splitting H B hB
  let j : fineSpace H ↪ X :=
    ⟨fun v => σ (u,v), fun v w hv => congrArg Prod.snd (σ.injective hv)⟩
  let π := QuotientAddGroup.mk' (localDir H W).toAddSubgroup
  let S := @Finset.filter (fineSpace H) (fun v => π v = π w)
    (fun v => Classical.propDecidable (π v = π w)) (retained H B hB A R u)
  have hS (v : fineSpace H) : v ∈ S ↔ v ∈ retained H B hB A R u ∧ π v = π w :=
    @Finset.mem_filter _ (fun x => π x = π w) (fun x => Classical.propDecidable (π x = π w)) _ _
  have hmap : S.map j = A.filter (fun y => y - σ (u,w) ∈ sliceDir H W) := by
    ext y
    constructor
    · intro hy
      obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hy
      obtain ⟨hA, hq⟩ := (hS v).mp hv
      have hm : σ (u,v) ∈ A := by simpa [retained, hu, sourceFibers, σ] using hA
      exact Finset.mem_filter.mpr ⟨hm, (same_affine_slice H B hB W u v w).1 hq⟩
    · intro hy
      obtain ⟨hA, hN⟩ := Finset.mem_filter.mp hy
      let z : fineSpace H := ⟨y - σ (u,w), slice_in_fiber H W hN⟩
      let v := w + z
      have he : σ (u,v) = y := by
        have hs : σ (0,z) = y - σ (u,w) := by
          change (↑(0 : B) : X) + (y - σ (u,w)) = _
          simp
        calc
          _ = σ ((u,w) + (0,z)) := by simp [v]
          _ = σ (u,w) + σ (0,z) := map_add σ _ _
          _ = y := by rw [hs]; abel
      have hmem : v ∈ retained H B hB A R u := by
        simpa [retained, hu, sourceFibers] using (he.symm ▸ hA : σ (u,v) ∈ A)
      have hq : π v = π w := (same_affine_slice H B hB W u v w).2 (by rwa [he])
      exact Finset.mem_map.mpr ⟨v, (hS v).mpr ⟨hmem, hq⟩, he⟩
  have hcard : S.card = (A.filter (fun y => y - σ (u,w) ∈ sliceDir H W)).card := by
    rw [← hmap, Finset.card_map]
  have hden : Fintype.card (localDir H W) = Nat.card (sliceDir H W) := by
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_congr
      (Submodule.comapSubtypeEquivOfLe (slice_in_fiber H W)).toEquiv
  unfold AffineFiberEnergy.fiberSize
  change (S.card : ℝ) / _ = _
  unfold affineDensity
  rw [hden, hcard]

set_option maxHeartbeats 1000000 in
theorem raw_cap_from_original (H B : Submodule K X) (hB : IsCompl B (fineSpace H))
    [Fintype (fineSpace H)] (A : Finset X) (R : Finset B)
    (Ω pool : Finset (X ⧸ H)) (d budget : ℕ) {b hi τ : ℝ}
    (hb : 0 ≤ b) (hhi : 0 ≤ hi) (hτ : 0 ≤ τ) (hbudget : finrank K H + d ≤ budget)
    (hlo : ∀ u ∈ R, QuotientDensityCeiling.density A * (1 - b) ≤
      RetainedFiberInputs.density (retained H B hB A R u))
    (hupper : ∀ u, RetainedFiberInputs.density (retained H B hB A R u) ≤ hi)
    (hno : ∀ N : Submodule K X, finrank K (X ⧸ N) ≤ budget → ∀ x,
      affineDensity A N x ≤ QuotientDensityCeiling.density A *
        (1 + (finrank K (X ⧸ N) : ℝ) * τ)) :
    ∀ a, 0 < sampleLaw pool d (start : State K (X ⧸ H)) a → ∀ u,
      RetainedFiberInputs.spectrumMass (retained H B hB A R u)
        ((labels (label H B hB) Ω a).erase 0) ≤
      hi * (QuotientDensityCeiling.density A *
        (((finrank K H + d : ℕ) : ℝ) * τ + b)) := by
  let N (a : Finset (X ⧸ H)) := (localDir H (lineSpan a)).toAddSubgroup
  letI : ∀ a, Fintype (N a) := fun _ => Fintype.ofFinite _
  letI : ∀ a, Fintype (fineSpace H ⧸ N a) := fun _ => Fintype.ofFinite _
  apply SupportedSpanCeiling.supported_raw_cap _ R _ Ω pool d (finrank K H) budget N
    (fun a => restrictChar H (lineSpan a))
    (fun _ _ _ => rfl) (by unfold QuotientDensityCeiling.density; positivity)
    hb hhi hτ hbudget hlo hupper
  · intro u hu
    simp [retained, hu]
  · exact selected_labels_fit H B hB Ω
  · intro a ha u hu v
    obtain ⟨w, rfl⟩ := QuotientAddGroup.mk_surjective v
    letI : Fintype (localDir H (lineSpan a)) := inferInstanceAs (Fintype (N a))
    have hc := ambient_codim H (lineSpan a)
    have hsource := hno (sliceDir H (lineSpan a))
      (by rw [hc]; exact ha) (splitting H B hB (u,w))
    rw [hc] at hsource
    exact (subfiber_density H B hB A (lineSpan a) R u hu w).le.trans hsource

#print axioms subfiber_density
#print axioms raw_cap_from_original
end OriginalSliceEnergy

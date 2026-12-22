import PaperSpectrumStructure
import LocalLabelSpectrum

/-! Use the rank-local packing estimate as an input to the checked cutoff.
The original pieces and their original magnitude witnesses are unchanged. -/

open Module PaperSpectrumStructure
open scoped Classical

noncomputable section
namespace SpectrumCutoffHandoff
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
local notation "K" => ZMod 3
variable {ι : Type*} [Fintype ι]
local notation "X" => ι → K
local notation "N" => (Fintype.card ι : ℝ)
local notation "dens" => QuotientDensityCeiling.density

/-- Only the disjoint pieces, without any label sparsity hypothesis. -/
structure Pieces (A : Finset X) (Cs Cp f : ℝ) where
  H : Submodule K X
  labels : Finset X
  offsets : X → Finset X
  rank_bound : (finrank K H : ℝ) ≤ Cp * Real.rpow N f
  label_count : N ^ 2 / (Cp * Real.rpow N f) ≤ (labels.card : ℝ)
  offsets_in : ∀ i ∈ labels, ∀ y ∈ offsets i, y ∈ H
  offset_count : ∀ i ∈ labels, N / (Cp * Real.rpow N f) ≤ ((offsets i).card : ℝ)
  disjoint : (labels : Set X).PairwiseDisjoint (fun i => translate i (offsets i))
  in_spectrum : ∀ i ∈ labels, ∀ x ∈ translate i (offsets i), x ∈ spectrum A Cs

/-- One explicit cutoff constant, kept separate from the original spectrum threshold. -/
def cutoffConstant (Cs Cd Cp : ℝ) : ℝ :=
  max 1 (max Cs (max Cd (max Cp (20 * Cs ^ 2 * Cd ^ 2 * Cp))))

theorem cutoffConstant_bounds (Cs Cd Cp : ℝ) :
    1 ≤ cutoffConstant Cs Cd Cp ∧ Cs ≤ cutoffConstant Cs Cd Cp ∧
    Cd ≤ cutoffConstant Cs Cd Cp ∧ Cp ≤ cutoffConstant Cs Cd Cp ∧
    20 * Cs ^ 2 * Cd ^ 2 * Cp ≤ cutoffConstant Cs Cd Cp := by
  unfold cutoffConstant
  exact ⟨le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _),
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)),
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))),
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))⟩

theorem Pieces.to_cutoff {A : Finset X} {Cs Cd Cp e f : ℝ}
    (T : Pieces A Cs Cp f) (hN : 1 ≤ N)
    (hCs : 0 < Cs) (hCd : 0 < Cd) (hCp : 0 < Cp) (he : 0 ≤ e)
    (hlo : LargeAt A Cd e) (hno : NoStrongIncrements A) :
    Nonempty (Conclusion A (cutoffConstant Cs Cd Cp) (f + 2 * e)) := by
  let C := cutoffConstant Cs Cd Cp
  have hN₀ : 0 < N := lt_of_lt_of_le zero_lt_one hN
  obtain ⟨hC, hCsC, _, hCpC, hmult⟩ := cutoffConstant_bounds Cs Cd Cp
  have hC₀ : 0 < C := lt_of_lt_of_le zero_lt_one hC
  have hF := Real.rpow_pos_of_pos hN₀ f
  have hFF := Real.rpow_pos_of_pos hN₀ (f + 2 * e)
  have hpower : Real.rpow N f ≤ Real.rpow N (f + 2 * e) := by
    apply Real.rpow_le_rpow_of_exponent_le hN
    linarith
  have hwidth : Cp * Real.rpow N f ≤ C * Real.rpow N (f + 2 * e) :=
    mul_le_mul hCpC hpower hF.le hC₀.le
  have widen (r : ℝ) (hr : 0 ≤ r) :
      r / (C * Real.rpow N (f + 2 * e)) ≤ r / (Cp * Real.rpow N f) :=
    div_le_div_of_nonneg_left hr (mul_pos hCp hF) hwidth
  have hmem : ∀ i ∈ T.labels, translate i (T.offsets i) ⊆
      SmallSubspaceSpectrum.ambientSpectrum A Cs := by
    intro i hi x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, T.in_spectrum i hi x hx⟩
  have hsparse := LocalLabelSpectrum.source_multiplier A T.H T.labels T.offsets
    ⌊N / 2⌋₊ hCs hCd hCp hN₀ hlo hno T.offsets_in T.offset_count T.disjoint hmem
  refine ⟨{
    H := T.H
    labels := T.labels
    offsets := T.offsets
    rank_bound := T.rank_bound.trans hwidth
    label_count := (widen _ (sq_nonneg _)).trans T.label_count
    offsets_in := T.offsets_in
    offset_count := fun i hi => (widen _ hN₀.le).trans (T.offset_count i hi)
    disjoint := T.disjoint
    in_spectrum := ?_
    sparse := ?_ }⟩
  · intro i hi x hx
    obtain ⟨hnz, hlarge⟩ := T.in_spectrum i hi x hx
    exact ⟨hnz, (div_le_div_of_nonneg_left (sq_nonneg (dens A)) hCs hCsC).trans hlarge⟩
  · intro W hHW hW
    exact (hsparse W hHW hW).trans
      (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hmult hFF.le) (Nat.cast_nonneg _))

/-- The widened exponent must still fit the small-exponent cutoff. No new
spectrum points, sparsity assumption, or whole-space bound is used. -/
theorem Pieces.contradict_original {A : Finset X} {v Cs Cd Cp e f : ℝ}
    (T : Pieces A Cs Cp f)
    (hN : v ^ 576 = N) (hv200 : 200 ≤ v ^ 2)
    (hvC : 4 * cutoffConstant Cs Cd Cp ^ 2 ≤ v)
    (hCs : 0 < Cs) (hCd : 0 < Cd) (hCp : 0 < Cp) (he : 0 ≤ e)
    (hef : f + 2 * e ≤ 1 / 576) (hefit : e ≤ 1 / 576)
    (hlo : LargeAt A Cd e)
    (hhi : dens A ≤ cutoffConstant Cs Cd Cp / N)
    (hno : NoStrongIncrements A) : False := by
  let C := cutoffConstant Cs Cd Cp
  obtain ⟨hC, _, hCdC, _, _⟩ := cutoffConstant_bounds Cs Cd Cp
  have hv : 1 ≤ v := by
    change 4 * C ^ 2 ≤ v at hvC
    have hC2 : 1 ≤ C ^ 2 := one_le_pow₀ hC
    linarith only [hC2, hvC]
  have hN₁ : 1 ≤ N := by rw [← hN]; exact one_le_pow₀ hv
  obtain ⟨P⟩ := T.to_cutoff hN₁ hCs hCd hCp he hlo hno
  have hN₀ : 0 < N := lt_of_lt_of_le zero_lt_one hN₁
  have hE : 0 < Real.rpow N e := Real.rpow_pos_of_pos hN₀ _
  have hden : Cd * N * Real.rpow N e ≤ C * N * Real.rpow N e :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCdC hN₀.le) hE.le
  have hlo' : LargeAt A C e :=
    (one_div_le_one_div_of_le (mul_pos (mul_pos hCd hN₀) hE) hden).trans hlo
  exact P.contradicts_cutoff hN hv200 hC hvC hefit hef hlo' hhi hno

/-- A convenient sufficient range for both input losses. -/
theorem losses_fit {e f : ℝ} (he : e ≤ 1 / 1728) (hf : f ≤ 1 / 1728) :
    e ≤ 1 / 576 ∧ f + 2 * e ≤ 1 / 576 := by
  constructor <;> linarith

#print axioms Pieces.to_cutoff
#print axioms Pieces.contradict_original
#print axioms losses_fit
end SpectrumCutoffHandoff
end

import FrequencyAnnihilator
import QuotientDensityCeiling
import FourierRemoval
import Mathlib.Tactic.FieldSimp

/-! Proposition 3.3's small-subspace estimate using the original affine
cosets. No deletion, cap-set identity, or large-spectrum decomposition
is assumed. The slope and magnitude threshold are explicit. -/

open Module FrequencyAnnihilator QuotientFrequencyChart
open scoped BigOperators Classical

namespace SmallSubspaceSpectrum
noncomputable section
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
local notation "K" => ZMod 3
variable {ι : Type*} [Fintype ι]
local notation "X" => ι → K
local notation "dens" => QuotientDensityCeiling.density

def ambientCoeff (A : Finset X) (w : X) : ℂ :=
  FourierRemoval.fourier A (charOf (Dot ι w))

/-- The original affine-cell density convention, with no retained-set cutoff. -/
def cosetDensity (A : Finset X) (V : Submodule K X) (x : X) : ℝ :=
  ((A.filter (fun y => y - x ∈ V)).card : ℝ) / (Nat.card V : ℝ)

theorem annihilator_codim (W : Submodule K X) :
    finrank K (X ⧸ fineSpace W) = finrank K W := by
  have h₁ := (fineSpace W).finrank_quotient_add_finrank
  have h₂ := W.finrank_quotient_add_finrank
  have ho := (Dot ι).finrank_orthogonal (dot_nondegenerate (ι := ι)) W
  change finrank K (fineSpace W) = _ at ho
  omega

def descended (W : Submodule K X) (w : W) : (X ⧸ fineSpace W) →ₗ[K] K :=
  (fineSpace W).liftQ (Dot ι w) (fun _ hv => hv w w.property)

def mode (W : Submodule K X) : W ↪ AddChar (X ⧸ fineSpace W) ℂ where
  toFun w := charOf (descended W w)
  inj' := by
    intro w z h
    apply Subtype.ext
    apply dotPair_injective ι
    apply LinearMap.ext
    intro x
    have he := charOf_injective h
    exact congrArg (fun f : (X ⧸ fineSpace W) →ₗ[K] K => f ((fineSpace W).mkQ x)) he

@[simp] theorem mode_zero (W : Submodule K X) : mode W 0 = 0 := by
  change charOf (descended W 0) = 0
  have hz : descended W 0 = 0 := by
    apply (fineSpace W).quot_hom_ext
    intro x
    change (Dot ι (0 : X)) x = 0
    simp
  rw [hz, charOf_zero]

private theorem coeff_eq (W : Submodule K X) [Fintype (X ⧸ fineSpace W)]
    (A : Finset X) (w : W) :
    QuotientDensityCeiling.coeff A
      (QuotientAddGroup.mk' (fineSpace W).toAddSubgroup) (mode W w) =
      ambientCoeff A w := by
  rfl

theorem energy_bound (A : Finset X) (W : Submodule K X) (budget : ℕ) (τ : ℝ)
    (hW : finrank K W ≤ budget)
    (hno : ∀ V : Submodule K X, finrank K (X ⧸ V) ≤ budget → ∀ x,
      cosetDensity A V x ≤ dens A * (1 + (finrank K (X ⧸ V) : ℝ) * τ)) :
    ∑ w ∈ (Finset.univ.erase 0 : Finset W), ‖ambientCoeff A w‖ ^ 2 ≤
      dens A ^ 2 * (finrank K W : ℝ) * τ := by
  classical
  let : Fintype (X ⧸ fineSpace W) := Fintype.ofFinite _
  let q := QuotientAddGroup.mk' (fineSpace W).toAddSubgroup
  have hc (v : X ⧸ fineSpace W) :
      (AffineFiberEnergy.fiberSize A q v : ℝ) / (Fintype.card (fineSpace W) : ℝ) ≤
        dens A * (1 + (finrank K W : ℝ) * τ) := by
    obtain ⟨x, rfl⟩ := (fineSpace W).mkQ_surjective v
    have hx := hno (fineSpace W) (by rwa [annihilator_codim]) x
    rw [annihilator_codim] at hx
    unfold cosetDensity at hx
    rw [Nat.card_eq_fintype_card] at hx
    have hf : (A.filter (fun y => q y = (fineSpace W).mkQ x)) =
        A.filter (fun y => y - x ∈ fineSpace W) := by
      apply Finset.filter_congr
      intro y _
      exact Submodule.Quotient.eq _
    unfold AffineFiberEnergy.fiberSize
    rw [hf]
    exact hx
  have hcap := QuotientDensityCeiling.quotient_dimension_cap
    (fineSpace W).toAddSubgroup A (finrank K W) τ hc
  have hsub : ((Finset.univ.erase 0 : Finset W).map (mode W)) ⊆
      (Finset.univ.erase 0 : Finset (AddChar (X ⧸ fineSpace W) ℂ)) := by
    intro χ hχ
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hχ
    exact Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hw).1
      ((mode W).injective (h.trans (mode_zero W).symm)), Finset.mem_univ _⟩
  calc
    _ = ∑ χ ∈ (Finset.univ.erase 0 : Finset W).map (mode W),
        ‖QuotientDensityCeiling.coeff A q χ‖ ^ 2 := by
        rw [Finset.sum_map]
        simp only [q, coeff_eq]
    _ ≤ QuotientDensityCeiling.energy A q :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
    _ ≤ _ := hcap

def ambientSpectrum (A : Finset X) (C : ℝ) : Finset X :=
  Finset.univ.filter fun x => x ≠ 0 ∧ dens A ^ 2 / C ≤ ‖ambientCoeff A x‖

theorem spectrum_count (A : Finset X) (W : Submodule K X) (budget : ℕ) (τ C : ℝ)
    (hW : finrank K W ≤ budget) (hρ : 0 < dens A) (hC : 0 < C)
    (hno : ∀ V : Submodule K X, finrank K (X ⧸ V) ≤ budget → ∀ x,
      cosetDensity A V x ≤ dens A * (1 + (finrank K (X ⧸ V) : ℝ) * τ)) :
    (((ambientSpectrum A C).filter (· ∈ W)).card : ℝ) ≤
      (finrank K W : ℝ) * (C ^ 2 * τ / dens A ^ 2) := by
  classical
  let s := dens A ^ 2 / C
  let P := (Finset.univ.erase 0 : Finset W).filter fun (w : W) => s ≤ ‖ambientCoeff A w‖
  let emb : W ↪ X := ⟨Subtype.val, Subtype.val_injective⟩
  have he : P.map emb = (ambientSpectrum A C).filter (· ∈ W) := by
    ext x
    simp only [P, ambientSpectrum, Finset.mem_map, Finset.mem_filter, Finset.mem_erase,
      Finset.mem_univ, and_true, true_and, emb, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨w, ⟨hw, hs⟩, rfl⟩
      exact ⟨⟨fun hz => hw (Subtype.ext hz), hs⟩, w.property⟩
    · rintro ⟨⟨hx, hs⟩, hmem⟩
      exact ⟨⟨x, hmem⟩, ⟨fun hz => hx (congrArg Subtype.val hz), hs⟩, rfl⟩
  have hs₀ : 0 < s := div_pos (pow_pos hρ _) hC
  have hbound : (P.card : ℝ) * s ^ 2 ≤ dens A ^ 2 * (finrank K W : ℝ) * τ := by
    calc
      _ = ∑ _w ∈ P, s ^ 2 := by simp [nsmul_eq_mul]
      _ ≤ ∑ w ∈ P, ‖ambientCoeff A w‖ ^ 2 :=
        Finset.sum_le_sum fun w hw => pow_le_pow_left₀ hs₀.le (Finset.mem_filter.mp hw).2 2
      _ ≤ ∑ w ∈ (Finset.univ.erase 0 : Finset W), ‖ambientCoeff A w‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _
      _ ≤ _ := energy_bound A W budget τ hW hno
  rw [← he, Finset.card_map]
  have hid : (dens A ^ 2 * (finrank K W : ℝ) * τ) / s ^ 2 =
      (finrank K W : ℝ) * (C ^ 2 * τ / dens A ^ 2) := by
    dsimp [s]
    field_simp [hρ.ne', hC.ne']
  rw [← hid]
  exact (le_div_iff₀ (pow_pos hs₀ _)).2 hbound

#print axioms energy_bound
#print axioms spectrum_count
end
end SmallSubspaceSpectrum

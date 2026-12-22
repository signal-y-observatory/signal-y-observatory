import SmallSubspaceSpectrum
import LocalSpectrumPacking
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Combine the original affine density ceiling and disjoint spectrum pieces.
The constant in the magnitude threshold, the density lower-bound constant,
and the minimum piece-size constant are independent. -/

open Module SmallSubspaceSpectrum
open scoped Classical

noncomputable section
namespace LocalLabelSpectrum

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
local notation "K" => ZMod 3
variable {ι : Type*} [Fintype ι]
local notation "X" => ι → K
local notation "dens" => QuotientDensityCeiling.density

theorem multiplier_from_envelopes {N ρ Cs Cd E D : ℝ}
    (hN : 0 < N) (hρ : 0 < ρ) (hCd : 0 < Cd) (hE : 0 < E) (hD : 0 < D)
    (hlo : 1 / (Cd * N * E) ≤ ρ) :
    Cs ^ 2 * (20 / N) / ρ ^ 2 ≤
      (20 * Cs ^ 2 * Cd ^ 2 * E ^ 2 * D) * (N / D) := by
  have hinv : 1 / ρ ≤ Cd * N * E := by
    apply (div_le_iff₀ hρ).2
    rw [mul_comm]
    exact (div_le_iff₀ (mul_pos (mul_pos hCd hN) hE)).1 hlo
  calc
    _ = (Cs ^ 2 * (20 / N)) * (1 / ρ) ^ 2 := by ring
    _ ≤ (Cs ^ 2 * (20 / N)) * (Cd * N * E) ^ 2 :=
      mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (one_div_nonneg.mpr hρ.le) hinv 2)
        (mul_nonneg (sq_nonneg _) (div_nonneg (by norm_num) hN.le))
    _ = _ := by field_simp [hN.ne', hD.ne']

/-- No local sparsity assumption is needed: the spectrum count pays for
each entire disjoint translated piece inside the same small subspace. -/
theorem sparse_from_density (A : Finset X) (H : Submodule K X)
    (S : Finset X) (U : X → Finset X) (budget : ℕ) (τ : ℝ)
    {Cs m : ℝ} (hCs : 0 < Cs) (hm : 0 < m) (hρ : 0 < dens A)
    (hno : ∀ V : Submodule K X, finrank K (X ⧸ V) ≤ budget → ∀ x,
      cosetDensity A V x ≤ dens A * (1 + (finrank K (X ⧸ V) : ℝ) * τ))
    (hin : ∀ i ∈ S, ∀ y ∈ U i, y ∈ H)
    (hsize : ∀ i ∈ S, m ≤ ((U i).card : ℝ))
    (hdis : (S : Set X).PairwiseDisjoint
      (fun i => (U i).map (Equiv.addLeft i).toEmbedding))
    (hΔ : ∀ i ∈ S, (U i).map (Equiv.addLeft i).toEmbedding ⊆ ambientSpectrum A Cs) :
    ∀ W : Submodule K X, H ≤ W → finrank K W ≤ budget →
      ((S.filter (· ∈ W)).card : ℝ) ≤
        (finrank K W : ℝ) * ((Cs ^ 2 * τ / dens A ^ 2) / m) :=
  LocalSpectrumPacking.local_sparse_of_spectrum H S (ambientSpectrum A Cs)
    U budget hm hin hsize hdis hΔ
      (fun W _ hW => spectrum_count A W budget τ Cs hW hρ hCs hno)

/-- At slope 20/N, a minimum piece size N/(Cp N^f) and a density lower
bound 1/(Cd N N^e) give the explicit loss f+2e. The threshold Cs is
the one used to certify the pieces, not the widened cutoff constant. -/
theorem source_multiplier (A : Finset X) (H : Submodule K X)
    (S : Finset X) (U : X → Finset X) (budget : ℕ)
    {Cs Cd Cp e f : ℝ} (hCs : 0 < Cs) (hCd : 0 < Cd) (hCp : 0 < Cp)
    (hN : 0 < (Fintype.card ι : ℝ))
    (hlo : 1 / (Cd * (Fintype.card ι : ℝ) * Real.rpow (Fintype.card ι : ℝ) e) ≤ dens A)
    (hno : ∀ V : Submodule K X, finrank K (X ⧸ V) ≤ budget → ∀ x,
      cosetDensity A V x ≤ dens A *
        (1 + (finrank K (X ⧸ V) : ℝ) * (20 / (Fintype.card ι : ℝ))))
    (hin : ∀ i ∈ S, ∀ y ∈ U i, y ∈ H)
    (hsize : ∀ i ∈ S, (Fintype.card ι : ℝ) /
      (Cp * Real.rpow (Fintype.card ι : ℝ) f) ≤ ((U i).card : ℝ))
    (hdis : (S : Set X).PairwiseDisjoint
      (fun i => (U i).map (Equiv.addLeft i).toEmbedding))
    (hΔ : ∀ i ∈ S, (U i).map (Equiv.addLeft i).toEmbedding ⊆ ambientSpectrum A Cs) :
    ∀ W : Submodule K X, H ≤ W → finrank K W ≤ budget →
      ((S.filter (· ∈ W)).card : ℝ) ≤ (finrank K W : ℝ) *
        (20 * Cs ^ 2 * Cd ^ 2 * Cp * Real.rpow (Fintype.card ι : ℝ) (f + 2 * e)) := by
  let N : ℝ := Fintype.card ι
  let E := Real.rpow N e
  let D := Cp * Real.rpow N f
  have hE : 0 < E := Real.rpow_pos_of_pos hN _
  have hD : 0 < D := mul_pos hCp (Real.rpow_pos_of_pos hN _)
  have hρ : 0 < dens A := (one_div_pos.mpr (mul_pos (mul_pos hCd hN) hE)).trans_le hlo
  have hparam := multiplier_from_envelopes (Cs := Cs) hN hρ hCd hE hD hlo
  have hL : 20 * Cs ^ 2 * Cd ^ 2 * E ^ 2 * D =
      20 * Cs ^ 2 * Cd ^ 2 * Cp * Real.rpow N (f + 2 * e) := by
    have hpow : Real.rpow N (f + 2 * e) = Real.rpow N f * E ^ 2 := by
      have hN' : 0 < N := hN
      change N ^ (f + 2 * e) = N ^ f * E ^ 2
      rw [two_mul, Real.rpow_add hN', Real.rpow_add hN']
      simp only [E, pow_two]
      rfl
    rw [hpow]
    dsimp [D]
    ring
  rw [← hL]
  exact LocalSpectrumPacking.local_sparse_at_multiplier H S (ambientSpectrum A Cs)
    U budget (div_pos hN hD) hparam hin hsize hdis hΔ
      (fun W _ hW => spectrum_count A W budget (20/N) Cs hW hρ hCs hno)

#print axioms multiplier_from_envelopes
#print axioms sparse_from_density
#print axioms source_multiplier
end LocalLabelSpectrum
end

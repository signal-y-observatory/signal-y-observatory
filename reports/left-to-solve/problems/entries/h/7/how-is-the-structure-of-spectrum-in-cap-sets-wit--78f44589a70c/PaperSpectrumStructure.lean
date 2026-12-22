import SourceExponentContradiction
import RankBoundedOffsetPool

/-! A quantitative form of the structure conclusion used in Bateman–Katz,
Theorem 7.1. The theorem itself is stated as a proposition, not added
as an axiom. The proved results are the translation to the cutoff
interface at the ranks actually needed by the sampler. -/

open Module FrequencyAnnihilator QuotientFrequencyChart OriginalSliceEnergy
open scoped Classical

namespace PaperSpectrumStructure
noncomputable section

open SamePoolContradiction (ambientChar)
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
local notation "K" => ZMod 3
variable {ι : Type*} [Fintype ι]
local notation "X" => ι → K
local notation "Ddim" => (Fintype.card ι : ℝ)
local notation "dens" => QuotientDensityCeiling.density

def IsCapSet (A : Finset X) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a + b + c = 0 → a = b ∧ b = c

def LargeAt (A : Finset X) (C e : ℝ) : Prop :=
  1 / (C * Ddim * Real.rpow Ddim e) ≤ dens A

def NoStrongIncrements (A : Finset X) : Prop :=
  ∀ W : Submodule K X, finrank K (X ⧸ W) ≤ ⌊Ddim / 2⌋₊ → ∀ x,
    affineDensity A W x ≤ dens A *
      (1 + (finrank K (X ⧸ W) : ℝ) * (20 / Ddim))

/-- The nonzero spectrum in Definition 3.1, with its constant explicit. -/
def spectrum (A : Finset X) (C : ℝ) : Set X :=
  {x | x ≠ 0 ∧ (dens A) ^ 2 / C ≤ ‖FourierRemoval.fourier A (ambientChar x)‖}

def translate (i : X) (U : Finset X) : Finset X :=
  U.map (Equiv.addLeft i).toEmbedding

structure Conclusion (A : Finset X) (C f : ℝ) where
  H : Submodule K X
  labels : Finset X
  offsets : X → Finset X
  rank_bound : (finrank K H : ℝ) ≤ C * Real.rpow Ddim f
  label_count : Ddim ^ 2 / (C * Real.rpow Ddim f) ≤ (labels.card : ℝ)
  offsets_in : ∀ i ∈ labels, ∀ y ∈ offsets i, y ∈ H
  offset_count : ∀ i ∈ labels, Ddim / (C * Real.rpow Ddim f) ≤ ((offsets i).card : ℝ)
  disjoint : (labels : Set X).PairwiseDisjoint (fun i => translate i (offsets i))
  in_spectrum : ∀ i ∈ labels, ∀ x ∈ translate i (offsets i), x ∈ spectrum A C
  sparse : ∀ W : Submodule K X, H ≤ W → finrank K W ≤ ⌊Ddim / 2⌋₊ →
    ((labels.filter (· ∈ W)).card : ℝ) ≤
      (finrank K W : ℝ) * (C * Real.rpow Ddim f)

/-- The sufficient finite statement at fixed exponents and constant.
The lower count bounds are the directions used by Section 8. -/
def StatementAt (e f Cden C : ℝ) (N₀ : ℕ) : Prop :=
  ∀ n : ℕ, N₀ ≤ n → ∀ A : Finset (Fin n → K),
    IsCapSet A → LargeAt A Cden e → NoStrongIncrements A → Nonempty (Conclusion A C f)

/-- A small-exponent formulation of the remaining structure claim,
with the common constants and dimension threshold exposed. -/
def AsymptoticStatement : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ e₀ : ℝ, 0 < e₀ ∧
    ∀ e : ℝ, 0 < e → e ≤ e₀ →
      ∃ f Cden C : ℝ, 0 ≤ f ∧ f ≤ δ ∧ 0 < Cden ∧ Cden ≤ C ∧ 1 ≤ C ∧
        ∃ N₀ : ℕ, StatementAt e f Cden C N₀

theorem Conclusion.piece_count {A : Finset X} {C f : ℝ} (T : Conclusion A C f)
    {i : X} (hi : i ∈ T.labels) :
    Ddim / (C * Real.rpow Ddim f) ≤ ((translate i (T.offsets i)).card : ℝ) := by
  simpa only [translate, Finset.card_map] using T.offset_count i hi

theorem Conclusion.label_eq {A : Finset X} {C f : ℝ} (T : Conclusion A C f)
    {i x : X} (hi : i ∈ T.labels) (hx : x ∈ translate i (T.offsets i)) :
    T.H.mkQ x = T.H.mkQ i := by
  change x ∈ (T.offsets i).map (Equiv.addLeft i).toEmbedding at hx
  obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
  change T.H.mkQ (i + y) = T.H.mkQ i
  have hy0 : T.H.mkQ y = 0 := by
    rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
    exact T.offsets_in i hi y hy
  rw [map_add, hy0, add_zero]

/-- The unrestricted printed sparsity inequality, applied to the
whole space, forces the label count to be at most N times its multiplier. -/
theorem unrestricted_sparsity_cap (S : Finset X) (L : ℝ)
    (hs : ∀ W : Submodule K X, ((S.filter (· ∈ W)).card : ℝ) ≤ (finrank K W : ℝ) * L) :
    (S.card : ℝ) ≤ Ddim * L := by
  simpa only [Submodule.mem_top, Finset.filter_true, finrank_top, Module.finrank_pi] using
    hs (⊤ : Submodule K X)

theorem unrestricted_sparsity_impossible (S : Finset X) {L : ℝ}
    (hN : 0 < Ddim) (hL : 0 < L) (hgap : L ^ 2 < Ddim)
    (hcount : Ddim ^ 2 / L ≤ (S.card : ℝ))
    (hs : ∀ W : Submodule K X, ((S.filter (· ∈ W)).card : ℝ) ≤ (finrank K W : ℝ) * L) :
    False := by
  have h := (div_le_iff₀ hL).mp (hcount.trans (unrestricted_sparsity_cap S L hs))
  have hh : Ddim * Ddim ≤ Ddim * L ^ 2 := by nlinarith only [h]
  exact (not_le_of_gt hgap) ((mul_le_mul_iff_right₀ hN).mp hh)

/-- At the previously audited scales, the unrestricted reading gives
a contradiction before any Fourier estimate or sampled draw is used. -/
theorem unrestricted_at_source_scale (S : Finset X) {v C f : ℝ}
    (hN : v ^ 576 = Ddim) (hC : 1 ≤ C) (hvC : 4 * C ^ 2 ≤ v) (hf : f ≤ 1 / 576)
    (hcount : Ddim ^ 2 / (C * Real.rpow Ddim f) ≤ (S.card : ℝ))
    (hs : ∀ W : Submodule K X, ((S.filter (· ∈ W)).card : ℝ) ≤
      (finrank K W : ℝ) * (C * Real.rpow Ddim f)) :
    False := by
  have hC₀ : 0 < C := by linarith
  have hC2 : 1 ≤ C ^ 2 := one_le_pow₀ hC
  have hv : 1 < v := by linarith
  obtain ⟨hF, hFv⟩ : 0 < Real.rpow Ddim f ∧ Real.rpow Ddim f ≤ v := by
    rw [← hN]
    exact SourceExponentContradiction.small_power hv.le hf
  have hL : 0 < C * Real.rpow Ddim f := mul_pos hC₀ hF
  have hCv : C ≤ v := by nlinarith only [hvC, mul_nonneg hC₀.le (sub_nonneg.mpr hC), hC]
  have hv₀ : 0 < v := by linarith
  have hLle : C * Real.rpow Ddim f ≤ v ^ 2 := by
    rw [pow_two]
    exact mul_le_mul hCv hFv hF.le hv₀.le
  have hgap : (C * Real.rpow Ddim f) ^ 2 < Ddim := by
    calc
      (C * Real.rpow Ddim f) ^ 2 ≤ (v ^ 2) ^ 2 :=
        pow_le_pow_left₀ hL.le hLle _
      _ < v ^ 576 := by
        rw [← pow_mul]
        exact pow_lt_pow_right₀ hv (by norm_num)
      _ = Ddim := hN
  have hpos : 0 < Ddim := by rw [← hN]; exact pow_pos hv₀ _
  exact unrestricted_sparsity_impossible S hpos hL hgap hcount hs

/-- A subset of the translated-piece labels (in particular the
surviving labels after deletion) satisfies the local sampler inputs. -/
theorem Conclusion.local_draw_pool {A : Finset X} {C f : ℝ} (T : Conclusion A C f)
    (J : Finset X) (hJ : J ⊆ T.labels) (d : ℕ) (hd : 0 < d)
    (hr : d + d + finrank K T.H ≤ ⌊Ddim / 2⌋₊) :
    let h := finrank K T.H
    let L := SourceScaleRounding.sparsity (Real.rpow Ddim f) C
    let Q := QuotientOffsetPool.pool T.H.mkQ J
    J.card - h * L ≤ ((h + 1) * L) * Q.card ∧
      ∀ W : Submodule K (X ⧸ T.H), finrank K W ≤ d + d →
        (Q.filter (· ∈ W)).card ≤ (d + d + h) * L := by
  apply RankBoundedOffsetPool.quotient_for_draws T.H J _ d hd
  intro U hHU hU
  exact (Finset.card_le_card (Finset.filter_subset_filter (· ∈ U) hJ)).trans
    (SourceScaleRounding.rounded_sparsity (T.sparse U hHU (hU.trans hr)))

set_option maxHeartbeats 2200000 in
/-- Conditional on the source spectrum structure, the rank-local cutoff
rules out the large set with no strong increments. -/
theorem Conclusion.contradicts_cutoff {A : Finset X} {v C e f : ℝ}
    (T : Conclusion A C f)
    (hN : v ^ 576 = Ddim) (hv200 : 200 ≤ v ^ 2)
    (hC : 1 ≤ C) (hvC : 4 * C ^ 2 ≤ v) (he : e ≤ 1 / 576) (hf : f ≤ 1 / 576)
    (hlo : LargeAt A C e) (hhi : dens A ≤ C / Ddim)
    (hno : NoStrongIncrements A) : False := by
  obtain ⟨B, hB⟩ := FrequencyAnnihilator.has_splitting T.H
  let : Fintype B := Fintype.ofFinite B
  let : Fintype (fineSpace T.H) := Fintype.ofFinite _
  let : Fintype (X ⧸ T.H) := Fintype.ofFinite _
  refine SourceExponentContradiction.no_data_at_small_exponents T.H B hB
    A T.labels (fun i => translate i (T.offsets i))
    hN hv200 hC hvC he hf hlo hhi T.rank_bound T.label_count
    T.disjoint (fun _ hi => T.piece_count hi)
    (fun i hi x hx => (T.in_spectrum i hi x hx).2) ?_
    (fun _ hi _ hx => T.label_eq hi hx) hno
  exact T.sparse

#print axioms Conclusion.contradicts_cutoff
#print axioms Conclusion.piece_count
#print axioms Conclusion.label_eq
#print axioms unrestricted_sparsity_impossible
#print axioms unrestricted_at_source_scale
#print axioms Conclusion.local_draw_pool
end
end PaperSpectrumStructure

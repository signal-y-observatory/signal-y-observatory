import DisjointSpectrumPieces
import RetainedFiberInputs

/-! Convert disjoint retained pieces above a sampled span into distinct spectral witnesses. -/

open scoped BigOperators Classical
noncomputable section

namespace SurvivingSpanBridge

variable {I Γ : Type*} [DecidableEq Γ]

def selected (J : Finset I) (piece : I → Finset Γ) (D : Finset Γ) : Finset Γ :=
  J.biUnion fun i => piece i \ D

theorem selected_card (J : Finset I) (piece : I → Finset Γ) (D : Finset Γ) (m : ℕ)
    (hd : (J : Set I).PairwiseDisjoint piece)
    (hm : ∀ i ∈ J, 2 * m ≤ (piece i).card)
    (hgood : ∀ i ∈ J, i ∉ DisjointSpectrumPieces.failed J piece D) :
    J.card * m ≤ (selected J piece D).card := by
  have hd' : (J : Set I).PairwiseDisjoint (fun i => piece i \ D) :=
    hd.mono_on fun i _ => Finset.sdiff_subset
  rw [selected, Finset.card_biUnion hd']
  calc
    _ = ∑ _ ∈ J, m := (Finset.sum_const_nat (m := m) (fun _ _ => rfl)).symm
    _ ≤ _ := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hh := DisjointSpectrumPieces.retained_majority J piece D hi (hgood i hi)
      have h := hm i hi
      omega

variable {U V : Type*} [AddCommGroup U] [Fintype U] [AddCommGroup V] [Fintype V]
  [DecidableEq V]

/-- Each piece stays over its recorded fine-frequency label, which must be nonzero
and in the chosen span. Distinct pieces, not their entire containing cosets, are disjoint. -/
theorem normalized_good_count (A : U → Finset V) (R : Finset U) (L : Finset (AddChar V ℂ))
    (J : Finset I) (label : I → AddChar V ℂ)
    (piece : I → Finset (AddChar V ℂ × AddChar U ℂ))
    (D : Finset (AddChar V ℂ × AddChar U ℂ)) (m : ℕ)
    (hd : (J : Set I).PairwiseDisjoint piece)
    (hm : ∀ i ∈ J, 2 * m ≤ (piece i).card)
    (hgood : ∀ i ∈ J, i ∉ DisjointSpectrumPieces.failed J piece D)
    (hl : ∀ i ∈ J, label i ∈ L.erase 0)
    (hproj : ∀ i ∈ J, ∀ p ∈ piece i, p.1 = label i)
    {s q lo hi C : ℝ} (hs : 0 ≤ s) (hq : 0 < q)
    (hlo : 0 < lo) (hhi₀ : 0 < hi) (hhi : hi < 1) (ht : q * hi < C)
    (h₁ : ∀ u ∈ R, lo ≤ RetainedFiberInputs.density (A u))
    (h₂ : ∀ u, RetainedFiberInputs.density (A u) ≤ hi)
    (hbad : ∀ u ∉ R, A u = ∅)
    (hC : ∀ u, RetainedFiberInputs.spectrumMass (A u) (L.erase 0) ≤ C)
    (hlarge : ∀ i ∈ J, ∀ p ∈ piece i, p ∉ D →
      s ≤ ‖SpanFiberEnergy.globalCoeff (RetainedFiberInputs.ambientSize U V)
        (RetainedFiberInputs.chart A) p.2 p.1‖) :
    (Fintype.card U : ℝ) * (((J.card : ℝ) * (m : ℝ)) * s ^ 2 - q * hi) /
      (C - q * hi) ≤ ((RetainedFiberInputs.good A R L q).card : ℝ) := by
  let P := selected J piece D
  have hp : P ⊆ L.erase 0 ×ˢ Finset.univ := by
    intro p hz
    obtain ⟨i, hi, hpi⟩ := Finset.mem_biUnion.mp hz
    have hπ := hproj i hi p (Finset.mem_sdiff.mp hpi).1
    exact Finset.mem_product.mpr ⟨hπ.symm ▸ hl i hi, Finset.mem_univ _⟩
  have hP : ∀ p ∈ P, s ≤ ‖SpanFiberEnergy.globalCoeff
      (RetainedFiberInputs.ambientSize U V) (RetainedFiberInputs.chart A) p.2 p.1‖ := by
    intro p hz
    obtain ⟨i, hi, hpi⟩ := Finset.mem_biUnion.mp hz
    obtain ⟨hm₁, hm₂⟩ := Finset.mem_sdiff.mp hpi
    exact hlarge i hi p hm₁ hm₂
  have hc : (J.card : ℝ) * (m : ℝ) ≤ (P.card : ℝ) := by
    exact_mod_cast selected_card J piece D m hd hm hgood
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (sub_le_sub_right (mul_le_mul_of_nonneg_right hc (sq_nonneg s)) _) (Nat.cast_nonneg _))
    (sub_nonneg.mpr ht.le)).trans ?_
  exact RetainedFiberInputs.good_count A R L P hp hs hq hlo hhi₀ hhi ht h₁ h₂ hbad hC hP

end SurvivingSpanBridge

#print axioms SurvivingSpanBridge.selected_card
#print axioms SurvivingSpanBridge.normalized_good_count

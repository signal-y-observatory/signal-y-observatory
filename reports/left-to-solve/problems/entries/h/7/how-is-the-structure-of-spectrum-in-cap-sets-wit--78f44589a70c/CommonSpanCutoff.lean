import CommonBlockHandoff
import SpectrumCutoffHandoff

/-! The integer disjoint-piece construction is fed into the existing
Fourier contradiction at the original spectrum threshold. Rank and
count envelopes are exposed separately from the source hypotheses. -/

namespace CommonSpanCutoff
noncomputable section

open Module PaperSpectrumStructure
open scoped Classical
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
local notation "K" => ZMod 3
variable {ι J : Type*} [Fintype ι]
local notation "X" => ι → K
local notation "n" => (Fintype.card ι : ℕ)
local notation "N" => (Fintype.card ι : ℝ)
local notation "dens" => QuotientDensityCeiling.density

/-- Exact integer budgets become the matching real inequalities used at
the cutoff, without changing the labels, offsets, or threshold. -/
theorem pieces_of_finite (A : Finset X) (Cs Cp f : ℝ)
    (H : Submodule K X) (labels : Finset X) (O : X → Finset X)
    {r b : ℕ} (hN : 0<N) (hCp : 0<Cp)
    (hRank : finrank K H ≤ r) (hr : (r : ℝ) ≤ Cp*Real.rpow N f)
    (hb : (b : ℝ) ≤ Cp*Real.rpow N f)
    (hcount : n^2 ≤ b*labels.card)
    (hpieces : ∀ a ∈ labels, n ≤ b*(O a).card ∧
      (∀ x ∈ O a, x ∈ H) ∧
      SpectrumPieceExtraction.shift a (O a) ⊆ SmallSubspaceSpectrum.ambientSpectrum A Cs)
    (hd : ∀ a ∈ labels, ∀ c ∈ labels, a≠c →
      Disjoint (SpectrumPieceExtraction.shift a (O a)) (SpectrumPieceExtraction.shift c (O c))) :
    ∃ T : SpectrumCutoffHandoff.Pieces A Cs Cp f,
      T.H = H ∧ T.labels = labels ∧ T.offsets = O := by
  have hscale : 0 < Cp*Real.rpow N f := mul_pos hCp (Real.rpow_pos_of_pos hN _)
  let T : SpectrumCutoffHandoff.Pieces A Cs Cp f := {
    H := H
    labels := labels
    offsets := O
    rank_bound := (show (finrank K H : ℝ) ≤ r by exact_mod_cast hRank).trans hr
    label_count := by
      apply (div_le_iff₀ hscale).mpr
      have h : N^2 ≤ (b : ℝ)*(labels.card : ℝ) := by exact_mod_cast hcount
      calc
        _ ≤ (b : ℝ)*(labels.card : ℝ) := h
        _ ≤ (Cp*Real.rpow N f)*(labels.card : ℝ) :=
          mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg _)
        _ = _ := mul_comm _ _
    offsets_in := fun a ha => (hpieces a ha).2.1
    offset_count := by
      intro a ha
      apply (div_le_iff₀ hscale).mpr
      have h : N ≤ (b : ℝ)*((O a).card : ℝ) := by exact_mod_cast (hpieces a ha).1
      calc
        _ ≤ (b : ℝ)*((O a).card : ℝ) := h
        _ ≤ (Cp*Real.rpow N f)*((O a).card : ℝ) :=
          mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg _)
        _ = _ := mul_comm _ _
    disjoint := by
      intro a ha c hc hac
      exact hd a ha c hc hac
    in_spectrum := by
      intro a ha x hx
      exact (Finset.mem_filter.mp ((hpieces a ha).2.2 hx)).2 }
  exact ⟨T,rfl,rfl,rfl⟩

/-- Supply the old cutoff with the actual common-span pieces. The original
second-level membership survives this conversion as an extra witness. -/
theorem assembled_pieces {A : Finset X} {Cs Cp f : ℝ}
    {I : Finset J} {D : Finset X} {u P k : ℕ}
    (C : CommonBlockHandoff.Covers I (SmallSubspaceSpectrum.ambientSpectrum A Cs) D u P k)
    {height B m S Q R U W : ℕ}
    (hI : I.Nonempty) (hN : 0<n) (hA : 0<height) (hk : 0<k) (hU : 0<U) (hW : 0<W)
    (hD : ∀ d ∈ D, m ≤ MixedEnergyGraph.rep (SmallSubspaceSpectrum.ambientSpectrum A Cs) d)
    (hE : PopularDifferenceEnergy.sumEnergy8 (SmallSubspaceSpectrum.ambientSpectrum A Cs) ≤ B*n^15)
    (hm : n*height ≤ B*m) (hu : n^5 ≤ B*height^2*u)
    (hMass : n^3 ≤ S*(I.biUnion C.block).card) (hSP : S*P ≤ W)
    (hOffset : ∀ j ∈ I, n ≤ Q*(C.offset j).card)
    (hDelta : (SmallSubspaceSpectrum.ambientSpectrum A Cs).card ≤ R*n^3)
    (hCenter : (Q*P)*R ≤ W)
    (hLocal : ∀ j ∈ I, (C.center j).card ≤ U)
    (hUI : U*I.card ≤ W*n^2) (hPool : B^7 ≤ W)
    (hCp : 0<Cp)
    (hRankScale : (((2*k+1)*(Nat.log 2 (W*n)+1) : ℕ) : ℝ) ≤ Cp*Real.rpow N f)
    (hSizeScale : ((2*(W+4*W^4)*(W+4*W^4) : ℕ) : ℝ) ≤ Cp*Real.rpow N f) :
    ∃ j ∈ I, ∃ T : SpectrumCutoffHandoff.Pieces A Cs Cp f,
      T.labels ⊆ I.biUnion C.center ∧
      ∀ a ∈ T.labels, T.offsets a ⊆ C.offset j ∧
        T.offsets a ⊆ MixedEnergyGraph.popular D u := by
  obtain ⟨j,hj,H,labels,O,Z,rest,hlabels,hZ,hZmass,hRank,hcount,hpieces,hdis,hrest,hpartition⟩ :=
    CommonBlockHandoff.assemble (F := K) C hI hN hA hk hU hW hD hE hm hu
      hMass hSP hOffset hDelta hCenter hLocal hUI hPool
  have hNreal : 0<N := by exact_mod_cast hN
  obtain ⟨T,hH,hl,hO⟩ := pieces_of_finite A Cs Cp f H labels O hNreal hCp
    hRank.le hRankScale hSizeScale hcount
    (fun a ha => ⟨(hpieces a ha).1,(hpieces a ha).2.2.1,(hpieces a ha).2.2.2.2⟩) hdis
  refine ⟨j,hj,T,?_,?_⟩
  · rwa [hl]
  · rw [hl,hO]
    intro a ha
    exact ⟨(hpieces a ha).2.1,(hpieces a ha).2.2.2.1⟩

/-- One finite implication from the block cover and its explicit source
envelopes to the already checked Fourier contradiction. The block
hypotheses and non-smoothing estimate are not silently assumed true. -/
theorem contradict_from_covers {A : Finset X} {v Cs Cd Cp e f : ℝ}
    {I : Finset J} {D : Finset X} {u P k : ℕ}
    (C : CommonBlockHandoff.Covers I (SmallSubspaceSpectrum.ambientSpectrum A Cs) D u P k)
    {height B m S Q R U W : ℕ}
    (hI : I.Nonempty) (hn : 0<n) (hA : 0<height) (hk : 0<k) (hU : 0<U) (hW : 0<W)
    (hD : ∀ d ∈ D, m ≤ MixedEnergyGraph.rep (SmallSubspaceSpectrum.ambientSpectrum A Cs) d)
    (hE : PopularDifferenceEnergy.sumEnergy8 (SmallSubspaceSpectrum.ambientSpectrum A Cs) ≤ B*n^15)
    (hm : n*height ≤ B*m) (hu : n^5 ≤ B*height^2*u)
    (hMass : n^3 ≤ S*(I.biUnion C.block).card) (hSP : S*P ≤ W)
    (hOffset : ∀ j ∈ I, n ≤ Q*(C.offset j).card)
    (hDelta : (SmallSubspaceSpectrum.ambientSpectrum A Cs).card ≤ R*n^3)
    (hCenter : (Q*P)*R ≤ W)
    (hLocal : ∀ j ∈ I, (C.center j).card ≤ U)
    (hUI : U*I.card ≤ W*n^2) (hPool : B^7 ≤ W)
    (hRankScale : (((2*k+1)*(Nat.log 2 (W*n)+1) : ℕ) : ℝ) ≤ Cp*Real.rpow N f)
    (hSizeScale : ((2*(W+4*W^4)*(W+4*W^4) : ℕ) : ℝ) ≤ Cp*Real.rpow N f)
    (hN : v^576=N) (hv200 : 200 ≤ v^2)
    (hvC : 4*SpectrumCutoffHandoff.cutoffConstant Cs Cd Cp^2 ≤ v)
    (hCs : 0<Cs) (hCd : 0<Cd) (hCp : 0<Cp) (he : 0≤e)
    (hef : f+2*e ≤ 1/576) (hefit : e ≤ 1/576)
    (hlo : LargeAt A Cd e) (hhi : dens A ≤ SpectrumCutoffHandoff.cutoffConstant Cs Cd Cp/N)
    (hno : NoStrongIncrements A) : False := by
  obtain ⟨j,hj,T,hlabels,hmem⟩ := assembled_pieces C hI hn hA hk hU hW hD hE hm hu
    hMass hSP hOffset hDelta hCenter hLocal hUI hPool hCp hRankScale hSizeScale
  exact T.contradict_original hN hv200 hvC hCs hCd hCp he hef hefit hlo hhi hno

#print axioms pieces_of_finite
#print axioms assembled_pieces
#print axioms contradict_from_covers

end
end CommonSpanCutoff

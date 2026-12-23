import SpectrumAssemblyScale
import SpectrumCutoffHandoff

/-! Hand the already assembled pieces to Section 8, at their actual
ambient dimension. No second selection or enlargement of the spectrum
is used. The source and cutoff hypotheses remain explicit. -/

namespace SpectrumAssemblyCutoff
noncomputable section
open scoped Classical
open Module Finset MixedEnergyGraph SpectrumAssemblyScale SpectrumAssembleBlocks
open SpectrumSecondDensity SpectrumUniverseScale SpectrumRankBudget PaperSpectrumStructure
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
local notation "K" => ZMod 3
variable {ι : Type*} [Fintype ι]
local notation "X" => ι → K
local notation "N" => (Fintype.card ι : ℝ)
local notation "dens" => QuotientDensityCeiling.density

theorem comparison_positive {M C η : ℝ} {m m2 : ℕ} (hM : 1≤M) (hη : 0<η) :
    0<comparisonConstant M C η m m2 := by
  have hM0 : 0≤M := by linarith
  have hbase : 1≤densityBase M C m := le_max_left _ _
  have hlocal : 0≤localConstant M C m := by unfold localConstant; linarith
  have hden : 0≤densityConstant M m := by unfold densityConstant; positivity
  have hrel : 0≤relativeConstant2 M C m m2 := by unfold relativeConstant2; positivity
  have hdif : 0≤differenceConstant2 M C m m2 := by unfold differenceConstant2; positivity
  have hlog : 0≤logConstant η := by unfold logConstant; positivity
  unfold comparisonConstant
  positivity

/-- The fields used by the Fourier cutoff are precisely the original
common span, labels and offsets, together with the original block,
popular-pool and partition witnesses. -/
theorem pieces_of_scaled {A P D : Finset X} {J : Finset (Finset X)}
    {Cs M C θ η : ℝ} {m m2 u : ℕ}
    (cov : CommonBlockHandoff.Covers J P D u
      (coverFactor M C (N^θ) m) (differenceFactor M C N θ η m m2))
    (hN : 0<N) (hM : 1≤M) (hη : 0<η)
    (hP : P⊆SmallSubspaceSpectrum.ambientSpectrum A Cs)
    (hs : scaledAssembly (F:=K) J P D M C N θ η m m2 u cov) :
    ∃ j∈J, ∃ T : SpectrumCutoffHandoff.Pieces A Cs
        (comparisonConstant M C η m m2) (98*η),
      ∃ Z rest : Finset X,
      T.labels⊆J.biUnion cov.center ∧ Z⊆J.biUnion cov.covered ∧
      N^3≤commonLoss M C (N^θ) m*(Z.card:ℝ) ∧
      (∀ a∈T.labels,T.offsets a⊆cov.offset j ∧
        T.offsets a⊆popular D u ∧ SpectrumPieceExtraction.shift a (T.offsets a)⊆P) ∧
      (∀ a∈T.labels,Disjoint rest (SpectrumPieceExtraction.shift a (T.offsets a))) ∧
      rest ∪ T.labels.biUnion (fun a=>SpectrumPieceExtraction.shift a (T.offsets a))=Z := by
  obtain ⟨j,hj,V,labels,O,Z,rest,hl,hZ,hMass,hRank,hcount,hpieces,hdis,hrest,hpartition,hr,hc,ho⟩ := hs
  let Cp := comparisonConstant M C η m m2
  have hCp : 0<Cp := comparison_positive hM hη
  have hscale : 0<Cp*N^(98*η) := mul_pos hCp (Real.rpow_pos_of_pos hN _)
  have hc' : N^2≤Cp*N^(98*η)*(labels.card:ℝ) := by simpa using hc
  have ho' : ∀ a∈labels,N≤Cp*N^(98*η)*((O a).card:ℝ) := by
    intro a ha
    simpa using ho a ha
  let T : SpectrumCutoffHandoff.Pieces A Cs Cp (98*η) := {
    H := V
    labels := labels
    offsets := O
    rank_bound := hr
    label_count := (div_le_iff₀ hscale).mpr (by simpa only [mul_comm (labels.card:ℝ)] using hc')
    offsets_in := fun a ha => (hpieces a ha).2.2.1
    offset_count := fun a ha => (div_le_iff₀ hscale).mpr
      (by simpa only [mul_comm ((O a).card:ℝ)] using ho' a ha)
    disjoint := by
      intro a ha b hb hab
      exact hdis a ha b hb hab
    in_spectrum := by
      intro a ha x hx
      exact (Finset.mem_filter.mp (hP ((hpieces a ha).2.2.2.2 hx))).2 }
  exact ⟨j,hj,T,Z,rest,hl,hZ,hMass,
    fun a ha => ⟨(hpieces a ha).2.1,(hpieces a ha).2.2.2.1,(hpieces a ha).2.2.2.2⟩,
    hrest,hpartition⟩

/-- Once the original spectrum and density gates are supplied, the
recovered assembly itself contradicts the original no-increment
hypothesis. This is not a proof of the still-exposed source gates. -/
theorem contradict_scaled {A P D : Finset X} {J : Finset (Finset X)}
    {v Cs Cd M C θ η e : ℝ} {m m2 u : ℕ}
    (cov : CommonBlockHandoff.Covers J P D u
      (coverFactor M C (N^θ) m) (differenceFactor M C N θ η m m2))
    (hN0 : 0<N) (hM : 1≤M) (hη : 0<η)
    (hP : P⊆SmallSubspaceSpectrum.ambientSpectrum A Cs)
    (hs : scaledAssembly (F:=K) J P D M C N θ η m m2 u cov)
    (hN : v^576=N) (hv200 : 200≤v^2)
    (hvC : 4*SpectrumCutoffHandoff.cutoffConstant Cs Cd
      (comparisonConstant M C η m m2)^2≤v)
    (hCs : 0<Cs) (hCd : 0<Cd) (he : 0≤e)
    (hfit : 98*η+2*e≤1/576) (hefit : e≤1/576)
    (hlo : LargeAt A Cd e)
    (hhi : dens A≤SpectrumCutoffHandoff.cutoffConstant Cs Cd
      (comparisonConstant M C η m m2)/N)
    (hno : NoStrongIncrements A) : False := by
  obtain ⟨j,hj,T,Z,rest,hl,hZ,hMass,hmem,hrest,hpart⟩ :=
    pieces_of_scaled cov hN0 hM hη hP hs
  exact T.contradict_original hN hv200 hvC hCs hCd (comparison_positive hM hη)
    he hfit hefit hlo hhi hno

#print axioms comparison_positive
#print axioms pieces_of_scaled
#print axioms contradict_scaled
end
end SpectrumAssemblyCutoff

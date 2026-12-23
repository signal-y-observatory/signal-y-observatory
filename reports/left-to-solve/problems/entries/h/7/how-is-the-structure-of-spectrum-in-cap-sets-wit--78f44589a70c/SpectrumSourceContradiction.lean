import SpectrumSourceTrace

/-! The original source, finite assembly, and Section 8 contradiction
now form one implication. A single explicit dimension threshold
dominates every earlier finite threshold; the choices of exponents
and horizons are made before dimension grows. -/
namespace SpectrumSourceContradiction
noncomputable section
open scoped Classical
open Finset Module MixedEnergyGraph SpectrumAssemblyScale SpectrumAssembleBlocks
open SpectrumSecondDensity SpectrumUniverseScale SpectrumRankBudget
open SpectrumRecoveredScale SpectrumTrimmedOrbit SpectrumComityScale
open SpectrumDenseSelectedBlocks SpectrumLocalSpan SpectrumLocalComity
open SpectrumCommonLabels SpectrumCommonMixedEnergy SpectrumWideSecondLevel
open TernarySpectrumQuotient TernarySpectrumSampling RobustNonSmoothingSource
open PaperSpectrumStructure SpectrumSourceTrace
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
local notation "K" => ZMod 3
variable {ι : Type*} [Fintype ι]
local notation "X" => ι → K
local notation "N" => (Fintype.card ι : ℝ)
local notation "dens" => QuotientDensityCeiling.density

def cutoffRoot (M C η : ℝ) (m m2 : ℕ) : ℝ :=
  max 200 (4*SpectrumCutoffHandoff.cutoffConstant 4 1
    (comparisonConstant M C η m m2)^2)

def commonThreshold (ε θ η : ℝ) (k T m m2 : ℕ) : ℝ :=
  let C := sourceConstant k
  let U := fourthConstant C
  let M := lossConstant T ε C U
  max (sourceThreshold ε k) (max
    (SpectrumOrbitBudget.dimensionThreshold ε C T) (max
    (trimThreshold ε C T) (max
    (diagonalThreshold T ε C U) (max
    (heightThreshold T ε C U) (max
    (budgetThreshold M θ m) (max
    (budgetThreshold (2*M) θ m) (max
    (budgetThreshold (2*auxiliaryConstant M C m) η m2) (max
    (universeConstant M C m) (max
    (spanThreshold M θ m) ((cutoffRoot M C η m m2)^576))))))))))

theorem root_scale {n r : ℝ} (hr : 200≤r) (h : r^576≤n) :
    ∃ v : ℝ, v^576=n ∧ 200≤v^2 ∧ r≤v := by
  have hr0 : 0<r := by linarith
  have hn : 0<n := (pow_pos hr0 576).trans_le h
  let v := n^(1/576:ℝ)
  have hv : 0<v := Real.rpow_pos_of_pos hn _
  have heq : v^576=n := by
    unfold v
    rw [← Real.rpow_mul_natCast hn.le]
    norm_num
  have hrv : r≤v := by
    apply le_of_pow_le_pow_left₀ (by decide : 576≠0) hv.le
    rwa [heq]
  have hv200 : 200≤v := hr.trans hrv
  exact ⟨v,heq,by nlinarith [mul_nonneg (show 0≤v by linarith) (show 0≤v-1 by linarith)],hrv⟩

set_option maxHeartbeats 2000000 in
/-- No additional mathematical assumptions are inserted at the join.
The exact spectrum and trimmed trace generate the pieces used by
the final cutoff. All finite scale requirements are in commonThreshold. -/
theorem no_source_at_scale (A : Finset X) {ε θ η : ℝ} {k T m m2 : ℕ}
    (he : 0<ε) (he6 : ε≤1/6)
    (hgap : 3+6*ε≤3*ε*(k:ℝ))
    (hT : 128≤T) (hm : 0<m) (hθ : 0<θ) (hθmax : θ≤1/464)
    (heθ : ε≤θ) (hmθ : 8/(m:ℝ)≤θ)
    (hsmall : ε*(324+18*(SpectrumTerminalScale.charge T:ℝ))≤1/4)
    (hδ : 0≤lossExponent T ε)
    (hδθ : 100*lossExponent T ε*(2:ℝ)^m≤θ)
    (hη : 0<η) (hηmax : η≤1/36) (heη : ε≤η)
    (hm2 : 0<m2) (hmη : 8/(m2:ℝ)≤η)
    (hδ2 : 100*(20*θ)*(2:ℝ)^m2≤η)
    (hfit : 98*η+2*ε≤1/576) (hefit : ε≤1/576)
    (hN : commonThreshold ε θ η k T m m2≤N)
    (hρ : 0<dens A) (hrecip : (dens A)⁻¹≤N^(1+ε))
    (hcap : ∀ a b c : ↥A, (a:X)+(b:X)+(c:X)=0 → ¬(a≠b ∧ a≠c ∧ b≠c))
    (hinc : NoIncrement A (Fintype.card ι)) : False := by
  let C := sourceConstant k
  let U := fourthConstant C
  let M := lossConstant T ε C U
  let P := SpectrumPopularityTrim.kept (vectorSpectrum A) (popularityThreshold C N ε)
  let Delta := vectorSpectrum A
  have hN' := hN
  unfold commonThreshold at hN'
  simp only [max_le_iff] at hN'
  obtain ⟨hs,hdim,htrim,hdiag,hheight,hrank,hnew,haux,huniv,hspan,hroot⟩ := hN'
  obtain ⟨hn,hC,hU,hp,hP,hPlo,h4,h8,hPD,hD,hsparse,hlo,hhi,hno,us,Rend,trace,hdis,hmass⟩ :=
    original_trace A he (by linarith) hgap hs hρ hrecip hcap hinc hT hsmall hdim htrim
  have hM : 1≤M := SpectrumRankBudget.source_constant_ge_one (T:=T) he hC hU
  obtain ⟨hNs,hNsRank,hNr,hNrRank,hW,j,hj,l,hl,b0,hb0,b,hb,hR,hL,hLmax,hZ,hJZ,hFfloor,hK,hbFloor,hvs,hpair,hcount,hlabel,hclass,hcommon,hheavy,hlocal⟩ :=
    source_scaled_span (𝔽:=K) hT hn he hC hU hp hP hPlo hsmall hdiag hheight h4 h8 hPD
      hm hθ hθmax he6 heθ hmθ hδ hδθ hrank hnew hη hηmax heη hm2 hmη hδ2 haux huniv hspan hsparse trace
  obtain ⟨hJ,hJI,hJM,hJcount,hwide,hcommon2,hfirst,hOld⟩ := hheavy
  obtain ⟨u,hu,hUniverse,hscale,hthreshold,hE8,uB,huB,hallB,cov,hblock,hoffset,hOffset,hAssembly⟩ := hcommon2
  have hP0 : P⊆SmallSubspaceSpectrum.ambientSpectrum A 4 := by
    rw [← hD]; exact hPD
  have hN0 : 0<N := by linarith
  obtain ⟨v,hv,hv200,hvC⟩ := root_scale (le_max_left _ _) hroot
  have hvC' : 4*SpectrumCutoffHandoff.cutoffConstant 4 1
      (comparisonConstant M C η m m2)^2≤v := (le_max_right _ _).trans hvC
  have hhi' : dens A≤SpectrumCutoffHandoff.cutoffConstant 4 1
      (comparisonConstant M C η m m2)/N :=
    hhi.trans (div_le_div_of_nonneg_right
      (SpectrumCutoffHandoff.cutoffConstant_bounds 4 1 (comparisonConstant M C η m m2)).2.1 hN0.le)
  exact SpectrumAssemblyCutoff.contradict_scaled cov hN0 hM hη hP0 hAssembly hv hv200 hvC'
    (by norm_num) (by norm_num) he.le hfit hefit hlo hhi' hno

set_option maxHeartbeats 1000000 in
/-- There is a positive exponent and a finite dimension threshold,
uniform in the ambient coordinate type and in the cap set, above
which every sufficiently dense cap set has an affine increment
with the original slope 1/n. -/
theorem eventual_affine_increment :
    ∃ ε : ℝ, 0<ε ∧ ∃ N0 : ℕ,
      ∀ (ι : Type*) [Fintype ι] (A : Finset (ι → K)),
      N0≤Fintype.card ι → IsCapSet A → 0<dens A →
      (dens A)⁻¹≤(Fintype.card ι:ℝ)^(1+ε) →
      ¬NoIncrement A (Fintype.card ι) := by
  let η : ℝ := 1/200000
  have hη : 0<η := by norm_num [η]
  have hηmax : η≤1/36 := by norm_num [η]
  obtain ⟨m2,θ,m,T,ε,hm2,hmη,hθ,hθmax,hθη,hδ2,hm,hT,he,hmθ,hgates⟩ :=
    choose_nested_horizons hη
  obtain ⟨he6,heθ,heη,hsmall,hδ,hδθ⟩ := hgates ε he (le_refl _)
  have hefit : ε≤1/576 := heη.trans (by norm_num [η])
  have hfit : 98*η+2*ε≤1/576 := by
    calc
      98*η+2*ε ≤ 98*η+2*η := by linarith only [heη]
      _ ≤ 1/576 := by norm_num [η]
  obtain ⟨k,hk⟩ := exists_nat_ge ((3+6*ε)/(3*ε))
  have hgap : 3+6*ε≤3*ε*(k:ℝ) := by
    have hh := (div_le_iff₀ (by positivity : 0<3*ε)).mp hk
    simpa only [mul_comm (k:ℝ)] using hh
  obtain ⟨N0,hN0⟩ := exists_nat_ge (commonThreshold ε θ η k T m m2)
  refine ⟨ε,he,N0,?_⟩
  intro ι _ A hN hcap hρ hrecip hinc
  have hN' : commonThreshold ε θ η k T m m2≤(Fintype.card ι:ℝ) :=
    hN0.trans (by exact_mod_cast hN)
  have hc : ∀ a b c : ↥A, (a:ι → K)+(b:ι → K)+(c:ι → K)=0 →
      ¬(a≠b ∧ a≠c ∧ b≠c) := by
    intro a b c hsum habc
    exact habc.1 (Subtype.ext (hcap a a.property b b.property c c.property hsum).1)
  exact no_source_at_scale A he he6 hgap hT hm hθ hθmax heθ hmθ hsmall hδ hδθ
    hη hηmax heη hm2 hmη hδ2 hfit hefit hN' hρ hrecip hc hinc

#print axioms eventual_affine_increment
#print axioms root_scale
#print axioms no_source_at_scale
end
end SpectrumSourceContradiction

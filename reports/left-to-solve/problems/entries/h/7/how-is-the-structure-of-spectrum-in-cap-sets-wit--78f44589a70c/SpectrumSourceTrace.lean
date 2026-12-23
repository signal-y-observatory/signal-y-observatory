import SpectrumAssemblyCutoff
import RobustNonSmoothingSource

/-! Bridge the original cap-set density and spectrum hypotheses to the
actual finite trace. No global rank bound or independent trace is assumed. -/
namespace SpectrumSourceTrace
noncomputable section
open scoped Classical
open Finset Module SpectrumRecoveredScale SpectrumTrimmedOrbit
open TernarySpectrumQuotient TernarySpectrumSampling RobustNonSmoothingSource
open QuotientDensityCeiling PaperSpectrumStructure
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
local notation "K" => ZMod 3
variable {ι : Type*} [Fintype ι]
local notation "X" => ι → K
local notation "N" => (Fintype.card ι : ℝ)
local notation "dens" => QuotientDensityCeiling.density

theorem same_spectrum (A : Finset X) :
    vectorSpectrum A = SmallSubspaceSpectrum.ambientSpectrum A 4 := by
  ext x
  rw [mem_vectorSpectrum]
  unfold CapSpectrumBounds.spectrum SmallSubspaceSpectrum.ambientSpectrum
  simp only [mem_filter, mem_erase, mem_univ, and_true, true_and]
  have hzero : frequency x ≠ 0 ↔ x ≠ 0 := by
    rw [← frequency_zero (ι:=ι)]
    exact frequency_injective.ne_iff
  rw [hzero]
  rfl

/-- The earlier source needs the stronger coefficient 1, not the
coefficient 20 used in the section-8 cutoff. Transport that stronger
hypothesis to the weaker cutoff, never in reverse. -/
theorem cutoff_no_increment (A : Finset X) (hN : 0<N)
    (hinc : NoIncrement A (Fintype.card ι)) :
    NoStrongIncrements A := by
  intro W hW x
  have hr : 2*finrank K (X ⧸ W)≤Fintype.card ι := by
    have hh := (Nat.le_floor_iff (by positivity : 0≤N/2)).mp hW
    have hh' : ((2*finrank K (X ⧸ W):ℕ):ℝ)≤N := by push_cast; linarith
    exact_mod_cast hh'
  letI : Fintype (X ⧸ W.toAddSubgroup) := Submodule.Quotient.fintype W
  let q := QuotientAddGroup.mk' W.toAddSubgroup
  have hx : cellDensity A q (q x)≤
      dens A*(1+(finrank K (X ⧸ W):ℝ)/N) := hinc W hr (W.mkQ x)
  have hx' : (AffineFiberEnergy.fiberSize A q (q x):ℝ)/(Fintype.card W.toAddSubgroup:ℝ)≤
      dens A*(1+(finrank K (X ⧸ W):ℝ)/N) :=
    (cellDensity_coset W.toAddSubgroup A (q x)).symm.le.trans hx
  have hf : AffineFiberEnergy.fiberSize A q (q x) =
      (A.filter (fun y => y-x∈W)).card := by
    unfold AffineFiberEnergy.fiberSize
    apply congrArg Finset.card
    ext y
    simp only [mem_filter]
    exact and_congr_right (fun _ => Submodule.Quotient.eq _)
  rw [hf, ← Nat.card_eq_fintype_card] at hx'
  unfold OriginalSliceEnergy.affineDensity
  apply hx'.trans
  apply mul_le_mul_of_nonneg_left _ (by unfold QuotientDensityCeiling.density; positivity)
  have hnonneg : 0≤(finrank K (X ⧸ W):ℝ)/N := by positivity
  have heq : (finrank K (X ⧸ W):ℝ)*(20/N)=20*((finrank K (X ⧸ W):ℝ)/N) := by ring
  rw [heq]
  linarith

theorem source_density_upper (A : Finset X) (hn : 2≤Fintype.card ι)
    (hρ : 0<dens A) (hinc : NoIncrement A (Fintype.card ι))
    (hD : (vectorSpectrum A).Nonempty) : dens A≤4/N := by
  have hN : 0<N := by exact_mod_cast (show 0<Fintype.card ι by omega)
  obtain ⟨x,hx⟩ := hD
  rw [same_spectrum] at hx
  obtain ⟨hne,hlo⟩ := (mem_filter.mp hx).2
  have hup := source_coefficient_cap A (Fintype.card ι) hn hinc x hne
  change dens A^2/4≤‖FourierRemoval.fourier A (frequency x)‖ at hlo
  have H := hlo.trans hup
  have H' := (le_div_iff₀ hN).mp H
  apply (le_div_iff₀ hN).mpr
  by_contra! h
  have hc := mul_lt_mul_of_pos_left h hρ
  nlinarith only [H',hc]

theorem cutoff_large (A : Finset X) {ε : ℝ} (hN : 0<N) (hρ : 0<dens A)
    (hrecip : (dens A)⁻¹≤N^(1+ε)) : LargeAt A 1 ε := by
  have h : 1/dens A≤N^(1+ε) := by simpa [one_div] using hrecip
  have h' := (div_le_iff₀ hρ).mp h
  rw [Real.rpow_add hN,Real.rpow_one] at h'
  unfold LargeAt
  rw [one_mul]
  exact (div_le_iff₀ (mul_pos hN (Real.rpow_pos_of_pos hN _))).mpr (by linarith only [h'])

set_option maxHeartbeats 1500000 in
/-- Actual trace and every spectral input used by source_scaled_span,
with the density bounds required by the final cutoff. -/
theorem original_trace (A : Finset X) {ε : ℝ} {k T : ℕ}
    (he : 0<ε) (he1 : ε<1)
    (hgap : 3+6*ε≤3*ε*(k:ℝ))
    (hN : sourceThreshold ε k≤N)
    (hρ : 0<dens A) (hrecip : (dens A)⁻¹≤N^(1+ε))
    (hcap : ∀ a b c : ↥A, (a:X)+(b:X)+(c:X)=0 → ¬(a≠b ∧ a≠c ∧ b≠c))
    (hinc : NoIncrement A (Fintype.card ι))
    (hT : 128≤T)
    (hsmall : ε*(324+18*(SpectrumTerminalScale.charge T:ℝ))≤1/4)
    (hDim : SpectrumOrbitBudget.dimensionThreshold ε (sourceConstant k) T≤N)
    (hTrim : trimThreshold ε (sourceConstant k) T≤N) :
    let C := sourceConstant k
    let U := fourthConstant C
    let D := vectorSpectrum A
    let P := SpectrumPopularityTrim.kept D (popularityThreshold C N ε)
    1≤N ∧ 0≤C ∧ 0≤U ∧ 0<P.card ∧ (P.card:ℝ)≤16*N^(3+3*ε) ∧
    N^3≤5*(P.card:ℝ) ∧ (E4 P:ℝ)≤U*N^(7+12*ε) ∧ (E8 P:ℝ)≤C*N^(15+30*ε) ∧
    P⊆D ∧ D=SmallSubspaceSpectrum.ambientSpectrum A 4 ∧
    (∀ W : Submodule K X, 2*(finrank K W:ℝ)≤N →
      (((D.filter (·∈W)).card):ℝ)≤16*(finrank K W:ℝ)*N^(1+2*ε)) ∧
    LargeAt A 1 ε ∧ dens A≤4/N ∧ NoStrongIncrements A ∧
    ∃ us R, TrimTrace P T N ε C U P us R ∧
      us.Pairwise (fun a b=>Disjoint a.vertices b.vertices) ∧ P.card<5*trimMass us := by
  let C := sourceConstant k
  let U := fourthConstant C
  let D := vectorSpectrum A
  let P := SpectrumPopularityTrim.kept D (popularityThreshold C N ε)
  have hn9 : 9≤Fintype.card ι := by
    have hh : (9:ℝ)≤N := (le_max_left _ _).trans hN
    exact_mod_cast hh
  have hn : 1≤N := by exact_mod_cast (show 1≤Fintype.card ι by omega)
  have hn0 : 0<N := by linarith
  have hC : 0≤C := (by norm_num : (0:ℝ)≤16).trans (le_max_left _ _)
  have hU : 0≤U := (fourthConstant_pos C).le
  obtain ⟨hPD,hsym,hkeep,hplo,hphi,hdeg,h8,h4rob⟩ :=
    source_robust he.le he1 hgap hN A hρ hrecip hcap hinc
  obtain ⟨hDlo,hDhi,hlocal⟩ := source_bounds A (Fintype.card ι) (by omega)
    hρ hrecip hcap (diagonal_margin hn9 A he1.le hρ hrecip) hinc
  change (9/40:ℝ)*N^3≤(P.card:ℝ) at hplo
  have hp : 0<P.card := by
    have h := mul_pos (by norm_num : (0:ℝ)<9/40) (pow_pos hn0 3)
    exact_mod_cast (h.trans_le hplo)
  have hPlo : N^3≤5*(P.card:ℝ) := by nlinarith only [hplo, pow_nonneg hn0.le 3]
  have h4 : (E4 P:ℝ)≤U*N^(7+12*ε) := fourth_upper P hn0 hC hphi h8
  have hsparse (W : Submodule K X) (hr : 2*(finrank K W:ℝ)≤N) :
      (((D.filter (·∈W)).card):ℝ)≤16*(finrank K W:ℝ)*N^(1+2*ε) := by
    apply hlocal W
    have hh : ((2*finrank K W:ℕ):ℝ)≤N := by push_cast; exact hr
    exact_mod_cast hh
  have hDne : D.Nonempty := card_pos.mp (Nat.lt_of_lt_of_le hp (card_le_card hPD))
  have hpenalty : ε*(SpectrumOrbitBudget.penalty T:ℝ)≤1/2 := by
    have hcharge : (SpectrumOrbitBudget.penalty T:ℝ)=(SpectrumTerminalScale.charge T:ℝ)+7 := by
      unfold SpectrumOrbitBudget.penalty SpectrumTerminalScale.charge
      push_cast
      ring
    rw [hcharge]
    have hq : 0≤(SpectrumTerminalScale.charge T:ℝ) := by positivity
    nlinarith only [hsmall,he,hq,mul_nonneg he.le hq]
  have htr := robust_trim_trace P (T:=T) (D:=(D.card:ℝ))
    (by omega) he hC hU hpenalty hDim hp hphi hDlo h4rob h4 h8 hTrim
  exact ⟨hn,hC,hU,hp,hphi,hPlo,h4,h8,hPD,same_spectrum A,hsparse,
    cutoff_large A hn0 hρ hrecip,source_density_upper A (by omega) hρ hinc hDne,
    cutoff_no_increment A hn0 hinc,htr⟩

#print axioms same_spectrum
#print axioms cutoff_no_increment
#print axioms source_density_upper
#print axioms cutoff_large
#print axioms original_trace
end
end SpectrumSourceTrace

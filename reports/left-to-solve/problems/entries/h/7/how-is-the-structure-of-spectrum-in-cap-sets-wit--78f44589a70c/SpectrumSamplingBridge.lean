import IntegerSpectrumSampling
import NonSmoothingScale

/-! This bridge consumes exactly the cardinality and rank-local sparsity
scales of Bateman–Katz Propositions 3.2 and 3.3. Its integer choices are
explicit and its output is the complete non-smoothing scale bound under
those source hypotheses. -/
namespace SpectrumSamplingBridge

open scoped Classical
open Finset Module IntegerSpectrumSampling NonSmoothingScale SpectrumFourierMoment

noncomputable section
variable {F V : Type*} [Field F] [Fintype F] [AddCommGroup V] [Module F V]
    [Fintype V] [DecidableEq V]

def dimensionThreshold (a ε : ℝ) (m : ℕ) : ℝ :=
  max 1 ((8*(m:ℝ)/a)^(1/(1-ε)))

theorem large_enough {a ε N : ℝ} {m : ℕ} (ha : 0<a) (hε : ε<1)
    (hN : dimensionThreshold a ε m≤N) : 8*(m:ℝ)≤a*N^(1-ε) := by
  have hNp : 1≤N := (le_max_left _ _).trans hN
  have hNn : 0≤N := by linarith
  have hm : 0≤8*(m:ℝ)/a := by positivity
  have hbase : (8*(m:ℝ)/a)^(1/(1-ε))≤N := (le_max_right _ _).trans hN
  have he : 0<1-ε := by linarith
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hm _) hbase he.le
  rw [← Real.rpow_mul hm, show 1/(1-ε)*(1-ε)=1 by field_simp [ne_of_gt he], Real.rpow_one] at hpow
  have hprod := (div_le_iff₀ ha).mp hpow
  simpa [mul_comm] using hprod

theorem source_scale (P : Finset V) {N ε c U S0 : ℝ} {k : ℕ}
    (hε : 0≤ε) (hε1 : ε<1) (hc : 0<c) (hU : 0≤U) (hS0 : 0≤S0)
    (hgap : 3+6*ε≤3*ε*(k:ℝ))
    (hN : dimensionThreshold (sampleCoefficient c (S0+1)) ε (k+4)≤N)
    (hMlo : c*N^(3:ℝ)≤(P.card:ℝ)) (hMhi : (P.card:ℝ)≤U*N^(3+3*ε))
    (hsource : ∀ W : Submodule F V, 2*(finrank F W:ℝ)≤N →
      ((P.filter (fun x => x∈W)).card:ℝ)≤S0*(finrank F W:ℝ)*N^(1+2*ε)) :
    ((collisions P 4).card:ℝ)≤
      max U ((countConstant F (k+4):ℝ)*
        (envelopeCoefficient (sampleCoefficient c (S0+1)) U+1)^(2*(k+4)))*N^(15+30*ε) := by
  let a := sampleCoefficient c (S0+1)
  let q := envelopeCoefficient a U
  let C := ⌈S0*N^(1+2*ε)⌉₊
  have hS : 0<S0+1 := by linarith
  obtain ⟨ha,haHalf,haM,haS,hq,hqa,hqM⟩ := constants hc hS hU
  have hN1 : 1≤N := (le_max_left _ _).trans hN
  have hNn : 0≤N := by linarith
  have hX : 1≤N^(1+2*ε) := by
    simpa using (Real.rpow_le_rpow_of_exponent_le hN1 (show 0≤1+2*ε by linarith))
  have hClo : S0*N^(1+2*ε)≤(C:ℝ) := (ceil_scale hS0 hX).1
  have hChi : (C:ℝ)≤(S0+1)*N^(1+2*ε) := (ceil_scale hS0 hX).2
  have hlarge := large_enough (m := k+4) ha hε1 hN
  obtain ⟨d,Q,_,_,hmd,hd,hdN,hQ,hmargin,hscale,hdiag,hQhi⟩ :=
    integer_parameters (C := C) (m := k+4) hN1 hε hc hU hS (by omega)
      ha haHalf haM haS hq hqa hqM hMlo hMhi hChi hlarge
  have hs (W : Submodule F V) (hW : finrank F W≤d) :
      (P.filter (fun x => x∈W)).card≤C*finrank F W := by
    have hWr : (finrank F W:ℝ)≤(d:ℝ) := by exact_mod_cast hW
    have hwrN : 2*(finrank F W:ℝ)≤N := by linarith
    have hbound : ((P.filter (fun x => x∈W)).card:ℝ)≤(C:ℝ)*(finrank F W:ℝ) := by
      calc
        _ ≤ S0*(finrank F W:ℝ)*N^(1+2*ε) := hsource W hwrN
        _ = (S0*N^(1+2*ε))*(finrank F W:ℝ) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hClo (by positivity)
    exact_mod_cast hbound
  exact non_smoothing (F := F) P hN1 (by linarith) hU hgap hMhi hQhi
    hmd hd hQ hs hmargin hscale hdiag

#print axioms large_enough
#print axioms source_scale

end
end SpectrumSamplingBridge

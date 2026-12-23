import TernarySpectrumQuotient
import SpectrumSamplingBridge

/-! Discharge the diagonal finite-size gate in the actual ternary
carrier, then feed the same vector spectrum to the checked sampler.
The cap condition, original density lower bound and affine density
ceilings are the only source inputs, together with sufficiently
large dimension. No independently assumed spectrum cardinalities or
rank sparsity are required. -/

noncomputable section
open scoped Classical
open Finset Module QuotientDensityCeiling TernarySpectrumQuotient
open SpectrumFourierMoment NonSmoothingScale IntegerSpectrumSampling SpectrumSamplingBridge

namespace TernarySpectrumSampling

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
local notation "F₃" => ZMod 3

/-- A finite threshold suffices even at the largest exponent used
in the density hypothesis. -/
theorem exponential_margin (n : ℕ) (hn : 9≤n) : 2*n^4≤3^n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have hstep : 4*(n+1)≤5*n := by omega
    have hp := Nat.pow_le_pow_left hstep 4
    simp only [mul_pow] at hp
    norm_num at hp
    rw [pow_succ (3:ℕ) n]
    nlinarith only [hp, ih, show 0≤n^4 by positivity]

/-- The true ambient cardinality is 3^n, so the diagonal term is no
larger than half the cubic mass under the source density bound. -/
theorem diagonal_margin {ι : Type*} [Fintype ι] (hn : 9≤Fintype.card ι) (A : Finset (ι → F₃)) {ε : ℝ}
    (hε : ε≤1) (hρ : 0<density A)
    (hrecip : (density A)⁻¹≤(Fintype.card ι:ℝ)^(1+ε)) :
    density A/(Fintype.card (ι → F₃):ℝ)≤density A^3/2 := by
  have hn1 : 1≤(Fintype.card ι:ℝ) := by exact_mod_cast (show 1≤Fintype.card ι by omega)
  have hn0 : 0≤(Fintype.card ι:ℝ) := by positivity
  have h2 : (density A)⁻¹≤(Fintype.card ι:ℝ)^2 := by
    apply hrecip.trans
    rw [← Real.rpow_natCast (Fintype.card ι:ℝ) 2]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num; linarith)
  have hcard : Fintype.card (ι → F₃)=3^(Fintype.card ι) := by
    rw [Fintype.card_fun,ZMod.card]
  have hm : 2*(Fintype.card ι:ℝ)^4≤(Fintype.card (ι → F₃):ℝ) := by
    rw [hcard]
    exact_mod_cast exponential_margin (Fintype.card ι) hn
  have hbound : 2*((density A)⁻¹)^2≤(Fintype.card (ι → F₃):ℝ) := calc
    _ ≤ 2*((Fintype.card ι:ℝ)^2)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (inv_nonneg.mpr hρ.le) h2 2) (by norm_num)
    _ = 2*(Fintype.card ι:ℝ)^4 := by ring
    _ ≤ _ := hm
  have hp : 0<(Fintype.card (ι → F₃):ℝ) := by exact_mod_cast Fintype.card_pos
  apply (div_le_iff₀ hp).2
  have he : density A^3/2*(2*((density A)⁻¹)^2)=density A := by
    field_simp [hρ.ne']
  calc
    density A = density A^3/2*(2*((density A)⁻¹)^2) := he.symm
    _ ≤ density A^3/2*(Fintype.card (ι → F₃):ℝ) :=
      mul_le_mul_of_nonneg_left hbound (by positivity)

def sourceThreshold (ε : ℝ) (k : ℕ) : ℝ :=
  max 9 (dimensionThreshold (sampleCoefficient (1/4) (16+1)) ε (k+4))

def sourceConstant (k : ℕ) : ℝ :=
  max 16 ((countConstant F₃ (k+4):ℝ)*
    (envelopeCoefficient (sampleCoefficient (1/4) (16+1)) 16+1)^(2*(k+4)))

theorem exact_sampling_constants :
    sampleCoefficient (1/4) (16+1)=1/544 ∧
    envelopeCoefficient (sampleCoefficient (1/4) (16+1)) 16=34816 := by
  norm_num [sampleCoefficient,envelopeCoefficient,min_def,max_def]

set_option maxHeartbeats 500000 in
/-- The original cap-set hypotheses imply the entire checked
non-smoothing estimate for the original vector spectrum. -/
theorem source_non_smoothing {ι : Type*} [Fintype ι] {k : ℕ} {ε : ℝ}
    (hε : 0≤ε) (hε1 : ε<1) (hgap : 3+6*ε≤3*ε*(k:ℝ))
    (hN : sourceThreshold ε k≤(Fintype.card ι:ℝ)) (A : Finset (ι → F₃))
    (hρ : 0<density A) (hrecip : (density A)⁻¹≤(Fintype.card ι:ℝ)^(1+ε))
    (hcap : ∀ a b c : ↥A, (a:(ι → F₃))+(b:(ι → F₃))+(c:(ι → F₃))=0 →
      ¬(a≠b ∧ a≠c ∧ b≠c))
    (hinc : NoIncrement A (Fintype.card ι)) :
    ((collisions (vectorSpectrum A) 4).card:ℝ)≤
      sourceConstant k*(Fintype.card ι:ℝ)^(15+30*ε) := by
  have hn9r : (9:ℝ)≤(Fintype.card ι:ℝ) := (le_max_left _ _).trans hN
  have hn9 : 9≤Fintype.card ι := by exact_mod_cast hn9r
  have hN' : dimensionThreshold (sampleCoefficient (1/4) (16+1)) ε (k+4)≤(Fintype.card ι:ℝ) :=
    (le_max_right _ _).trans hN
  obtain ⟨hlo,hhi,hlocal⟩ :=
    source_bounds A (Fintype.card ι) (Nat.le_trans (by decide : 2≤9) hn9) hρ hrecip hcap (diagonal_margin hn9 A hε1.le hρ hrecip) hinc
  have hlo' : (1/4:ℝ)*(Fintype.card ι:ℝ)^(3:ℝ)≤((vectorSpectrum A).card:ℝ) := by
    rw [show (3:ℝ)=(3:ℕ) by norm_num,Real.rpow_natCast]
    linarith only [hlo]
  have hlocal' (W : Submodule F₃ ((ι → F₃))) (hW : 2*(finrank F₃ W:ℝ)≤(Fintype.card ι:ℝ)) :
      (((vectorSpectrum A).filter (·∈W)).card:ℝ)≤16*(finrank F₃ W:ℝ)*(Fintype.card ι:ℝ)^(1+2*ε) := by
    apply hlocal W
    have hh : ((2*finrank F₃ W:ℕ):ℝ) ≤ (Fintype.card ι:ℝ) := by push_cast; exact hW
    exact Nat.cast_le.mp hh
  unfold sourceConstant
  exact source_scale (F := F₃) (N := (Fintype.card ι:ℝ)) (c := 1/4) (U := 16) (S0 := 16) (k := k) (vectorSpectrum A) hε hε1
    (show (0:ℝ)<1/4 by norm_num) (show (0:ℝ)≤16 by norm_num)
    (show (0:ℝ)≤16 by norm_num) hgap hN' hlo' hhi hlocal'

/-- There is a dimension threshold and a constant depending only
on the chosen positive loss exponent; neither depends on A. -/
theorem eventual_non_smoothing {ε : ℝ} (hε : 0<ε) (hε1 : ε<1) :
    ∃ N₀ C : ℝ, 0<C ∧ ∀ (ι : Type) [Fintype ι],
      N₀≤(Fintype.card ι:ℝ) → ∀ A : Finset (ι → F₃),
      0<density A → (density A)⁻¹≤(Fintype.card ι:ℝ)^(1+ε) →
      (∀ a b c : ↥A, (a:(ι → F₃))+(b:(ι → F₃))+(c:(ι → F₃))=0 →
        ¬(a≠b ∧ a≠c ∧ b≠c)) →
      NoIncrement A (Fintype.card ι) →
      ((collisions (vectorSpectrum A) 4).card:ℝ)≤C*(Fintype.card ι:ℝ)^(15+30*ε) := by
  obtain ⟨k,hk⟩ := choose_moment hε
  refine ⟨sourceThreshold ε k,sourceConstant k,?_,?_⟩
  · unfold sourceConstant
    exact lt_of_lt_of_le (by norm_num : (0:ℝ)<16) (le_max_left _ _)
  · intro ι inst hn A hρ hrecip hcap hinc
    exact source_non_smoothing hε.le hε1 hk hn A hρ hrecip hcap hinc

#print axioms exponential_margin
#print axioms diagonal_margin
#print axioms exact_sampling_constants
#print axioms source_non_smoothing
#print axioms eventual_non_smoothing
end TernarySpectrumSampling

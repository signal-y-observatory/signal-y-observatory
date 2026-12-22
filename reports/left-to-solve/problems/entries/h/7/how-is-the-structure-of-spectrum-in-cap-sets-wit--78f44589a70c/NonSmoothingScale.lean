import MomentInterpolation
import FullSpectrumMoment
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! Substitute the spectrum and high-moment scales of Bateman–Katz,
Propositions 3.2, 3.3 and Lemma 5.3. The exponent margin includes every
ordered tuple, not just those with distinct addresses. -/
namespace NonSmoothingScale

noncomputable section

/-- The precise finite exponent slack needed to reach 15 + 30ε. -/
theorem exponent_margin {ε : ℝ} {k : ℕ}
    (hgap : 3 + 6*ε ≤ 3*ε*(k : ℝ)) :
    (3+3*ε)*(k : ℝ) + (4+8*ε)*((k : ℝ)+4)*3 ≤
      (15+30*ε)*((k : ℝ)+3) := by
  nlinarith

/-- If the cardinality and high-energy estimates hold with a common
constant K, the eighth moment has the required non-smoothing exponent.
Here k=m-4; k is fixed before the ambient dimension N varies. -/
theorem eighth_scale {N ε K M H E : ℝ} {k : ℕ}
    (hN : 1≤N) (hK : 0≤K) (hM0 : 0≤M) (hH0 : 0≤H) (hE0 : 0≤E)
    (hgap : 3+6*ε ≤ 3*ε*(k : ℝ))
    (hM : M≤K*N^(3+3*ε))
    (hH : H≤K*N^((4+8*ε)*((k : ℝ)+4)))
    (hint : E^(k+3)≤M^k*H^3) :
    E≤K*N^(15+30*ε) := by
  have hN0 : 0<N := by linarith
  have hNn : 0≤N := hN0.le
  have hm : M^k ≤ (K*N^(3+3*ε))^k := pow_le_pow_left₀ hM0 hM _
  have hh : H^3 ≤ (K*N^((4+8*ε)*((k : ℝ)+4)))^3 :=
    pow_le_pow_left₀ hH0 hH _
  apply (pow_le_pow_iff_left₀ hE0
    (mul_nonneg hK (Real.rpow_nonneg hNn _)) (by omega : k+3≠0)).mp
  calc
    E^(k+3) ≤ M^k*H^3 := hint
    _ ≤ (K*N^(3+3*ε))^k*(K*N^((4+8*ε)*((k : ℝ)+4)))^3 :=
      mul_le_mul hm hh (pow_nonneg hH0 _) (pow_nonneg (mul_nonneg hK (Real.rpow_nonneg hNn _)) _)
    _ = K^(k+3)*N^((3+3*ε)*(k : ℝ)+(4+8*ε)*((k : ℝ)+4)*3) := by
      rw [mul_pow, mul_pow, pow_add, ← Real.rpow_natCast (N^(3+3*ε)) k,
        ← Real.rpow_mul hNn, ← Real.rpow_natCast (N^((4+8*ε)*((k : ℝ)+4))) 3,
        ← Real.rpow_mul hNn, Real.rpow_add hN0]
      norm_num <;> ring
    _ ≤ K^(k+3)*N^((15+30*ε)*((k : ℝ)+3)) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN (exponent_margin hgap))
        (pow_nonneg hK _)
    _ = (K*N^(15+30*ε))^(k+3) := by
      rw [mul_pow, ← Real.rpow_natCast (N^(15+30*ε)) (k+3), ← Real.rpow_mul hNn]
      push_cast
      rfl

/-- A constant integer k meeting the margin exists for every fixed ε>0. -/
theorem choose_moment {ε : ℝ} (hε : 0<ε) :
    ∃ k : ℕ, 3+6*ε≤3*ε*(k : ℝ) := by
  obtain ⟨k, hk⟩ := exists_nat_gt ((3+6*ε)/(3*ε))
  refine ⟨k, ?_⟩
  have hp : 0<3*ε := by positivity
  have h := (div_lt_iff₀ hp).mp hk
  linarith

section Spectrum
open Module Finset FullSpectrumMoment SpectrumFourierMoment MomentInterpolation
open scoped Classical
variable {F V : Type*} [Field F] [Fintype F] [AddCommGroup V] [Module F V]
    [Fintype V] [DecidableEq V]

def countConstant (F : Type*) [Fintype F] (m : ℕ) : ℕ :=
  (2*m+1)^2*(Fintype.card F)^(2*m)*activeConstant (2*m)*(2*m)^(2*m)

theorem full_count_bound (P : Finset V) {m d C Q : ℕ}
    (hmd : 2*m≤d) (hd : d≤P.card) (hQ : 1≤Q)
    (hs : ∀ W : Submodule F V, finrank F W≤d →
      (P.filter (fun x => x∈W)).card≤C*finrank F W)
    (hmargin : 4*C*d*d≤P.card-d+1)
    (hscale : P.card≤Q*(d+1-2*m)) (hM : P.card≤Q^2) :
    (collisions P m).card≤countConstant F m*Q^(2*m) := by
  classical
  have h := even_energy (F := F) P hmd hd hQ hs hmargin hscale hM
  have hsame : (fullTuples P (evenWeights (F := F) m)).card = (collisions P m).card :=
    weighted_signed_count (F := F) P m
  rw [hsame] at h
  exact h

theorem high_energy_scale (P : Finset V) {m d C Q : ℕ} {N ε q : ℝ}
    (hN : 1≤N) (hq : 0≤q) (hQscale : (Q : ℝ)≤q*N^(2+4*ε))
    (hmd : 2*m≤d) (hd : d≤P.card) (hQ : 1≤Q)
    (hs : ∀ W : Submodule F V, finrank F W≤d →
      (P.filter (fun x => x∈W)).card≤C*finrank F W)
    (hmargin : 4*C*d*d≤P.card-d+1)
    (hscale : P.card≤Q*(d+1-2*m)) (hM : P.card≤Q^2) :
    ((collisions P m).card : ℝ)≤
      ((countConstant F m : ℝ)*q^(2*m))*N^((4+8*ε)*(m : ℝ)) := by
  have hb := full_count_bound (F := F) P hmd hd hQ hs hmargin hscale hM
  have hNn : 0≤N := by linarith
  calc
    ((collisions P m).card : ℝ)≤(countConstant F m : ℝ)*(Q : ℝ)^(2*m) := by
      exact_mod_cast hb
    _ ≤ (countConstant F m : ℝ)*(q*N^(2+4*ε))^(2*m) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hQscale _) (by positivity)
    _ = _ := by
      rw [mul_pow, ← Real.rpow_natCast (N^(2+4*ε)) (2*m), ← Real.rpow_mul hNn]
      push_cast
      ring_nf

/-- The finite counting, exact Fourier identity and interpolation now
form one conditional theorem with the paper's dimension scale. -/
theorem non_smoothing (P : Finset V) {k d C Q : ℕ} {N ε q CM : ℝ}
    (hN : 1≤N) (hq : 0≤q) (hCM : 0≤CM)
    (hgap : 3+6*ε≤3*ε*(k : ℝ))
    (hMupper : (P.card : ℝ)≤CM*N^(3+3*ε))
    (hQscale : (Q : ℝ)≤q*N^(2+4*ε))
    (hmd : 2*(k+4)≤d) (hd : d≤P.card) (hQ : 1≤Q)
    (hs : ∀ W : Submodule F V, finrank F W≤d →
      (P.filter (fun x => x∈W)).card≤C*finrank F W)
    (hmargin : 4*C*d*d≤P.card-d+1)
    (hscale : P.card≤Q*(d+1-2*(k+4))) (hM : P.card≤Q^2) :
    ((collisions P 4).card : ℝ)≤
      max CM ((countConstant F (k+4) : ℝ)*q^(2*(k+4)))*N^(15+30*ε) := by
  let L := (countConstant F (k+4) : ℝ)*q^(2*(k+4))
  let K := max CM L
  have hK : 0≤K := hCM.trans (le_max_left _ _)
  have hb := high_energy_scale (F := F) P hN hq hQscale hmd hd hQ hs hmargin hscale hM
  have hNn : 0≤N := by linarith
  apply eighth_scale (M := (P.card : ℝ)) (H := ((collisions P (k+4)).card : ℝ)) hN hK (by positivity) (by positivity) (by positivity) hgap
  · exact hMupper.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hNn _))
  · calc
      ((collisions P (k+4)).card : ℝ) ≤ L*N^((4+8*ε)*((k+4 : ℕ) : ℝ)) := hb
      _ ≤ K*N^((4+8*ε)*((k+4 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hNn _)
      _ = K*N^((4+8*ε)*((k : ℝ)+4)) := by push_cast; rfl
  · exact collision_interpolation P k

end Spectrum

#print axioms eighth_scale
#print axioms choose_moment
#print axioms full_count_bound
#print axioms non_smoothing

end
end NonSmoothingScale

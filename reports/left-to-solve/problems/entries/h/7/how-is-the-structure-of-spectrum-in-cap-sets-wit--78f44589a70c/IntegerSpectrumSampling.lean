import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic

/-! Explicit integer sampling parameters for the scale assumptions of
Bateman–Katz, Section 5. No random choices or cap-set existence are
asserted here. The input spectrum cardinality and rank-local coefficient
are retained throughout the rounding and exponent calculations. -/
namespace IntegerSpectrumSampling

noncomputable section

def sampleCoefficient (c S : ℝ) : ℝ :=
  min (1/2) (min (c/2) (c/(8*S)))

def envelopeCoefficient (a U : ℝ) : ℝ :=
  max 1 (max U (4*U/a))

theorem constants {c S U : ℝ} (hc : 0<c) (hS : 0<S) (hU : 0≤U) :
    let a := sampleCoefficient c S
    let q := envelopeCoefficient a U
    0<a ∧ a≤1/2 ∧ 2*a≤c ∧ 8*S*a^2≤c ∧
      1≤q ∧ q*a≥4*U ∧ U≤q^2 := by
  let a := sampleCoefficient c S
  let q := envelopeCoefficient a U
  have ha : 0<a := by
    unfold a sampleCoefficient
    exact lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hh : a≤1/2 := min_le_left _ _
  have hc' : a≤c/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hcs : a≤c/(8*S) := (min_le_right _ _).trans (min_le_right _ _)
  have hsq : a^2≤a := by nlinarith [mul_nonneg ha.le (show 0≤1-a by linarith)]
  have hmargin := (le_div_iff₀ (show 0<8*S by positivity)).mp hcs
  have hq : 1≤q := le_max_left _ _
  have hqU : U≤q := (le_max_left _ _).trans (le_max_right _ _)
  have hqa : 4*U/a≤q := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨ha,hh,by linarith, ?_, hq, (div_le_iff₀ ha).mp hqa, ?_⟩
  · exact (mul_le_mul_of_nonneg_left hsq (by positivity : 0≤8*S)).trans (by nlinarith)
  · exact hqU.trans (by nlinarith [mul_nonneg (show 0≤q by linarith) (show 0≤q-1 by linarith)])

/-- Integer coefficients can be rounded up with a single additive
constant, independent of dimension. -/
theorem ceil_scale {b X : ℝ} (hb : 0≤b) (hX : 1≤X) :
    b*X≤(⌈b*X⌉₊ : ℝ) ∧ (⌈b*X⌉₊ : ℝ)≤(b+1)*X := by
  have hx : 0≤b*X := mul_nonneg hb (by linarith)
  refine ⟨Nat.le_ceil _, ?_⟩
  have h := Nat.ceil_lt_add_one hx
  linarith

/-- Pick d=floor(a N^(1-ε)) and Q=ceil(q N^(2+4ε)).
Every gate used by the finite full-moment theorem is derived from
the indicated source scales; d is also within the original half-dimension
range of the rank-local sparsity hypothesis. -/
theorem integer_parameters {N ε c U S a q : ℝ} {M C m : ℕ}
    (hN : 1≤N) (hε : 0≤ε) (hc : 0<c) (hU : 0≤U) (hS : 0<S)
    (hm : 1≤m)
    (ha : 0<a) (haHalf : a≤1/2) (haM : 2*a≤c) (haS : 8*S*a^2≤c)
    (hq : 1≤q) (hqa : 4*U≤q*a) (hqM : U≤q^2)
    (hMlo : c*N^(3:ℝ)≤(M:ℝ)) (hMhi : (M:ℝ)≤U*N^(3+3*ε))
    (hC : (C:ℝ)≤S*N^(1+2*ε))
    (hlarge : 8*(m:ℝ)≤a*N^(1-ε)) :
    ∃ d Q : ℕ,
      d=⌊a*N^(1-ε)⌋₊ ∧ Q=⌈q*N^(2+4*ε)⌉₊ ∧
      2*m≤d ∧ d≤M ∧ 2*(d:ℝ)≤N ∧ 1≤Q ∧
      4*C*d*d≤M-d+1 ∧ M≤Q*(d+1-2*m) ∧ M≤Q^2 ∧
      (Q:ℝ)≤(q+1)*N^(2+4*ε) := by
  let d := ⌊a*N^(1-ε)⌋₊
  let Q := ⌈q*N^(2+4*ε)⌉₊
  have hNp : 0<N := by linarith
  have hNn : 0≤N := hNp.le
  have hq0 : 0≤q := by linarith
  have hX : 1≤N^(2+4*ε) := by
    simpa using (Real.rpow_le_rpow_of_exponent_le hN (show 0≤2+4*ε by linarith))
  have hQlo : q*N^(2+4*ε)≤(Q:ℝ) := (ceil_scale hq0 hX).1
  have hQhi : (Q:ℝ)≤(q+1)*N^(2+4*ε) := (ceil_scale hq0 hX).2
  have hQreal : (1:ℝ)≤(Q:ℝ) := by
    calc
      1 ≤ q*N^(2+4*ε) := by nlinarith [mul_nonneg (show 0≤q-1 by linarith) (show 0≤N^(2+4*ε)-1 by linarith)]
      _ ≤ _ := hQlo
  have hQnat : 1≤Q := by exact_mod_cast hQreal
  have hdhi : (d:ℝ)≤a*N^(1-ε) := Nat.floor_le (by positivity)
  have hdlo' : a*N^(1-ε)<(d:ℝ)+1 := Nat.lt_floor_add_one _
  have hmreal : (1:ℝ)≤m := by exact_mod_cast hm
  have hdlo : a*N^(1-ε)/2≤(d:ℝ) := by linarith
  have h4mR : 4*(m:ℝ)≤(d:ℝ) := by linarith
  have h4m : 4*m≤d := by exact_mod_cast h4mR
  have hmd : 2*m≤d := by omega
  have hpowN : N^(1-ε)≤N := by
    simpa using Real.rpow_le_rpow_of_exponent_le hN (show 1-ε≤1 by linarith)
  have hpowM : N^(1-ε)≤N^(3:ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hN (by linarith)
  have hdN : 2*(d:ℝ)≤N := calc
    _ ≤ 2*a*N^(1-ε) := by linarith
    _ ≤ 1*N^(1-ε) := mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hNn _)
    _ ≤ _ := by simpa using hpowN
  have hdMreal : 2*(d:ℝ)≤(M:ℝ) := calc
    _ ≤ 2*a*N^(1-ε) := by linarith
    _ ≤ c*N^(1-ε) := mul_le_mul_of_nonneg_right haM (Real.rpow_nonneg hNn _)
    _ ≤ c*N^(3:ℝ) := mul_le_mul_of_nonneg_left hpowM hc.le
    _ ≤ _ := hMlo
  have hdM : 2*d≤M := by exact_mod_cast hdMreal
  have hCd : 8*(C:ℝ)*(d:ℝ)*(d:ℝ)≤(M:ℝ) := by
    calc
      _ ≤ 8*(S*N^(1+2*ε))*(a*N^(1-ε))*(a*N^(1-ε)) := by gcongr
      _ = (8*S*a^2)*N^(3:ℝ) := by
        calc
          _ = (8*S*a^2)*(N^(1+2*ε)*N^(1-ε)*N^(1-ε)) := by ring
          _ = _ := by rw [← Real.rpow_add hNp, ← Real.rpow_add hNp]; congr 1 <;> ring
      _ ≤ c*N^(3:ℝ) := mul_le_mul_of_nonneg_right haS (Real.rpow_nonneg hNn _)
      _ ≤ _ := hMlo
  have hCdnat : 8*C*d*d≤M := by exact_mod_cast hCd
  have hCd2 : 2*(4*C*d*d)≤M := by
    simpa only [show 2*(4*C*d*d) = 8*C*d*d by ring] using hCdnat
  have hmargin : 4*C*d*d≤M-d+1 := by omega
  have hremain : d≤2*(d+1-2*m) := by omega
  have hremainR : (d:ℝ)≤2*((d+1-2*m:ℕ):ℝ) := by exact_mod_cast hremain
  have hquarter : a*N^(1-ε)/4≤((d+1-2*m:ℕ):ℝ) := by linarith
  have hMprod : (M:ℝ)≤(Q:ℝ)*((d+1-2*m:ℕ):ℝ) := by
    calc
      _ ≤ U*N^(3+3*ε) := hMhi
      _ ≤ (q*a/4)*N^(3+3*ε) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hNn _)
      _ = (q*N^(2+4*ε))*(a*N^(1-ε)/4) := by
        calc
          _ = (q*a/4)*(N^(2+4*ε)*N^(1-ε)) := by rw [← Real.rpow_add hNp]; congr 1 <;> ring
          _ = _ := by ring
      _ ≤ _ := mul_le_mul hQlo hquarter (by positivity) (by positivity)
  have hscale : M≤Q*(d+1-2*m) := by exact_mod_cast hMprod
  have hMsq : (M:ℝ)≤(Q:ℝ)^2 := by
    calc
      _ ≤ U*N^(3+3*ε) := hMhi
      _ ≤ q^2*N^(3+3*ε) := mul_le_mul_of_nonneg_right hqM (Real.rpow_nonneg hNn _)
      _ ≤ q^2*N^(4+8*ε) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN (by linarith)) (sq_nonneg _)
      _ = (q*N^(2+4*ε))^2 := by
        rw [mul_pow, ← Real.rpow_natCast (N^(2+4*ε)) 2, ← Real.rpow_mul hNn]
        norm_num <;> ring_nf <;> simp
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hQlo _
  have hdiag : M≤Q^2 := by exact_mod_cast hMsq
  exact ⟨d,Q,rfl,rfl,hmd,by omega,hdN,hQnat,hmargin,hscale,hdiag,hQhi⟩

#print axioms constants
#print axioms ceil_scale
#print axioms integer_parameters

end
end IntegerSpectrumSampling

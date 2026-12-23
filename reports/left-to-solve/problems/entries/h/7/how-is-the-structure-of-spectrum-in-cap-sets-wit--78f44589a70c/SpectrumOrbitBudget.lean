import SpectrumHeightOrbit

/-! The finite comity horizon uses the original source exponents.
No intermediate band is treated as a fresh source. -/
noncomputable section
open scoped Classical BigOperators
open Finset SpectrumDifferenceFibers SpectrumCommonAnchors SpectrumOverlapBand
open SpectrumRecoveredScale SpectrumComity SpectrumHeightOrbit
namespace SpectrumOrbitBudget

def penalty (t : ℕ) : ℕ := 6*4^t+43*loss t+7

theorem loss_mono {t T : ℕ} (h : t≤T) : loss t≤loss T := by
  have hp : (4:ℕ)^t≤4^T := Nat.pow_le_pow_right (by decide) h
  rw [←loss_identity t,←loss_identity T] at hp
  omega

theorem penalty_mono {t T : ℕ} (h : t≤T) : penalty t≤penalty T := by
  have hp : (4:ℕ)^t≤4^T := Nat.pow_le_pow_right (by decide) h
  have hl := loss_mono h
  unfold penalty
  omega

theorem exponent_gap (ε : ℝ) (t : ℕ) :
    (7-6*ε)*(4^t:ℕ)-( (21+43*ε)*(loss t:ℝ)+(6+7*ε)) =
      1-ε*(penalty t:ℝ) := by
  have h : (3:ℝ)*(loss t:ℝ)+1=(4:ℝ)^t := by exact_mod_cast loss_identity t
  unfold penalty
  push_cast
  linarith only [h]

theorem gap_half {ε : ℝ} {t T : ℕ} (ht : t≤T) (he : 0≤ε)
    (hsmall : ε*(penalty T:ℝ)≤1/2) :
    (1/2:ℝ)≤1-ε*(penalty t:ℝ) := by
  have hm : (penalty t:ℝ)≤penalty T := by exact_mod_cast penalty_mono ht
  have := mul_le_mul_of_nonneg_left hm he
  linarith

/-- Uniform finite-horizon margin. The exponent gap is exactly
1 minus epsilon times the geometric loss, not an implicit big-O. -/
theorem safe_round {n ε a K M X F L : ℝ} {t T : ℕ}
    (hn : 1≤n) (he : 0≤ε) (ht : t≤T)
    (hsmall : ε*(penalty T:ℝ)≤1/2)
    (ha : 0<a) (ha1 : a≤1) (hK : 1≤K) (hM : 1≤M)
    (hF : 0≤F) (hL : 0≤L)
    (hX : a*n^(7-6*ε)≤X)
    (hcost : F≤K*n^(21+43*ε))
    (hmargin : L≤M*n^(6+7*ε))
    (hN : K^(loss T)*M < a^(4^T)*n^(1/2:ℝ)) :
    F^(loss t)*L<X^(4^t) := by
  have hn0 : 0<n := by linarith
  have hp : (4:ℕ)^t≤4^T := Nat.pow_le_pow_right (by decide) ht
  have haP : a^(4^T)≤a^(4^t) := pow_le_pow_of_le_one ha.le ha1 hp
  have hKP : K^(loss t)≤K^(loss T) := pow_le_pow_right₀ hK (loss_mono ht)
  have hgap := gap_half ht he hsmall
  have hexp : (21+43*ε)*(loss t:ℝ)+(6+7*ε)+1/2≤(7-6*ε)*(4:ℝ)^t := by
    have h := exponent_gap ε t
    push_cast at h
    have hh := le_sub_iff_add_le.mp (show (1/2:ℝ)≤(7-6*ε)*(4:ℝ)^t-((21+43*ε)*(loss t:ℝ)+(6+7*ε)) by rw [h]; exact hgap)
    linarith only [hh]
  have hfac : K^(loss t)*M < a^(4^t)*n^(1/2:ℝ) :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right hKP (by linarith))
      (hN.trans_le (mul_le_mul_of_nonneg_right haP (by positivity)))
  let e : ℝ := (21+43*ε)*(loss t:ℝ)+(6+7*ε)
  calc
    _ ≤ (K*n^(21+43*ε))^(loss t)*(M*n^(6+7*ε)) :=
      mul_le_mul (pow_le_pow_left₀ hF hcost _) hmargin hL (by positivity)
    _ = (K^(loss t)*M)*n^e := by
      rw [scale_pow n K _ _ hn0.le]
      unfold e
      conv_rhs => rw [Real.rpow_add hn0]
      ring
    _ < (a^(4^t)*n^(1/2:ℝ))*n^e := mul_lt_mul_of_pos_right hfac (by positivity)
    _ = a^(4^t)*n^(e+1/2) := by rw [mul_assoc,←Real.rpow_add hn0]; congr 2; ring
    _ ≤ a^(4^t)*n^((7-6*ε)*(4:ℝ)^t) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn hexp) (by positivity)
    _ = (a*n^(7-6*ε))^(4^t) := by
      simpa only [Nat.cast_pow,Nat.cast_ofNat] using (scale_pow n a (7-6*ε) (4^t) hn0.le).symm
    _ ≤ _ := pow_le_pow_left₀ (by positivity) hX _

theorem feasible_horizon {j t T : ℕ} (hT : 0<T)
    (ht : (j/T+1)*t≤j) : t<T := by
  have hd := Nat.mod_add_div j T
  have hr := Nat.mod_lt j hT
  by_contra! h
  have hm := Nat.mul_le_mul_left (j/T+1) h
  rw [Nat.add_mul,one_mul,mul_comm (j/T) T] at hm
  omega

#print axioms exponent_gap
#print axioms safe_round
#print axioms feasible_horizon
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

def initialConstant (ε : ℝ) := min 1 (sourceFloor/binConstant ε)
def costConstant (ε C : ℝ) := max 1 (512*(binConstant ε)^7*16^2*C)
def marginConstant (ε : ℝ) := max 1 (1024*binConstant ε)

/-- Bound all three quantities on the original spectrum, with the
actual dyadic bucket count retained in the natural-number orbit. -/
theorem source_envelopes (P : Finset G) {n ε C D : ℝ}
    (hn : 1≤n) (he : 0<ε) (_hC : 0≤C)
    (hp : 0<P.card) (hP : (P.card:ℝ)≤16*n^(3+3*ε))
    (hD : n^3/4≤D) (h4 : D^4/(4096*n^(5+5*ε))≤(E4 P:ℝ))
    (h8 : (E8 P:ℝ)≤C*n^(15+30*ε)) :
    ∃ j∈range (bucketCount P),
      initialConstant ε*n^(7-6*ε)≤(B P j:ℝ) ∧
      (cost P:ℝ)≤costConstant ε C*n^(21+43*ε) ∧
      ((4*bucketCount P*P.card^2:ℕ):ℝ) ≤ marginConstant ε*n^(6+7*ε) := by
  have hn0 : 0<n := by linarith
  have hA := binConstant_pos he
  have hJ := bin_bound P hn he hp hP
  have hfloor := original_fourth_floor P hn0 hD h4
  obtain ⟨j,hj,hav,_⟩ := popular_band P
  have havR : (E4 P:ℝ)≤(bucketCount P:ℝ)*(B P j:ℝ) := by exact_mod_cast hav
  have hbase : sourceFloor*n^(7-5*ε)≤(binConstant ε*n^ε)*(B P j:ℝ) :=
    hfloor.trans (havR.trans (mul_le_mul_of_nonneg_right hJ (by positivity)))
  have hpos : 0<binConstant ε*n^ε := by positivity
  have hinit : initialConstant ε*n^(7-6*ε)≤(B P j:ℝ) := by
    apply le_of_mul_le_mul_left _ hpos
    calc
      _ ≤ (binConstant ε*n^ε)*((sourceFloor/binConstant ε)*n^(7-6*ε)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)) hpos.le
      _ = sourceFloor*n^(7-5*ε) := by
        rw [show (7-5*ε)=ε+(7-6*ε) by ring,Real.rpow_add hn0]
        field_simp [hA.ne']
      _ ≤ _ := hbase
  have hJ7 := pow_le_pow_left₀ (by positivity : (0:ℝ)≤bucketCount P) hJ 7
  have hP2 := pow_le_pow_left₀ (by positivity : (0:ℝ)≤P.card) hP 2
  have hJ7eq : (binConstant ε*n^ε)^7=(binConstant ε)^7*n^(7*ε) := by
    rw [scale_pow n _ _ _ hn0.le]
    congr 2; push_cast; ring
  have hP2eq : (16*n^(3+3*ε))^2=(16:ℝ)^2*n^(6+6*ε) := by
    rw [scale_pow n _ _ _ hn0.le]
    congr 2; push_cast; ring
  refine ⟨j,hj,hinit,?_,?_⟩
  · unfold cost
    push_cast
    calc
      _ ≤ 512*(binConstant ε*n^ε)^7*(16*n^(3+3*ε))^2*(C*n^(15+30*ε)) := by
        gcongr
      _ = (512*(binConstant ε)^7*16^2*C)*n^(21+43*ε) := by
        rw [hJ7eq,hP2eq]
        conv_rhs => rw [show (21+43*ε)=(7*ε)+(6+6*ε)+(15+30*ε) by ring, Real.rpow_add hn0, Real.rpow_add hn0]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  · push_cast
    calc
      _ ≤ 4*(binConstant ε*n^ε)*(16*n^(3+3*ε))^2 := by gcongr
      _ = (1024*binConstant ε)*n^(6+7*ε) := by
        rw [hP2eq]
        conv_rhs => rw [show (6+7*ε)=ε+(6+6*ε) by ring,Real.rpow_add hn0]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-- The source bounds now force a terminal overlap within a fixed
horizon, with an explicit dimension and epsilon gate. -/
theorem source_orbit (P : Finset G) {n ε C D : ℝ} {T : ℕ}
    (hT : 0<T) (hn : 1≤n) (he : 0<ε) (hC : 0≤C)
    (hsmall : ε*(penalty T:ℝ)≤1/2)
    (hN : (costConstant ε C)^(loss T)*marginConstant ε <
      (initialConstant ε)^(4^T)*n^(1/2:ℝ))
    (hp : 0<P.card) (hP : (P.card:ℝ)≤16*n^(3+3*ε))
    (hD : n^3/4≤D) (h4 : D^4/(4096*n^(5+5*ε))≤(E4 P:ℝ))
    (h8 : (E8 P:ℝ)≤C*n^(15+30*ε)) :
    ∃ j∈range (bucketCount P), ∃ t<T, ∃ z,
      Orbit P (j/T) j t z ∧ z+(j/T+1)*t≤j ∧
      (B P j)^(4^t)≤(cost P)^(loss t)*B P z ∧
      terminalOverlap P (j/T) z := by
  obtain ⟨j,hj,hB,hcost,hm⟩ := source_envelopes P hn he hC hp hP hD h4 h8
  have hapos : 0 < initialConstant ε := lt_min (by norm_num) (div_pos sourceFloor_pos (binConstant_pos he))
  have hbudget : ∀ t : ℕ, (j/T+1)*t≤j →
      (cost P)^(loss t)*(4*bucketCount P*P.card^2)<(B P j)^(4^t) := by
    intro t ht
    have htT := feasible_horizon hT ht
    have h := safe_round hn he.le htT.le hsmall hapos (min_le_left _ _)
      (le_max_left _ _) (le_max_left _ _) (by positivity : (0:ℝ)≤cost P)
      (by positivity : (0:ℝ)≤(4*bucketCount P*P.card^2:ℕ)) hB hcost hm hN
    exact_mod_cast h
  obtain ⟨t,z,ho,hh,hE,ht⟩ := orbit_to_comity P (j/T) j hp hbudget
  exact ⟨j,hj,t,feasible_horizon (j:=j) hT (by omega),z,ho,hh,hE,ht⟩

/-- A concrete sufficient dimension threshold; all coefficients are
explicit and positive once epsilon and the original moment constant are fixed. -/
def dimensionThreshold (ε C : ℝ) (T : ℕ) : ℝ :=
  max 1 ((2*(costConstant ε C)^(loss T)*marginConstant ε/
    (initialConstant ε)^(4^T))^2)

theorem dimension_gate {ε C n : ℝ} {T : ℕ} (he : 0<ε)
    (hN : dimensionThreshold ε C T≤n) :
    (costConstant ε C)^(loss T)*marginConstant ε <
      (initialConstant ε)^(4^T)*n^(1/2:ℝ) := by
  have ha : 0 < initialConstant ε := lt_min (by norm_num) (div_pos sourceFloor_pos (binConstant_pos he))
  have hK : 0 < costConstant ε C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hM : 0 < marginConstant ε := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let x := 2*(costConstant ε C)^(loss T)*marginConstant ε/(initialConstant ε)^(4^T)
  have hx : 0<x := by dsimp [x]; positivity
  have hxN : x^2≤n := (le_max_right _ _).trans hN
  have h := Real.rpow_le_rpow (by positivity : 0≤x^2) hxN (by norm_num : 0≤(1/2:ℝ))
  rw [← Real.rpow_natCast x 2,←Real.rpow_mul hx.le] at h
  norm_num at h
  have hden : 0<(initialConstant ε)^(4^T) := by positivity
  have hh := (div_le_iff₀ hden).mp (show 2*(costConstant ε C)^(loss T)*marginConstant ε/
      (initialConstant ε)^(4^T)≤n^(1/2:ℝ) from h)
  have hprod : 0 < (costConstant ε C)^(loss T)*marginConstant ε := by positivity
  nlinarith only [hh,hprod]

theorem eventual_source_orbit (P : Finset G) {n ε C D : ℝ} {T : ℕ}
    (hT : 0<T) (he : 0<ε) (hC : 0≤C)
    (hsmall : ε*(penalty T:ℝ)≤1/2)
    (hN : dimensionThreshold ε C T≤n)
    (hp : 0<P.card) (hP : (P.card:ℝ)≤16*n^(3+3*ε))
    (hD : n^3/4≤D) (h4 : D^4/(4096*n^(5+5*ε))≤(E4 P:ℝ))
    (h8 : (E8 P:ℝ)≤C*n^(15+30*ε)) :
    ∃ j∈range (bucketCount P), ∃ t<T, ∃ z,
      Orbit P (j/T) j t z ∧ z+(j/T+1)*t≤j ∧
      (B P j)^(4^t)≤(cost P)^(loss t)*B P z ∧
      terminalOverlap P (j/T) z :=
  source_orbit P hT ((le_max_left _ _).trans hN) he hC hsmall
    (dimension_gate he hN) hp hP hD h4 h8

#print axioms eventual_source_orbit
#print axioms dimension_gate
#print axioms source_envelopes
#print axioms source_orbit

end SpectrumOrbitBudget

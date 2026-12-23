import SpectrumOrbitBudget

/-! The terminal band is compared with its own height. All source
moments and energy losses refer to the same finite spectrum. -/
noncomputable section
open scoped Classical BigOperators
open Finset SpectrumDifferenceFibers SpectrumCommonAnchors SpectrumOverlapBand
open SpectrumRecoveredScale SpectrumComity SpectrumHeightOrbit SpectrumOrbitBudget
namespace SpectrumTerminalScale

def charge (T : ℕ) : ℕ := 6*4^T+43*loss T
def retainedConstant (ε C : ℝ) (T : ℕ) : ℝ :=
  (initialConstant ε)^(4^T)/(costConstant ε C)^(loss T)

theorem charge_mono {t T : ℕ} (ht : t≤T) : charge t≤charge T := by
  have h := penalty_mono ht
  unfold penalty at h
  unfold charge
  omega

theorem retained_pos {ε C : ℝ} {T : ℕ} (he : 0<ε) :
    0 < retainedConstant ε C T := by
  have ha : 0 < initialConstant ε := lt_min (by norm_num) (div_pos sourceFloor_pos (binConstant_pos he))
  have hK : 0 < costConstant ε C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  unfold retainedConstant
  positivity

theorem terminal_exponent (ε : ℝ) (t : ℕ) :
    (7-6*ε)*(4:ℝ)^t=(21+43*ε)*(loss t:ℝ)+(7-ε*(charge t:ℝ)) := by
  have h : (3:ℝ)*(loss t:ℝ)+1=(4:ℝ)^t := by exact_mod_cast loss_identity t
  unfold charge
  push_cast
  linarith only [h]

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- The original energy scale survives every admitted step, up to the
explicit finite-horizon exponent loss. -/
theorem retained_floor (P : Finset G) {n ε C : ℝ} {j t z gap T : ℕ}
    (hn : 1≤n) (he : 0<ε) (ht : t≤T)
    (ho : Orbit P gap j t z)
    (hB : initialConstant ε*n^(7-6*ε)≤(B P j:ℝ))
    (hcost : (cost P:ℝ)≤costConstant ε C*n^(21+43*ε)) :
    retainedConstant ε C T*n^(7-ε*(charge T:ℝ))≤(B P z:ℝ) := by
  have hn0 : 0<n := by linarith
  have ha : 0 < initialConstant ε := lt_min (by norm_num) (div_pos sourceFloor_pos (binConstant_pos he))
  have ha1 : initialConstant ε≤1 := min_le_left _ _
  have hK : 1≤costConstant ε C := le_max_left _ _
  have hK0 : 0<costConstant ε C := by linarith
  have hpow : (4:ℕ)^t≤4^T := Nat.pow_le_pow_right (by decide) ht
  have hA := pow_le_pow_of_le_one ha.le ha1 hpow
  have hF := pow_le_pow_right₀ hK (loss_mono ht)
  have hCexp : (charge t:ℝ)≤charge T := by exact_mod_cast charge_mono ht
  have hx : 7-ε*(charge T:ℝ)≤7-ε*(charge t:ℝ) := by nlinarith only [mul_le_mul_of_nonneg_left hCexp he.le]
  have hE : (B P j:ℝ)^(4^t)≤(cost P:ℝ)^(loss t)*(B P z:ℝ) := by exact_mod_cast orbit_energy ho
  have hleft := pow_le_pow_left₀ (by positivity : 0 ≤ initialConstant ε*n^(7-6*ε)) hB (4^t)
  have hright := pow_le_pow_left₀ (by positivity : (0:ℝ)≤cost P) hcost (loss t)
  rw [scale_pow n _ _ _ hn0.le] at hleft hright
  push_cast at hleft
  rw [terminal_exponent ε t,Real.rpow_add hn0] at hleft
  let f := n^((21+43*ε)*(loss t:ℝ))
  have hf : 0<f := by dsimp [f]; positivity
  have hmain : (initialConstant ε)^(4^t)*n^(7-ε*(charge t:ℝ))≤
      (costConstant ε C)^(loss t)*(B P z:ℝ) := by
    apply le_of_mul_le_mul_left _ hf
    calc
      _ = (initialConstant ε)^(4^t)*(f*n^(7-ε*(charge t:ℝ))) := by ring
      _ ≤ (B P j:ℝ)^(4^t) := hleft
      _ ≤ (cost P:ℝ)^(loss t)*(B P z:ℝ) := hE
      _ ≤ (costConstant ε C)^(loss t)*f*(B P z:ℝ) :=
        mul_le_mul_of_nonneg_right hright (by positivity)
      _ = _ := by ring
  apply le_of_mul_le_mul_left _ (show 0<(costConstant ε C)^(loss T) by positivity)
  calc
    _ = (initialConstant ε)^(4^T)*n^(7-ε*(charge T:ℝ)) := by
      unfold retainedConstant
      field_simp
    _ ≤ (initialConstant ε)^(4^t)*n^(7-ε*(charge t:ℝ)) :=
      mul_le_mul hA (Real.rpow_le_rpow_of_exponent_le hn hx) (by positivity) (by positivity)
    _ ≤ (costConstant ε C)^(loss t)*(B P z:ℝ) := hmain
    _ ≤ _ := mul_le_mul_of_nonneg_right hF (by positivity)

/-- Undoing the cutoff recovers the actual height with the exact
2^gap loss, even when natural subtraction saturated at zero. -/
theorem cutoff_height (z gap : ℕ) :
    (2:ℝ)^z≤(2:ℝ)^(z-gap)*(2:ℝ)^gap := by
  rw [←pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem terminal_height_ratio (P : Finset G) {gap z k : ℕ}
    (h : substantial P z k (z-gap)) :
    ((2:ℝ)^z)^2*(B P z:ℝ)^4 <
      512*(bucketCount P:ℝ)^6*(P.card:ℝ)^2*(E4 P:ℝ)*(E8 P:ℝ)*
        ((2:ℝ)^k)^2*((2:ℝ)^gap)^2 := by
  have hs : ((2:ℝ)^(z-gap))^2*(B P z:ℝ)^4 <
      512*(bucketCount P:ℝ)^6*(P.card:ℝ)^2*(E4 P:ℝ)*(E8 P:ℝ)*((2:ℝ)^k)^2 := by
    exact_mod_cast h
  have hh := pow_le_pow_left₀ (by positivity : 0≤(2:ℝ)^z) (cutoff_height z gap) 2
  calc
    _ ≤ (((2:ℝ)^(z-gap))*((2:ℝ)^gap))^2*(B P z:ℝ)^4 :=
      mul_le_mul_of_nonneg_right hh (by positivity)
    _ = (((2:ℝ)^(z-gap))^2*(B P z:ℝ)^4)*((2:ℝ)^gap)^2 := by ring
    _ < _ := mul_lt_mul_of_pos_right hs (by positivity)

omit [AddCommGroup G] [Fintype G] [DecidableEq G] in
/-- The fixed horizon permits at most the T-th root of the initial
height as cutoff slack; the bound does not depend on the terminal bin. -/
theorem gap_scale (P : Finset G) {j T : ℕ} (hT : 0<T)
    (hp : 0<P.card) (hj : j∈range (bucketCount P)) :
    (2:ℝ)^(j/T)≤(P.card:ℝ)^(1/(T:ℝ)) := by
  have hj' : j≤Nat.log 2 P.card := by
    have h := mem_range.mp hj
    unfold bucketCount at h
    omega
  have hpow : (2:ℕ)^j≤P.card := (Nat.pow_le_pow_right (by decide) hj').trans
    (Nat.pow_log_le_self 2 (Nat.ne_of_gt hp))
  have hdiv : (j/T)*T≤j := Nat.div_mul_le_self j T
  have hnat : ((2:ℕ)^(j/T))^T≤P.card := by
    rw [←pow_mul]
    exact (Nat.pow_le_pow_right (by decide) hdiv).trans hpow
  have hr : ((2:ℝ)^(j/T))^T≤(P.card:ℝ) := by exact_mod_cast hnat
  have hT0 : 0<(T:ℝ) := by exact_mod_cast hT
  have h := Real.rpow_le_rpow (by positivity : 0≤((2:ℝ)^(j/T))^T) hr
    (by positivity : 0≤1/(T:ℝ))
  rw [←Real.rpow_natCast,←Real.rpow_mul (by positivity : 0≤(2:ℝ)^(j/T)),
    show (T:ℝ)*(1/(T:ℝ))=1 by field_simp,Real.rpow_one] at h
  exact h

/-- Carry the original source witnesses into the terminal class, rather
than merely asserting that some comity outcome exists. -/
theorem eventual_terminal_scale (P : Finset G) {n ε C D : ℝ} {T : ℕ}
    (hT : 0<T) (he : 0<ε) (hC : 0≤C)
    (hsmall : ε*(penalty T:ℝ)≤1/2)
    (hN : dimensionThreshold ε C T≤n)
    (hp : 0<P.card) (hP : (P.card:ℝ)≤16*n^(3+3*ε))
    (hD : n^3/4≤D) (h4 : D^4/(4096*n^(5+5*ε))≤(E4 P:ℝ))
    (h8 : (E8 P:ℝ)≤C*n^(15+30*ε)) :
    ∃ j∈range (bucketCount P), ∃ t<T, ∃ z, ∃ k∈range (bucketCount P),
      Orbit P (j/T) j t z ∧ z+(j/T+1)*t≤j ∧
      retainedConstant ε C T*n^(7-ε*(charge T:ℝ))≤(B P z:ℝ) ∧
      0<offDiagonal P z ∧
      offDiagonal P z≤bucketCount P*2^(k+1)*(overlapBand P z k).card ∧
      (B P z)^4≤256*(bucketCount P)^6*P.card^4*E8 P*2^k ∧
      ((2:ℝ)^z)^2*(B P z:ℝ)^4 <
        512*(bucketCount P:ℝ)^6*(P.card:ℝ)^2*(E4 P:ℝ)*(E8 P:ℝ)*
          ((2:ℝ)^k)^2*((P.card:ℝ)^(1/(T:ℝ)))^2 := by
  have hn : 1≤n := (le_max_left _ _).trans hN
  obtain ⟨j,hj,hB,hcost,hm⟩ := source_envelopes P hn he hC hp hP hD h4 h8
  have ha : 0 < initialConstant ε := lt_min (by norm_num) (div_pos sourceFloor_pos (binConstant_pos he))
  have hbudget : ∀ t : ℕ, (j/T+1)*t≤j →
      (cost P)^(loss t)*(4*bucketCount P*P.card^2)<(B P j)^(4^t) := by
    intro t ht
    have htT := feasible_horizon hT ht
    have h := safe_round hn he.le htT.le hsmall ha (min_le_left _ _)
      (le_max_left _ _) (le_max_left _ _) (by positivity : (0:ℝ)≤cost P)
      (by positivity : (0:ℝ)≤(4*bucketCount P*P.card^2:ℕ)) hB hcost hm (dimension_gate he hN)
    exact_mod_cast h
  obtain ⟨t,z,ho,hh,_,k,hk,hpos,hmass,hlower,hsub⟩ := orbit_to_comity P (j/T) j hp hbudget
  have ht := feasible_horizon (j:=j) hT (by omega : (j/T+1)*t≤j)
  have hfloor := retained_floor P hn he ht.le ho hB hcost
  refine ⟨j,hj,t,ht,z,k,hk,ho,hh,hfloor,hpos,hmass,hlower,?_⟩
  exact (terminal_height_ratio P hsub).trans_le (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (gap_scale P hT hp hj) 2) (by positivity))

/-- Substitute the original source upper envelopes and cancel the
common n^28 scale. The remaining loss is explicitly polynomial with
exponent proportional to epsilon, plus the bounded cutoff slack. -/
theorem source_ratio (P : Finset G) {n ε C U : ℝ} {T z k : ℕ}
    (hn : 1≤n) (he : 0<ε) (_hC : 0≤C) (hU : 0≤U)
    (hp : 0<P.card) (hP : (P.card:ℝ)≤16*n^(3+3*ε))
    (h4 : (E4 P:ℝ)≤U*n^(7+12*ε))
    (h8 : (E8 P:ℝ)≤C*n^(15+30*ε))
    (hfloor : retainedConstant ε C T*n^(7-ε*(charge T:ℝ))≤(B P z:ℝ))
    (hratio : ((2:ℝ)^z)^2*(B P z:ℝ)^4 <
        512*(bucketCount P:ℝ)^6*(P.card:ℝ)^2*(E4 P:ℝ)*(E8 P:ℝ)*
          ((2:ℝ)^k)^2*((P.card:ℝ)^(1/(T:ℝ)))^2) :
    ((2:ℝ)^z)^2*(retainedConstant ε C T)^4 <
      (512*(binConstant ε)^6*16^2*U*C)*((2:ℝ)^k)^2*
        ((P.card:ℝ)^(1/(T:ℝ)))^2*n^((54+4*(charge T:ℝ))*ε) := by
  have hn0 : 0<n := by linarith
  have hA := binConstant_pos he
  have hret : 0 < retainedConstant ε C T := retained_pos he
  have hJ := bin_bound P hn he hp hP
  have hJ6 := pow_le_pow_left₀ (by positivity : (0:ℝ)≤bucketCount P) hJ 6
  have hP2 := pow_le_pow_left₀ (by positivity : (0:ℝ)≤P.card) hP 2
  have hB4 := pow_le_pow_left₀ (by positivity : 0 ≤ retainedConstant ε C T*n^(7-ε*(charge T:ℝ))) hfloor 4
  have hcoeff :
      512*(bucketCount P:ℝ)^6*(P.card:ℝ)^2*(E4 P:ℝ)*(E8 P:ℝ) ≤
        (512*(binConstant ε)^6*16^2*U*C)*n^(28+54*ε) := by
    calc
      _ ≤ 512*(binConstant ε*n^ε)^6*(16*n^(3+3*ε))^2*
        (U*n^(7+12*ε))*(C*n^(15+30*ε)) := by gcongr
      _ = _ := by
        rw [scale_pow n (binConstant ε) ε 6 hn0.le,scale_pow n 16 (3+3*ε) 2 hn0.le]
        push_cast
        conv_rhs => rw [show (28+54*ε)=ε*6+(3+3*ε)*2+(7+12*ε)+(15+30*ε) by ring,
          Real.rpow_add hn0,Real.rpow_add hn0,Real.rpow_add hn0]
        ring
  let f := n^(28-4*ε*(charge T:ℝ))
  have hf : 0<f := by dsimp [f]; positivity
  apply lt_of_mul_lt_mul_left _ hf.le
  calc
    _ = ((2:ℝ)^z)^2*(retainedConstant ε C T*n^(7-ε*(charge T:ℝ)))^4 := by
      rw [scale_pow n _ _ _ hn0.le]
      unfold f
      push_cast
      have h : (28-4*ε*(charge T:ℝ))=(7-ε*(charge T:ℝ))*4 := by ring
      rw [h]
      ring
    _ ≤ ((2:ℝ)^z)^2*(B P z:ℝ)^4 := mul_le_mul_of_nonneg_left hB4 (by positivity)
    _ < _ := hratio
    _ ≤ ((512*(binConstant ε)^6*16^2*U*C)*n^(28+54*ε))*((2:ℝ)^k)^2*((P.card:ℝ)^(1/(T:ℝ)))^2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoeff (by positivity)) (by positivity)
    _ = _ := by
      unfold f
      have h : n^(28+54*ε)=n^(28-4*ε*(charge T:ℝ))*n^((54+4*(charge T:ℝ))*ε) := by
        rw [←Real.rpow_add hn0]
        congr 1
        ring
      rw [h]
      ring

#print axioms source_ratio
#print axioms eventual_terminal_scale
#print axioms gap_scale
#print axioms retained_floor
#print axioms terminal_height_ratio
end SpectrumTerminalScale

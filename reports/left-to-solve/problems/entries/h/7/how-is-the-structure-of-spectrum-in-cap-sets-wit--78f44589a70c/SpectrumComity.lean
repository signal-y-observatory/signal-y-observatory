import SpectrumRecoveredScale

/-! Bateman–Katz §6. Eliminate the graph and overlap class sizes
using the same original spectrum, exact finite counts, and both moments.
A large fourth moment rules out a diagonal-only explanation. -/
noncomputable section
open scoped Classical BigOperators
open Finset SpectrumDifferenceFibers SpectrumCommonAnchors SpectrumOverlapBand
open SpectrumRecoveredScale
namespace SpectrumComity

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- A source size margin ensures that the selected energy band has
enough graph edges to absorb the diagonal in the overlap count. -/
theorem popular_nondiagonal (P : Finset G)
    (hlarge : 4*bucketCount P*P.card^2 < E4 P) :
    ∃ j∈range (bucketCount P),
      E4 P ≤ bucketCount P*2^(j+1)*(graphPairs P j).card ∧
      2^j ≤ P.card ∧ 2*P.card < (graphPairs P j).card := by
  obtain ⟨j,hj,_,he⟩ := popular_band P
  change E4 P ≤ bucketCount P*2^(j+1)*(graphPairs P j).card at he
  have hg : 0<(graphPairs P j).card := by
    by_contra! hn
    have hz : (graphPairs P j).card=0 := by omega
    rw [hz,mul_zero] at he
    omega
  obtain ⟨a,ha⟩ := card_pos.mp hg
  have hb : displacement P a ∈ band P j := (mem_filter.mp ha).2
  have hr := (mem_filter.mp hb).2.1.trans (multiplicity_le_card P _)
  refine ⟨j,hj,he,hr,?_⟩
  by_contra! hsmall
  have h : E4 P ≤ 4*bucketCount P*P.card^2 := by
    calc
      _ ≤ bucketCount P*2^(j+1)*(graphPairs P j).card := he
      _ = (2*bucketCount P)*(2^j*(graphPairs P j).card) := by rw [pow_succ]; ring
      _ ≤ (2*bucketCount P)*(P.card*(2*P.card)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul hr hsmall)
      _ = _ := by ring
  exact (Nat.not_le_of_lt hlarge) h

theorem off_diagonal_absorb (P : Finset G) (j : ℕ)
    (hg : 2*P.card ≤ (graphPairs P j).card) :
    (graphPairs P j).card^2 ≤ 2*P.card*offDiagonal P j := by
  have h := offDiagonal_lower P j
  have hdiag : 2*(P.card*(graphPairs P j).card) ≤ (graphPairs P j).card^2 := by
    rw [pow_two,← mul_assoc]
    exact Nat.mul_le_mul_right _ hg
  nlinarith only [h,hdiag]

theorem off_diagonal_positive (P : Finset G) (j : ℕ)
    (hg : 2*P.card < (graphPairs P j).card) : 0<offDiagonal P j := by
  have h := off_diagonal_absorb P j hg.le
  by_contra! hn
  have hz : offDiagonal P j=0 := by omega
  rw [hz,mul_zero] at h
  have hp : 0 < (graphPairs P j).card^2 := Nat.pow_pos (by omega)
  omega

/-- Fourth energy forces overlap mass without discarding diagonal
terms until the strict graph-size margin has been supplied. -/
theorem energy_overlap (P : Finset G) (j : ℕ)
    (he : E4 P ≤ bucketCount P*2^(j+1)*(graphPairs P j).card)
    (hg : 2*P.card ≤ (graphPairs P j).card) :
    (E4 P)^4 ≤ 64*(bucketCount P)^4*P.card^2*(2^j)^4*(offDiagonal P j)^2 := by
  have h := off_diagonal_absorb P j hg
  calc
    _ ≤ (bucketCount P*2^(j+1)*(graphPairs P j).card)^4 := Nat.pow_le_pow_left he 4
    _ = (16*(bucketCount P)^4*(2^j)^4)*((graphPairs P j).card^2)^2 := by rw [pow_succ]; ring
    _ ≤ (16*(bucketCount P)^4*(2^j)^4)*(2*P.card*offDiagonal P j)^2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 2)
    _ = _ := by ring

/-- The lower overlap scale follows from the two-address budget and
the eight-address bound. All factors, including both logarithmic
pigeonhole losses, are carried explicitly. -/
theorem overlap_scale_lower (P : Finset G) (j k : ℕ)
    (he : E4 P ≤ bucketCount P*2^(j+1)*(graphPairs P j).card)
    (hg : 2*P.card ≤ (graphPairs P j).card)
    (hm : offDiagonal P j ≤ bucketCount P*2^(k+1)*(overlapBand P j k).card) :
    (E4 P)^4 ≤ 256*(bucketCount P)^6*P.card^4*E8 P*2^k := by
  calc
    _ ≤ 64*(bucketCount P)^4*P.card^2*(2^j)^4*(offDiagonal P j)^2 :=
      energy_overlap P j he hg
    _ = (64*(bucketCount P)^4*P.card^2)*((2^j)^4*(offDiagonal P j)^2) := by ring
    _ ≤ (64*(bucketCount P)^4*P.card^2)*(4*(bucketCount P)^2*2^k*P.card^2*E8 P) :=
      Nat.mul_le_mul_left _ (overlap_mass_pair_ceiling P j k hm)
    _ = _ := by ring

/-- A direct numerical comparison of the initial height and overlap
height forces the previously checked strict descent. -/
theorem descends_if_small_overlap (P : Finset G) (j k : ℕ)
    (hp : 0<P.card)
    (he : E4 P ≤ bucketCount P*2^(j+1)*(graphPairs P j).card)
    (hg : 2*P.card < (graphPairs P j).card)
    (hm : offDiagonal P j ≤ bucketCount P*2^(k+1)*(overlapBand P j k).card)
    (hcut : 512*(bucketCount P)^6*P.card^2*E8 P*(2^k)^2 ≤
      (2^j)^2*(E4 P)^3) :
    ∃ l<j, (refined P j k (2^j) l).Nonempty ∧
      (recovered P j k).card ≤ 2*bucketCount P*(refined P j k (2^j) l).card := by
  apply descent_from_mass P j k hm (off_diagonal_positive P j hg)
  let F : ℕ := 64*(bucketCount P)^4*P.card^2
  have hF : 0<F := by
    unfold F
    have hJ : 0<bucketCount P := by unfold bucketCount; omega
    positivity
  refine Nat.le_of_mul_le_mul_left (c := F) ?_ hF
  calc
    F*(2*E4 P*E8 P*(bucketCount P*2^(k+1))^2) =
      E4 P*(512*(bucketCount P)^6*P.card^2*E8 P*(2^k)^2) := by unfold F; rw [pow_succ]; ring
    _ ≤ E4 P*((2^j)^2*(E4 P)^3) := Nat.mul_le_mul_left _ hcut
    _ = (2^j)^2*(E4 P)^4 := by ring
    _ ≤ (2^j)^2*(64*(bucketCount P)^4*P.card^2*(2^j)^4*(offDiagonal P j)^2) :=
      Nat.mul_le_mul_left _ (energy_overlap P j he hg.le)
    _ = _ := by unfold F; ring

/-- Finite alternative: a selected overlap is substantial relative to
the initial height, or a nonempty strictly lower dyadic band is found.
The source size margin is separate from the moment comparison. -/
theorem finite_comity_or_descent (P : Finset G)
    (hp : 0<P.card) (hlarge : 4*bucketCount P*P.card^2 < E4 P) :
    ∃ j∈range (bucketCount P), ∃ k∈range (bucketCount P),
      E4 P ≤ bucketCount P*2^(j+1)*(graphPairs P j).card ∧
      0<offDiagonal P j ∧
      offDiagonal P j ≤ bucketCount P*2^(k+1)*(overlapBand P j k).card ∧
      (E4 P)^4 ≤ 256*(bucketCount P)^6*P.card^4*E8 P*2^k ∧
      ((∃ l<j, (refined P j k (2^j) l).Nonempty ∧
          (recovered P j k).card ≤ 2*bucketCount P*(refined P j k (2^j) l).card) ∨
        (2^j)^2*(E4 P)^3 < 512*(bucketCount P)^6*P.card^2*E8 P*(2^k)^2) := by
  obtain ⟨j,hj,he,_,hg⟩ := popular_nondiagonal P hlarge
  obtain ⟨k,hk,_,hm⟩ := popular_overlap P j
  refine ⟨j,hj,k,hk,he,off_diagonal_positive P j hg,hm,
    overlap_scale_lower P j k he hg.le hm,?_⟩
  by_cases hcut : 512*(bucketCount P)^6*P.card^2*E8 P*(2^k)^2 ≤
      (2^j)^2*(E4 P)^3
  · exact Or.inl (descends_if_small_overlap P j k hp he hg hm hcut)
  · exact Or.inr (lt_of_not_ge hcut)

#print axioms popular_nondiagonal
#print axioms off_diagonal_absorb
#print axioms energy_overlap
#print axioms overlap_scale_lower
#print axioms descends_if_small_overlap
#print axioms finite_comity_or_descent

/-! Source exponent substitution. Keep J = the actual number of
dyadic bins rather than silently absorbing logarithmic factors. -/
def sourceFloor : ℝ := 1/1048576

theorem sourceFloor_pos : 0<sourceFloor := by norm_num [sourceFloor]

theorem scale_pow (n a x : ℝ) (i : ℕ) (hn : 0≤n) :
    (a*n^x)^i = a^i*n^(x*(i:ℝ)) := by
  rw [mul_pow,← Real.rpow_natCast (n^x) i,← Real.rpow_mul hn]

omit [Fintype G] in
/-- The robust-source lower estimate for Q=P yields the same fourth
moment floor with an explicit constant, using |D| ≥ n³/4. -/
theorem original_fourth_floor (P : Finset G) {n ε D : ℝ} (hn : 0<n)
    (hD : n^3/4≤D)
    (h4 : D^4/(4096*n^(5+5*ε))≤(E4 P:ℝ)) :
    sourceFloor*n^(7-5*ε) ≤ (E4 P:ℝ) := by
  have hD4 := pow_le_pow_left₀ (by positivity : 0≤n^3/4) hD 4
  have hden : 0<4096*n^(5+5*ε) := by positivity
  have h12 : (n^3)^4 = n^(12:ℝ) := by
    calc
      _ = n^(12:ℕ) := by ring
      _ = _ := by simp
  have hsplit : n^(7-5*ε)*n^(5+5*ε)=n^(12:ℝ) := by
    rw [← Real.rpow_add hn]; congr 1; ring
  have heq : sourceFloor*n^(7-5*ε)=(n^3/4)^4/(4096*n^(5+5*ε)) := by
    apply (eq_div_iff hden.ne').2
    unfold sourceFloor
    rw [div_pow,h12,←hsplit]
    ring
  rw [heq]
  exact (div_le_div_of_nonneg_right hD4 hden.le).trans h4

omit [Fintype G] in
/-- A sufficient original-scale margin removes diagonal domination.
The actual bin count remains visible in the condition. -/
theorem source_size_margin (P : Finset G) {n ε : ℝ} (hn : 0<n)
    (hP : (P.card:ℝ)≤16*n^(3+3*ε))
    (h4 : sourceFloor*n^(7-5*ε)≤(E4 P:ℝ))
    (hm : 1024*(bucketCount P:ℝ)<sourceFloor*n^(1-11*ε)) :
    4*bucketCount P*P.card^2 < E4 P := by
  have hP2 := pow_le_pow_left₀ (by positivity : (0:ℝ)≤P.card) hP 2
  have hpow : (16*n^(3+3*ε))^2=256*n^(6+6*ε) := by
    rw [scale_pow n 16 (3+3*ε) 2 hn.le]
    congr 1 <;> push_cast <;> ring
  have hsplit : n^(1-11*ε)*n^(6+6*ε)=n^(7-5*ε) := by
    rw [← Real.rpow_add hn]; congr 1; ring
  have hreal : 4*(bucketCount P:ℝ)*(P.card:ℝ)^2<(E4 P:ℝ) := by
    calc
      _ ≤ 4*(bucketCount P:ℝ)*(16*n^(3+3*ε))^2 :=
        mul_le_mul_of_nonneg_left hP2 (by positivity)
      _ = (1024*(bucketCount P:ℝ))*n^(6+6*ε) := by rw [hpow]; ring
      _ < (sourceFloor*n^(1-11*ε))*n^(6+6*ε) :=
        mul_lt_mul_of_pos_right hm (Real.rpow_pos_of_pos hn _)
      _ = sourceFloor*n^(7-5*ε) := by rw [mul_assoc,hsplit]
      _ ≤ _ := h4
  exact_mod_cast hreal

omit [Fintype G] in
/-- The two-address ceiling gives the explicit lower bound on the
overlap scale q=2^k: the loss in its power of n is 62ε. -/
theorem source_overlap_lower (P : Finset G) (k : ℕ) {n ε C : ℝ} (hn : 0<n)
    (hP : (P.card:ℝ)≤16*n^(3+3*ε))
    (h4 : sourceFloor*n^(7-5*ε)≤(E4 P:ℝ))
    (h8 : (E8 P:ℝ)≤C*n^(15+30*ε))
    (hfinite : (E4 P)^4≤256*(bucketCount P)^6*P.card^4*E8 P*2^k) :
    sourceFloor^4*n^(1-62*ε) ≤
      256*16^4*C*(bucketCount P:ℝ)^6*(2:ℝ)^k := by
  have hL := pow_le_pow_left₀ (by positivity [sourceFloor_pos] : 0≤sourceFloor*n^(7-5*ε)) h4 4
  have hP4 := pow_le_pow_left₀ (by positivity : (0:ℝ)≤P.card) hP 4
  have hreal : (E4 P:ℝ)^4≤256*(bucketCount P:ℝ)^6*(P.card:ℝ)^4*(E8 P:ℝ)*(2:ℝ)^k := by
    exact_mod_cast hfinite
  have hprod := mul_le_mul hP4 h8 (by positivity : (0:ℝ)≤E8 P)
    (by positivity : 0≤(16*n^(3+3*ε))^4)
  have hpowL : (sourceFloor*n^(7-5*ε))^4=sourceFloor^4*n^(28-20*ε) := by
    rw [scale_pow n sourceFloor (7-5*ε) 4 hn.le]; congr 2; push_cast; ring
  have hpowP : (16*n^(3+3*ε))^4=16^4*n^(12+12*ε) := by
    rw [scale_pow n 16 (3+3*ε) 4 hn.le]; congr 2; push_cast; ring
  have hsplit : n^(12+12*ε)*n^(15+30*ε)=n^(27+42*ε) := by
    rw [← Real.rpow_add hn]; congr 1; ring
  have hsplit' : n^(1-62*ε)*n^(27+42*ε)=n^(28-20*ε) := by
    rw [← Real.rpow_add hn]; congr 1; ring
  have hchain : sourceFloor^4*n^(28-20*ε) ≤
      (256*16^4*C*(bucketCount P:ℝ)^6*(2:ℝ)^k)*n^(27+42*ε) := by
    rw [← hpowL]
    calc
      _ ≤ _ := hL.trans hreal
      _ = (256*(bucketCount P:ℝ)^6*(2:ℝ)^k)*((P.card:ℝ)^4*(E8 P:ℝ)) := by ring
      _ ≤ (256*(bucketCount P:ℝ)^6*(2:ℝ)^k)*((16*n^(3+3*ε))^4*(C*n^(15+30*ε))) :=
        mul_le_mul_of_nonneg_left hprod (by positivity)
      _ = _ := by rw [hpowP,←hsplit]; ring
  apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hn (27+42*ε))
  rwa [mul_assoc,hsplit']

omit [Fintype G] in
/-- If the lower-height gate does not pass, q² must be large relative
to r². The 51ε power loss is explicit, and J is not hidden. -/
theorem source_comity_bound (P : Finset G) (j k : ℕ) {n ε C : ℝ} (hn : 0<n)
    (hP : (P.card:ℝ)≤16*n^(3+3*ε))
    (h4 : sourceFloor*n^(7-5*ε)≤(E4 P:ℝ))
    (h8 : (E8 P:ℝ)≤C*n^(15+30*ε))
    (hfinite : (2^j)^2*(E4 P)^3 < 512*(bucketCount P)^6*P.card^2*E8 P*(2^k)^2) :
    sourceFloor^3*((2:ℝ)^j)^2 <
      512*16^2*C*(bucketCount P:ℝ)^6*((2:ℝ)^k)^2*n^(51*ε) := by
  have hL := pow_le_pow_left₀ (by positivity [sourceFloor_pos] : 0≤sourceFloor*n^(7-5*ε)) h4 3
  have hP2 := pow_le_pow_left₀ (by positivity : (0:ℝ)≤P.card) hP 2
  have hreal : ((2:ℝ)^j)^2*(E4 P:ℝ)^3<
      512*(bucketCount P:ℝ)^6*(P.card:ℝ)^2*(E8 P:ℝ)*((2:ℝ)^k)^2 := by
    exact_mod_cast hfinite
  have hprod := mul_le_mul hP2 h8 (by positivity : (0:ℝ)≤E8 P)
    (by positivity : 0≤(16*n^(3+3*ε))^2)
  have hpowL : (sourceFloor*n^(7-5*ε))^3=sourceFloor^3*n^(21-15*ε) := by
    rw [scale_pow n sourceFloor (7-5*ε) 3 hn.le]; congr 2; push_cast; ring
  have hpowP : (16*n^(3+3*ε))^2=16^2*n^(6+6*ε) := by
    rw [scale_pow n 16 (3+3*ε) 2 hn.le]; congr 2; push_cast; ring
  have hsplit : n^(6+6*ε)*n^(15+30*ε)=n^(21+36*ε) := by
    rw [← Real.rpow_add hn]; congr 1; ring
  have hsplit' : n^(51*ε)*n^(21-15*ε)=n^(21+36*ε) := by
    rw [← Real.rpow_add hn]; congr 1; ring
  have hchain : (sourceFloor^3*((2:ℝ)^j)^2)*n^(21-15*ε) <
      (512*16^2*C*(bucketCount P:ℝ)^6*((2:ℝ)^k)^2)*n^(21+36*ε) := by
    calc
      _ = ((2:ℝ)^j)^2*(sourceFloor*n^(7-5*ε))^3 := by rw [hpowL]; ring
      _ ≤ ((2:ℝ)^j)^2*(E4 P:ℝ)^3 := mul_le_mul_of_nonneg_left hL (by positivity)
      _ < _ := hreal
      _ = (512*(bucketCount P:ℝ)^6*((2:ℝ)^k)^2)*((P.card:ℝ)^2*(E8 P:ℝ)) := by ring
      _ ≤ (512*(bucketCount P:ℝ)^6*((2:ℝ)^k)^2)*((16*n^(3+3*ε))^2*(C*n^(15+30*ε))) :=
        mul_le_mul_of_nonneg_left hprod (by positivity)
      _ = _ := by rw [hpowP,←hsplit]; ring
  apply lt_of_mul_lt_mul_right _ (Real.rpow_nonneg hn.le (21-15*ε))
  calc
    _ < _ := hchain
    _ = _ := by rw [←hsplit']; ring

/-- Source-scale version of the finite alternative. The only extra
size gate is written with the actual dyadic bin count. -/
theorem source_comity_or_descent (P : Finset G) {n ε C D : ℝ} (hn : 0<n)
    (hp : 0<P.card)
    (hP : (P.card:ℝ)≤16*n^(3+3*ε))
    (hD : n^3/4≤D)
    (h4 : D^4/(4096*n^(5+5*ε))≤(E4 P:ℝ))
    (h8 : (E8 P:ℝ)≤C*n^(15+30*ε))
    (hm : 1024*(bucketCount P:ℝ)<sourceFloor*n^(1-11*ε)) :
    ∃ j∈range (bucketCount P), ∃ k∈range (bucketCount P),
      0<offDiagonal P j ∧
      offDiagonal P j ≤ bucketCount P*2^(k+1)*(overlapBand P j k).card ∧
      sourceFloor^4*n^(1-62*ε) ≤ 256*16^4*C*(bucketCount P:ℝ)^6*(2:ℝ)^k ∧
      ((∃ l<j, (refined P j k (2^j) l).Nonempty ∧
          (recovered P j k).card ≤ 2*bucketCount P*(refined P j k (2^j) l).card) ∨
       sourceFloor^3*((2:ℝ)^j)^2 <
          512*16^2*C*(bucketCount P:ℝ)^6*((2:ℝ)^k)^2*n^(51*ε)) := by
  have hlo := original_fourth_floor P hn hD h4
  have hlarge := source_size_margin P hn hP hlo hm
  obtain ⟨j,hj,k,hk,_,ho,hband,hlow,halt⟩ := finite_comity_or_descent P hp hlarge
  refine ⟨j,hj,k,hk,ho,hband,source_overlap_lower P k hn hP hlo h8 hlow,?_⟩
  rcases halt with h|h
  · exact Or.inl h
  · exact Or.inr (source_comity_bound P j k hn hP hlo h8 h)

#print axioms original_fourth_floor
#print axioms source_size_margin
#print axioms source_overlap_lower
#print axioms source_comity_bound
#print axioms source_comity_or_descent


/-- A positive explicit bound on the logarithmic bin count. -/
def binConstant (ε : ℝ) : ℝ := 5+(3+3*ε)/(ε*Real.log 2)

theorem binConstant_pos {ε : ℝ} (hε : 0<ε) : 0<binConstant ε := by
  unfold binConstant
  positivity [Real.log_pos (by norm_num : (1:ℝ)<2)]

omit [AddCommGroup G] [Fintype G] [DecidableEq G] in
/-- Absorb the bin count using log(n^ε) ≤ n^ε - 1, no hidden
asymptotic estimate or integer-log rounding. -/
theorem bin_bound (P : Finset G) {n ε : ℝ} (hn : 1≤n) (hε : 0<ε)
    (hp : 0<P.card) (hP : (P.card:ℝ)≤16*n^(3+3*ε)) :
    (bucketCount P:ℝ)≤binConstant ε*n^ε := by
  have hn0 : 0<n := by linarith
  have hlog2 : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hpow : (2:ℝ)^(Nat.log 2 P.card)≤(P.card:ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (Nat.ne_of_gt hp)
  have hlog := Real.log_le_log (by positivity : 0<(2:ℝ)^(Nat.log 2 P.card)) hpow
  rw [Real.log_pow] at hlog
  have hPlog := Real.log_le_log (by exact_mod_cast hp) hP
  rw [Real.log_mul (by norm_num : (16:ℝ)≠0) (Real.rpow_pos_of_pos hn0 _).ne',
    Real.log_rpow hn0] at hPlog
  have h16 : Real.log 16 = 4*Real.log 2 := by
    rw [show (16:ℝ)=(2:ℝ)^4 by norm_num,Real.log_pow]
    norm_num
  rw [h16] at hPlog
  have hj : (bucketCount P:ℝ)*Real.log 2 ≤ 5*Real.log 2+(3+3*ε)*Real.log n := by
    unfold bucketCount
    push_cast
    linarith
  have hpowN : 1≤n^ε := by
    simpa using Real.rpow_le_rpow_of_exponent_le hn hε.le
  have hlogN : ε*Real.log n ≤ n^ε := by
    have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn0 ε)
    rw [Real.log_rpow hn0] at h
    linarith
  have hden : 0<ε*Real.log 2 := mul_pos hε hlog2
  apply le_of_mul_le_mul_right _ hden
  calc
    _ = ε*((bucketCount P:ℝ)*Real.log 2) := by ring
    _ ≤ ε*(5*Real.log 2+(3+3*ε)*Real.log n) := mul_le_mul_of_nonneg_left hj hε.le
    _ = 5*ε*Real.log 2+(3+3*ε)*(ε*Real.log n) := by ring
    _ ≤ (5*ε*Real.log 2)*n^ε+(3+3*ε)*n^ε := by
      apply add_le_add
      · simpa only [mul_one] using mul_le_mul_of_nonneg_left hpowN
          (by positivity : 0≤5*ε*Real.log 2)
      · exact mul_le_mul_of_nonneg_left hlogN (by linarith)
    _ = _ := by
      unfold binConstant
      field_simp [hden.ne']

/-- An explicit sufficient dimension threshold for the remaining size
gate when ε is positive and below 1/12. -/
def comityThreshold (ε : ℝ) : ℝ :=
  max 1 ((2048*binConstant ε/sourceFloor)^(1/(1-12*ε)))

omit [AddCommGroup G] [Fintype G] [DecidableEq G] in
theorem threshold_size_gate (P : Finset G) {n ε : ℝ}
    (hε : 0<ε) (hεsmall : ε<1/12)
    (hN : comityThreshold ε≤n) (hp : 0<P.card)
    (hP : (P.card:ℝ)≤16*n^(3+3*ε)) :
    1024*(bucketCount P:ℝ)<sourceFloor*n^(1-11*ε) := by
  have hn : 1≤n := (le_max_left _ _).trans hN
  have hn0 : 0<n := by linarith
  have bpos := binConstant_pos hε
  have he : 0<1-12*ε := by linarith
  have hx : 0<2048*binConstant ε/sourceFloor := by positivity [sourceFloor_pos]
  have htop : (2048*binConstant ε/sourceFloor)^(1/(1-12*ε))≤n :=
    (le_max_right _ _).trans hN
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hx.le _) htop he.le
  rw [← Real.rpow_mul hx.le,show (1/(1-12*ε))*(1-12*ε)=1 by field_simp [he.ne'],
    Real.rpow_one] at hpow
  have hbudget : 2048*binConstant ε≤sourceFloor*n^(1-12*ε) := by
    have h := (div_le_iff₀ sourceFloor_pos).1 hpow
    linarith only [h]
  have hJ := bin_bound P hn hε hp hP
  have hsplit : n^(1-12*ε)*n^ε=n^(1-11*ε) := by
    rw [← Real.rpow_add hn0]; congr 1; ring
  calc
    _ ≤ 1024*(binConstant ε*n^ε) := mul_le_mul_of_nonneg_left hJ (by norm_num)
    _ < 2048*binConstant ε*n^ε := by
      nlinarith only [mul_pos bpos (Real.rpow_pos_of_pos hn0 ε)]
    _ ≤ (sourceFloor*n^(1-12*ε))*n^ε :=
      mul_le_mul_of_nonneg_right hbudget (Real.rpow_nonneg hn0.le _)
    _ = _ := by rw [mul_assoc,hsplit]

/-- All remaining diagonal and logarithmic-size hypotheses are now
supplied by an explicit source threshold. The conclusion retains the
exact bin-count loss instead of enlarging the spectrum. -/
theorem eventual_source_comity (P : Finset G) {n ε C D : ℝ}
    (hε : 0<ε) (hεsmall : ε<1/12) (hN : comityThreshold ε≤n)
    (hp : 0<P.card) (hP : (P.card:ℝ)≤16*n^(3+3*ε))
    (hD : n^3/4≤D)
    (h4 : D^4/(4096*n^(5+5*ε))≤(E4 P:ℝ)) (h8 : (E8 P:ℝ)≤C*n^(15+30*ε)) :
    ∃ j∈range (bucketCount P), ∃ k∈range (bucketCount P),
      0<offDiagonal P j ∧
      offDiagonal P j ≤ bucketCount P*2^(k+1)*(overlapBand P j k).card ∧
      sourceFloor^4*n^(1-62*ε) ≤ 256*16^4*C*(bucketCount P:ℝ)^6*(2:ℝ)^k ∧
      ((∃ l<j, (refined P j k (2^j) l).Nonempty ∧
          (recovered P j k).card ≤ 2*bucketCount P*(refined P j k (2^j) l).card) ∨
       sourceFloor^3*((2:ℝ)^j)^2 <
          512*16^2*C*(bucketCount P:ℝ)^6*((2:ℝ)^k)^2*n^(51*ε)) := by
  have hn : 1≤n := (le_max_left _ _).trans hN
  exact source_comity_or_descent P (by linarith) hp hP hD h4 h8
    (threshold_size_gate P hε hεsmall hN hp hP)

#print axioms bin_bound
#print axioms threshold_size_gate
#print axioms eventual_source_comity


/-- The lower class retains energy proportional to its cardinality at
the recovered overlap scale, even when this differs from its bin's
lower endpoint. -/
theorem recovered_band_charge (P : Finset G) (j k U l : ℕ) :
    (2^k)^2*(refined P j k U l).card ≤ bandEnergy P l := by
  unfold bandEnergy
  calc
    _ = ∑ _d ∈ refined P j k U l, (2^k)^2 := by simp [mul_comm]
    _ ≤ ∑ d ∈ refined P j k U l, m P d^2 := by
      apply sum_le_sum
      intro d hd
      exact Nat.pow_le_pow_left (refined_bounds P j k U l d hd).2.2.1 2
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (refined_subset_band P j k U l)
      (fun _ _ _ => Nat.zero_le _)

/-- Record the energy of the successor band, not just its existence.
All charges are on the original retained spectrum; no new set is
silently substituted for it when the height decreases. -/
theorem lower_band_energy_handoff (P : Finset G) (j k U l : ℕ)
    (he : E4 P ≤ bucketCount P*2^(j+1)*(graphPairs P j).card)
    (hg : 2*P.card ≤ (graphPairs P j).card)
    (hm : offDiagonal P j ≤ bucketCount P*2^(k+1)*(overlapBand P j k).card)
    (hR : (recovered P j k).card ≤ 2*bucketCount P*(refined P j k U l).card) :
    (E4 P)^4 ≤ 512*(bucketCount P)^7*P.card^2*E8 P*bandEnergy P l := by
  have hmass : (offDiagonal P j)^2 ≤
      (bucketCount P*2^(k+1)*(overlapBand P j k).card)^2 := Nat.pow_le_pow_left hm 2
  have hK : (2^j)^4*(offDiagonal P j)^2 ≤ 8*(bucketCount P)^3*E8 P*bandEnergy P l := by
    calc
      _ ≤ (2^j)^4*(bucketCount P*2^(k+1)*(overlapBand P j k).card)^2 :=
        Nat.mul_le_mul_left _ hmass
      _ = (4*(bucketCount P)^2*(2^k)^2)*((2^j)^4*(overlapBand P j k).card^2) := by rw [pow_succ]; ring
      _ ≤ (4*(bucketCount P)^2*(2^k)^2)*((recovered P j k).card*E8 P) :=
        Nat.mul_le_mul_left _ (recovered_image_bound P j k)
      _ ≤ (4*(bucketCount P)^2*(2^k)^2)*((2*bucketCount P*(refined P j k U l).card)*E8 P) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hR)
      _ = (8*(bucketCount P)^3*E8 P)*((2^k)^2*(refined P j k U l).card) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (recovered_band_charge P j k U l)
  calc
    _ ≤ 64*(bucketCount P)^4*P.card^2*(2^j)^4*(offDiagonal P j)^2 := energy_overlap P j he hg
    _ = (64*(bucketCount P)^4*P.card^2)*((2^j)^4*(offDiagonal P j)^2) := by ring
    _ ≤ (64*(bucketCount P)^4*P.card^2)*(8*(bucketCount P)^3*E8 P*bandEnergy P l) :=
      Nat.mul_le_mul_left _ hK
    _ = _ := by ring

#print axioms recovered_band_charge
#print axioms lower_band_energy_handoff

end SpectrumComity

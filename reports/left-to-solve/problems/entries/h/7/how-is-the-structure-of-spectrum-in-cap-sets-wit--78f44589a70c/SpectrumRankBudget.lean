import SpectrumRankLocalCover

/-! Close the numerical growth/rank gate using a finite horizon
chosen before the dimension grows. Constants depend on the horizon
and density parameter, not on n. All the original selected witnesses
can then be passed to the rank-local cover theorem. -/
noncomputable section
open scoped Classical BigOperators
open Finset Module SpectrumRankLocalCover SpectrumComityScale SpectrumDenseSelectedBlocks
open SpectrumTerminalScale SpectrumComity
open SpectrumLocalComity SpectrumLocalOverlapTrim SpectrumFixedAnchor
open SpectrumDifferenceFibers SpectrumCommonAnchors SpectrumOverlapBand
open SpectrumRecoveredScale SpectrumHeightOrbit SpectrumOrbitBudget
open SpectrumDisjointBlocks SpectrumBlockScale SpectrumCommonDisplacements
open SpectrumQuantitativeTrace SpectrumTrimmedOrbit SpectrumTrimmedFamily
open SpectrumRestrictedGraph SpectrumColumnExtraction RestrictedGraphPaths
namespace SpectrumRankBudget
set_option maxHeartbeats 800000

def scaleCeiling (Z : ℝ) : ℕ := ⌈(1024*(16385:ℝ)^2)^2*Z^100⌉₊

def growth (n : ℝ) (m : ℕ) : ℕ := ⌈n^(8/(m:ℝ))⌉₊

def poolConstant (M : ℝ) (m : ℕ) : ℝ :=
  (4*((1024*(16385:ℝ)^2)^2*M^100+1))^(2^m:ℕ)

def logConstant (θ : ℝ) : ℝ := 1+8/(θ*Real.log 2)

def budgetConstant (M θ : ℝ) (m : ℕ) : ℝ :=
  (2*(131072*2^6)+1)*16*(poolConstant M m)^12*logConstant θ

def budgetThreshold (M θ : ℝ) (m : ℕ) : ℝ :=
  max 256 ((budgetConstant M θ m)^(1/θ))

/-- The chosen growth factor is positive, and its finite horizon
covers the full square of the original spectrum cardinality. -/
theorem growth_gate {n ε : ℝ} {m p : ℕ} (hn : 256≤n)
    (he : ε≤1/6) (hm : 0<m) (hP : (p:ℝ)≤16*n^(3+3*ε)) :
    0<growth n m ∧ p^2≤(growth n m)^m ∧
    (growth n m:ℝ)≤2*n^(8/(m:ℝ)) := by
  have hn1 : 1≤n := by linarith
  have hnp : 0<n := by linarith
  have hm' : 0<(m:ℝ) := by exact_mod_cast hm
  have hscale : 1≤n^(8/(m:ℝ)) := Real.one_le_rpow hn1 (by positivity)
  have hceil : n^(8/(m:ℝ))≤(growth n m:ℝ) := Nat.le_ceil _
  have hg : 0<growth n m := by exact_mod_cast (show 0<(growth n m:ℝ) by linarith)
  refine ⟨hg,?_,?_⟩
  · have hpow : (n^(8/(m:ℝ)))^m=n^8 := by
      rw [←Real.rpow_natCast,←Real.rpow_mul hnp.le]
      rw [div_mul_cancel₀ _ hm'.ne']
      norm_num
    have hP' : (p:ℝ)^2≤n^8 := calc
      _ ≤ (16*n^(3+3*ε))^2 := by gcongr
      _ = 256*n^(6+6*ε) := by
        rw [mul_pow,←Real.rpow_natCast (n^(3+3*ε)),←Real.rpow_mul hnp.le]
        norm_num
        congr 1 <;> ring
      _ ≤ 256*n^7 := by
        rw [←Real.rpow_natCast]
        gcongr
        norm_num
        linarith
      _ ≤ n*n^7 := by gcongr
      _ = _ := by ring
    exact_mod_cast hP'.trans (hpow ▸ pow_le_pow_left₀ (by positivity : 0≤n^(8/(m:ℝ))) hceil m)
  · have h := Nat.ceil_lt_add_one (show 0≤n^(8/(m:ℝ)) by positivity)
    unfold growth
    linarith

/-- The binary log of the original cardinality is charged to an
arbitrarily small positive power of dimension. -/
theorem log_budget {n θ : ℝ} {p : ℕ} (hn : 1≤n)
    (hθ : 0<θ) (hp : 0<p) (hP : (p:ℝ)^2≤n^8) :
    (Nat.log 2 (p^2):ℝ)+1≤logConstant θ*n^θ := by
  have hnp : 0<n := by linarith
  have hlog2 : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hp2 : 0<p^2 := Nat.pow_pos hp
  have hpow₀ : (2:ℝ)^(Nat.log 2 (p^2))≤(p:ℝ)^2 := by
    exact_mod_cast (Nat.pow_log_le_self 2 (Nat.ne_of_gt hp2))
  have hpow : (2:ℝ)^(Nat.log 2 (p^2))≤n^8 := hpow₀.trans hP
  have hlog := Real.log_le_log (by positivity : 0<(2:ℝ)^(Nat.log 2 (p^2))) hpow
  rw [Real.log_pow,Real.log_pow] at hlog
  norm_num at hlog
  have hx := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hnp θ)
  rw [Real.log_rpow hnp] at hx
  have hscale : 1≤n^θ := Real.one_le_rpow hn hθ.le
  have hmul : (Nat.log 2 (p^2):ℝ)*(θ*Real.log 2)≤8*n^θ := by
    calc
      _ = θ*((Nat.log 2 (p^2):ℝ)*Real.log 2) := by ring
      _ ≤ θ*(8*Real.log n) := mul_le_mul_of_nonneg_left hlog hθ.le
      _ = 8*(θ*Real.log n) := by ring
      _ ≤ 8*(n^θ-1) := mul_le_mul_of_nonneg_left hx (by norm_num)
      _ ≤ _ := by linarith
  have hd : (Nat.log 2 (p^2):ℝ)≤(8/(θ*Real.log 2))*n^θ := by
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ (mul_pos hθ hlog2)).mpr
    simpa [mul_comm] using hmul
  unfold logConstant
  nlinarith only [hd,hscale]

/-- Charge the exact repeated squaring loss to the fixed horizon. -/
theorem pool_budget {M n δ θ : ℝ} {m : ℕ}
    (hM : 1≤M) (hn : 1≤n) (hδ : 0≤δ)
    (hexp : 100*δ*(2:ℝ)^m≤θ) :
    (maxPoolLoss (scaleCeiling (M*n^δ)) m:ℝ)≤poolConstant M m*n^θ := by
  have hnp : 0<n := by linarith
  have hZ : 1≤M*n^δ := by
    exact one_le_mul_of_one_le_of_one_le hM (Real.one_le_rpow hn hδ)
  let c : ℝ := (1024*(16385:ℝ)^2)^2
  let Y := c*M^100+1
  have hY : 1≤Y := by
    have hh : 0≤c*M^100 := by positivity
    unfold Y
    linarith
  have hZn : 1≤n^(100*δ) := Real.one_le_rpow hn (by positivity)
  have hceil : (scaleCeiling (M*n^δ):ℝ)≤Y*n^(100*δ) := by
    have h := Nat.ceil_lt_add_one (show 0≤c*(M*n^δ)^100 by positivity)
    change (scaleCeiling (M*n^δ):ℝ)<c*(M*n^δ)^100+1 at h
    have heq : (n^δ)^100=n^(100*δ) := by
      rw [←Real.rpow_natCast,←Real.rpow_mul hnp.le]; norm_num; congr 1 <;> ring
    rw [mul_pow,heq] at h
    change _≤(c*M^100+1)*n^(100*δ)
    nlinarith only [h,hZn]
  have hq := PopularityScale.loss_exact (2*scaleCeiling (M*n^δ)) m
  have hq' : (maxPoolLoss (scaleCeiling (M*n^δ)) m:ℝ)≤
      (4*(scaleCeiling (M*n^δ):ℝ))^(2^m:ℕ) := by
    have h := congrArg (fun x : ℕ => (x:ℝ)) hq
    push_cast at h
    rw [show (2:ℝ)*(2*(scaleCeiling (M*n^δ):ℝ))=4*(scaleCeiling (M*n^δ):ℝ) by ring] at h
    unfold maxPoolLoss
    linarith only [h,show 0≤(PopularityScale.loss (2*scaleCeiling (M*n^δ)) m:ℝ) by positivity]
  calc
    _ ≤ (4*(scaleCeiling (M*n^δ):ℝ))^(2^m:ℕ) := hq'
    _ ≤ (4*(Y*n^(100*δ)))^(2^m:ℕ) := by gcongr
    _ = (4*Y)^(2^m:ℕ)*n^(100*δ*(2:ℝ)^m) := by
      rw [show 4*(Y*n^(100*δ))=(4*Y)*n^(100*δ) by ring,mul_pow,
        ←Real.rpow_natCast (n^(100*δ)),←Real.rpow_mul hnp.le]
      push_cast
      rfl
    _ ≤ poolConstant M m*n^θ := by
      unfold poolConstant
      change _≤(4*Y)^(2^m:ℕ)*n^θ
      gcongr


variable {G : Type*} [DecidableEq G]

/-- Close the rank gate, with a dimension threshold independent of the
particular block being processed. This proof never assumes that the
initial label pool already had the desired growth. -/
theorem close_rank_budget (P : Finset G) {M n ε δ θ : ℝ} {m : ℕ}
    (hM : 1≤M) (hθ : 0<θ) (hθmax : θ≤1/36)
    (hδ : 0≤δ) (he : ε≤1/6) (hm : 0<m)
    (hmθ : 8/(m:ℝ)≤θ) (hδθ : 100*δ*(2:ℝ)^m≤θ)
    (hN : budgetThreshold M θ m≤n)
    (hp : 0<P.card) (hP : (P.card:ℝ)≤16*n^(3+3*ε)) :
    let L := scaleCeiling (M*n^δ)
    let g := growth n m
    let Nrank := rankBudget P L g m
    0<g ∧ P.card^2≤g^m ∧ (Nrank:ℝ)≤n^(18*θ) ∧ 2*(Nrank:ℝ)≤n := by
  let L := scaleCeiling (M*n^δ)
  let g := growth n m
  let Q := maxPoolLoss L m
  let Nrank := rankBudget P L g m
  let Cq := poolConstant M m
  let Clog := logConstant θ
  let Cr := budgetConstant M θ m
  have hn : 256≤n := (le_max_left _ _).trans hN
  have hn1 : 1≤n := by linarith
  have hnp : 0<n := by linarith
  obtain ⟨hg,hgrowth,hgupper⟩ := growth_gate hn he hm hP
  have hP2 : (P.card:ℝ)^2≤n^8 := by
    calc
      _ ≤ (16*n^(3+3*ε))^2 := by gcongr
      _ = 256*n^(6+6*ε) := by
        rw [mul_pow,←Real.rpow_natCast (n^(3+3*ε)),←Real.rpow_mul hnp.le]
        norm_num
        congr 1 <;> ring
      _ ≤ 256*n^7 := by
        rw [←Real.rpow_natCast]
        gcongr
        norm_num
        linarith
      _ ≤ n*n^7 := by gcongr
      _ = _ := by ring
  have hg' : (g:ℝ)≤2*n^θ :=
    hgupper.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 hmθ) (by norm_num))
  have hQ : (Q:ℝ)≤Cq*n^θ := pool_budget hM hn1 hδ hδθ
  have hlog : (Nat.log 2 (P.card^2):ℝ)+1≤Clog*n^θ := log_budget hn1 hθ hp hP2
  have hx : 1≤n^θ := Real.one_le_rpow hn1 hθ.le
  have hCq : 1≤Cq := by
    unfold Cq poolConstant
    apply one_le_pow₀
    nlinarith only [show 0≤M^100 by positivity]
  have hClog : 1≤Clog := by
    unfold Clog logConstant
    have : 0≤8/(θ*Real.log 2) := by positivity [Real.log_pos (by norm_num : (1:ℝ)<2)]
    linarith
  have hCr : 0<Cr := by
    change 0<(2*(131072*2^6)+1)*16*Cq^12*Clog
    positivity
  have hCrpow : Cr^(1/θ)≤n := (le_max_right _ _).trans hN
  have hCr' : Cr≤n^θ := by
    have h := Real.rpow_le_rpow (by positivity : 0≤Cr^(1/θ)) hCrpow hθ.le
    rw [←Real.rpow_mul hCr.le,one_div_mul_cancel hθ.ne',Real.rpow_one] at h
    exact h
  have hR : (Nrank:ℝ)≤Cr*n^(17*θ) := by
    have hpow (k : ℕ) : (n^θ)^k=n^(θ*(k:ℝ)) := by
      rw [←Real.rpow_natCast,←Real.rpow_mul hnp.le]
    have hx12 : 1≤(Cq*n^θ)^12 := one_le_pow₀ (one_le_mul_of_one_le_of_one_le hCq hx)
    have hx4 : 1≤(2*n^θ)^4 := one_le_pow₀ (by linarith)
    have hmain : 1≤(Cq*n^θ)^12*(2*n^θ)^4 :=
      one_le_mul_of_one_le_of_one_le hx12 hx4
    calc
      (Nrank:ℝ)=(2*(131072*(2*(Q:ℝ)^2)^6*(g:ℝ)^4)+1)*
          ((Nat.log 2 (P.card^2):ℝ)+1) := by unfold Nrank rankBudget Q; push_cast; rfl
      _ ≤ (2*(131072*(2*(Cq*n^θ)^2)^6*(2*n^θ)^4)+1)*(Clog*n^θ) := by gcongr
      _ ≤ ((2*(131072*2^6)+1)*((Cq*n^θ)^12*(2*n^θ)^4))*(Clog*n^θ) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        nlinarith only [hmain]
      _ = Cr*n^(17*θ) := by
        unfold Cr budgetConstant
        change _=(2*(131072*2^6)+1)*16*Cq^12*Clog*n^(17*θ)
        have h17 : (n^θ)^17=n^(17*θ) := by rw [hpow]; norm_num; congr 1 <;> ring
        rw [←h17]
        ring
  have hR' : (Nrank:ℝ)≤n^(18*θ) := calc
    _ ≤ Cr*n^(17*θ) := hR
    _ ≤ n^θ*n^(17*θ) := by gcongr
    _ = _ := by rw [←Real.rpow_add hnp]; congr 1; ring
  have hRhalf : (Nrank:ℝ)≤n^(1/2:ℝ) :=
    hR'.trans (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith))
  have hsqrt : 2*n^(1/2:ℝ)≤n := by
    have h2 : 2≤n^(1/2:ℝ) := by
      have hh := Real.rpow_le_rpow (by norm_num : 0≤(4:ℝ)) (by linarith : 4≤n)
        (by norm_num : 0≤(1/2:ℝ))
      rw [show (4:ℝ)=(2:ℝ)^2 by norm_num,←Real.rpow_natCast,←Real.rpow_mul (by norm_num : 0≤(2:ℝ))] at hh
      norm_num at hh
      exact hh
    have hsq : (n^(1/2:ℝ))^2=n := by
      rw [←Real.rpow_natCast,←Real.rpow_mul hnp.le]; norm_num
    nlinarith only [mul_nonneg (show 0≤n^(1/2:ℝ) by positivity) (sub_nonneg.mpr h2),hsq]
  exact ⟨hg,hgrowth,hR', (mul_le_mul_of_nonneg_left hRhalf (by norm_num)).trans hsqrt⟩

/-- The relative graph-label loss itself is a controllable power,
not merely a rank bound below the full ambient dimension. -/
def relativeConstant (M : ℝ) (m : ℕ) : ℝ :=
  (1088*524288)*(poolConstant M m)^4*M^29

theorem relative_budget {M n ε δ θ : ℝ} {m Nrank : ℕ}
    (hM : 1≤M) (hn : 1≤n) (hδ : 0≤δ) (he : 0≤ε)
    (heθ : ε≤θ) (hδθ : 100*δ*(2:ℝ)^m≤θ)
    (hRank : (Nrank:ℝ)≤n^(18*θ)) :
    relativeLoss (maxPoolLoss (scaleCeiling (M*n^δ)) m) Nrank n ε (M*n^δ)
      ≤relativeConstant M m*n^(56*θ) := by
  have hnp : 0<n := by linarith
  have h2 : 1≤(2:ℝ)^m := one_le_pow₀ (by norm_num)
  have hd := mul_le_mul_of_nonneg_left h2 (show 0≤100*δ by positivity)
  have hδ' : δ≤θ := by linarith
  have hQ := pool_budget hM hn hδ hδθ
  have hp (x : ℝ) (i : ℕ) : (n^x)^i=n^(x*(i:ℝ)) := by
    rw [←Real.rpow_natCast,←Real.rpow_mul hnp.le]
  unfold relativeLoss
  calc
    _ ≤ (1088*524288)*(poolConstant M m*n^θ)^4*n^(18*θ)*(M*n^δ)^29*n^(5*ε) := by
      gcongr
    _ = relativeConstant M m*(n^(4*θ)*n^(18*θ)*n^(29*δ)*n^(5*ε)) := by
      rw [mul_pow,mul_pow,hp,hp]
      norm_num
      unfold relativeConstant
      rw [show θ*4=4*θ by ring,show δ*29=29*δ by ring]
      ring
    _ = relativeConstant M m*n^(4*θ+18*θ+29*δ+5*ε) := by
      rw [←Real.rpow_add hnp,←Real.rpow_add hnp,←Real.rpow_add hnp]
    _ ≤ _ := by
      have hc : 0≤relativeConstant M m := by unfold relativeConstant poolConstant; positivity
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn (by linarith)) hc

/-- The exponent gates are feasible: pick the two finite horizons
first, and only then choose a sufficiently small positive density loss. -/
theorem choose_horizons {θ : ℝ} (hθ : 0<θ) :
    ∃ m T : ℕ, ∃ ε₀ : ℝ, 0<m ∧ 128≤T ∧ 0<ε₀ ∧ 8/(m:ℝ)≤θ ∧
      ∀ ε : ℝ, 0<ε → ε≤ε₀ →
        ε≤1/6 ∧ ε≤θ ∧ ε*(324+18*(charge T:ℝ))≤1/4 ∧
        0≤lossExponent T ε ∧ 100*lossExponent T ε*(2:ℝ)^m≤θ := by
  obtain ⟨m,hm⟩ := exists_nat_ge (8/θ+1)
  have hm' : 0<(m:ℝ) := by
    have : 0≤8/θ := by positivity
    linarith
  have hmp : 0<m := by exact_mod_cast hm'
  let v : ℝ := (2:ℝ)^m
  have hv : 0<v := by positivity
  obtain ⟨T,hT⟩ := exists_nat_ge (4800*v/θ+128)
  have hT' : 128≤T := by
    have : 0≤4800*v/θ := by positivity
    exact_mod_cast (show (128:ℝ)≤T by linarith)
  have hTp : 0<(T:ℝ) := by exact_mod_cast (show 0<T by omega)
  let c : ℝ := 160+9*(charge T:ℝ)
  let c' : ℝ := 324+18*(charge T:ℝ)
  have hc : 0<c := by unfold c; positivity
  have hc' : 0<c' := by unfold c'; positivity
  let e₀ : ℝ := min (1/6) (min θ (min (1/(4*c')) (θ/(200*v*c))))
  have he₀ : 0<e₀ := by unfold e₀; positivity
  have hmθ : 8/(m:ℝ)≤θ := by
    apply (div_le_iff₀ hm').mpr
    have hh := (div_le_iff₀ hθ).mp (show 8/θ≤(m:ℝ) by linarith)
    nlinarith only [hh]
  refine ⟨m,T,e₀,hmp,hT',he₀,hmθ,?_⟩
  intro ε he hε
  have hε6 : ε≤1/6 := hε.trans (min_le_left _ _)
  have hεθ : ε≤θ := (hε.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hεr : ε≤1/(4*c') :=
    ((hε.trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hεc : ε≤θ/(200*v*c) :=
    ((hε.trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)
  have hs : ε*c'≤1/4 := by
    have hh := (le_div_iff₀ (show 0<4*c' by positivity)).mp hεr
    nlinarith only [hh]
  have hec : ε*(200*v*c)≤θ := (le_div_iff₀ (by positivity)).mp hεc
  have hTlarge : 4800*v≤θ*(T:ℝ) := by
    have hh := (div_le_iff₀ hθ).mp (show 4800*v/θ≤(T:ℝ) by linarith)
    nlinarith only [hh]
  have hscale : 24/(T:ℝ)*(200*v)≤θ := by
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hTp).mpr
    nlinarith only [hTlarge]
  have hδeq : lossExponent T ε=4*(3+3*ε)/(T:ℝ)+c*ε := by
    unfold lossExponent upperExponent c
    ring
  have hδnon : 0≤lossExponent T ε := by rw [hδeq]; positivity
  have hfirst : 4*(3+3*ε)/(T:ℝ)≤24/(T:ℝ) := by gcongr; linarith
  have hfirst' := mul_le_mul_of_nonneg_right hfirst (show 0≤200*v by positivity)
  refine ⟨hε6,hεθ,hs,hδnon,?_⟩
  change 100*lossExponent T ε*v≤θ
  rw [hδeq]
  nlinarith only [hfirst',hscale,hec]

/-- The existing source envelope has a positive dimension-independent constant. -/
theorem source_constant_ge_one {T : ℕ} {ε C U : ℝ}
    (he : 0<ε) (hC : 0≤C) (hU : 0≤U) :
    1≤lossConstant T ε C U := by
  have hA := binConstant_pos he
  have ha := retained_pos (ε:=ε) (C:=C) (T:=T) he
  have hc : 0≤SpectrumQuantitativeTrace.coefficient ε C U := by
    unfold SpectrumQuantitativeTrace.coefficient
    positivity
  unfold lossConstant
  have h1 : 0≤1024*(binConstant ε)^3/retainedConstant ε C T := by positivity
  have h2 : 0≤80*SpectrumQuantitativeTrace.coefficient ε C U*(256*(binConstant ε)^2)/
      (retainedConstant ε C T)^4 := by positivity
  have h3 : 0≤16*(SpectrumQuantitativeTrace.coefficient ε C U)^2*(256*(binConstant ε)^2)^2*U/
      (retainedConstant ε C T)^8 := by positivity
  linarith

/-- Apply the closed numerical gate to exactly the loss envelope used
by the source-ranked column theorem. -/
theorem source_gate (P : Finset G) {T m : ℕ} {n ε C U θ : ℝ}
    (he : 0<ε) (he6 : ε≤1/6) (hC : 0≤C) (hU : 0≤U)
    (hθ : 0<θ) (hθmax : θ≤1/36) (hm : 0<m)
    (hmθ : 8/(m:ℝ)≤θ) (hδ : 0≤lossExponent T ε)
    (hδθ : 100*lossExponent T ε*(2:ℝ)^m≤θ)
    (hN : budgetThreshold (lossConstant T ε C U) θ m≤n)
    (hp : 0<P.card) (hP : (P.card:ℝ)≤16*n^(3+3*ε)) :
    let L := scaleCeiling (lossZ T n ε C U)
    let g := growth n m
    let Nrank := rankBudget P L g m
    0<g ∧ P.card^2≤g^m ∧ (Nrank:ℝ)≤n^(18*θ) ∧ 2*(Nrank:ℝ)≤n := by
  exact close_rank_budget P (source_constant_ge_one (T:=T) he hC hU)
    hθ hθmax hδ he6 hm hmθ hδθ hN hp hP

section Source
variable {F : Type*} [Field F] [AddCommGroup G] [Module F G] [Module.Finite F G] [Fintype G]

theorem source_closed_rank_cover {Delta P : Finset G} {T : ℕ} {n ε C U : ℝ}
    (hT : 128≤T) (hn : 1≤n) (he : 0<ε) (hC : 0≤C) (hU : 0≤U)
    (hp : 0<P.card) (hP : (P.card:ℝ)≤16*n^(3+3*ε))
    (hPlo : n^3≤5*(P.card:ℝ))
    (hsmall : ε*(324+18*(charge T:ℝ))≤1/4)
    (hN : diagonalThreshold T ε C U≤n)
    (hNheight : heightThreshold T ε C U≤n)
    (h4 : (E4 P:ℝ)≤U*n^(7+12*ε))
    (h8 : (E8 P:ℝ)≤C*n^(15+30*ε))
    (hPD : P⊆Delta)
    {steps : ℕ} {θ : ℝ}
    (hsteps : 0<steps) (hθ : 0<θ) (hθmax : θ≤1/36)
    (he6 : ε≤1/6) (heθ : ε≤θ) (hmθ : 8/(steps:ℝ)≤θ)
    (hδ : 0≤lossExponent T ε)
    (hδθ : 100*lossExponent T ε*(2:ℝ)^steps≤θ)
    (hNrank : budgetThreshold (lossConstant T ε C U) θ steps≤n)
    (hsparse : ∀ W : Submodule F G, 2*(finrank F W:ℝ)≤n →
      (((Delta.filter (·∈W)).card):ℝ)≤16*(finrank F W:ℝ)*n^(1+2*ε))
    {us : List (TrimmedPiece P T n ε C U)} {Rend : Finset G}
    (trace : TrimTrace P T n ε C U P us Rend) :
    let Nrank := rankBudget P (scaleCeiling (lossZ T n ε C U)) (growth n steps) steps
    (Nrank:ℝ)≤n^(18*θ) ∧ 2*(Nrank:ℝ)≤n ∧
    relativeLoss (maxPoolLoss (scaleCeiling (lossZ T n ε C U)) steps)
      Nrank n ε (lossZ T n ε C U)≤relativeConstant (lossConstant T ε C U) steps*n^(56*θ) ∧
    ∃ j∈range (bucketCount P), ∃ l∈range (bucketCount P),
      ∃ k∈range (bucketCount P), ∃ b∈range (bucketCount P),
      let ws := trimHeightGroup us j
      let W := trimEdgeUnion ws
      let F := selectedEdges W l
      let H := offEdges F
      let bs := ws.map fun u => u.vertices
      let S := overlapClass P H k
      let R := trimRatio (2^l) (2^k)
      let s := targetSize n ε C T j
      let vs := selectedBlocks P H S R b bs
      let Z := lossZ T n ε C U
      let L := graphLoss R (bucketCount P) Z
      let Q := maxPoolLoss ⌈(1024*(16385:ℝ)^2)^2*Z^100⌉₊ steps
      let Wloss := relativeLoss Q Nrank n ε Z
      (R:ℝ)≤16384*Z^23+1 ∧ 0<L ∧ L≤⌈(1024*(16385:ℝ)^2)^2*Z^100⌉₊ ∧
      1≤Z ∧ (bucketCount P:ℝ)≤Z ∧ (P.card:ℝ)*s≤2*Z*(H.card:ℝ) ∧
      bs.length*s≤P.card ∧ n≤524288*Z^29*n^(3*ε)*(2:ℝ)^b ∧ 0<vs.length ∧
      vs.Pairwise (fun B C => Disjoint B C) ∧
      H.card^2≤16*(bucketCount P)^2*P.card*vs.length*s^3 ∧
      n*((labels H).card:ℝ)≤Z^3*(s:ℝ)^2 ∧
      (∀ B∈vs,(s:ℝ)^3≤256*Z^2*(bucketCount P:ℝ)^2*(2:ℝ)^b*((localClass P H S R b B).card:ℝ)) ∧
      ∀ B∈vs, ∃ d a : G, ∃ Y : Finset G, ∃ v : G, ∃ T K X D : Finset G,
        let A := graphAnchor B (localGraph H B) d
        let t := MixedEnergyGraph.threshold B L
        let G' := MixedEnergyGraph.good B A t
        A⊆B ∧ B⊆P ∧ B.card=s ∧
        a∈A ∧ 2^b≤A.card ∧ A.card≤2*R*2^b ∧
        (s:ℝ)≤512*(R:ℝ)*(bucketCount P:ℝ)^2*Z^2*Y.card ∧
        s*A.card^2≤L*MixedEnergyGraph.energy B A ∧
        A.card^2≤2*L*G'.card ∧ G'⊆A ×ˢ A ∧
        (G'.image MixedEnergyGraph.diff)⊆MixedEnergyGraph.popular B t ∧
        (MixedEnergyGraph.popular B t).card≤2*L*s ∧
        v∈A ∧ T⊆A ∧
        K=SpectrumPieceExtraction.shift (-v) T ∧ K.card=T.card ∧
        (∀ x∈T,(x,v)∈G') ∧ K⊆G'.image MixedEnergyGraph.diff ∧ K⊆MixedEnergyGraph.popular B t ∧
        A.card≤16*L*K.card ∧
        A.card^3*(differences K).card≤16384*(2*L)^5*(G'.image MixedEnergyGraph.diff).card^4 ∧
        A.card^3*(differences K).card≤16384*(2*L)^5*(2*L*s)^4 ∧
        (G'.image MixedEnergyGraph.diff).card≤64*Q^4*Nrank*sourceCap n ε ∧
        ((G'.image MixedEnergyGraph.diff).card:ℝ)≤Wloss*(A.card:ℝ) ∧
        ((differences K).card:ℝ)≤131072*(2*(L:ℝ))^6*Wloss^4*(K.card:ℝ) ∧
        X⊆B ∧ D⊆B ∧ D⊆X.biUnion (fun x=>SpectrumPieceExtraction.shift x K) ∧
        s≤4*L*D.card ∧ X.card*K.card≤4*L*s ∧
        ∀ e∈Y,(d,e)∈localClass P H S R b B ∧ a-e∈B ∧ (a,a-e)∈H := by
  obtain ⟨hg,hgrowth,hNrank',hrank⟩ := source_gate P he he6 hC hU hθ hθmax
    hsteps hmθ hδ hδθ hNrank hp hP
  have hW := relative_budget (source_constant_ge_one (T:=T) he hC hU)
    hn hδ he.le heθ hδθ hNrank'
  exact ⟨hNrank',hrank,hW,source_ranked_column_cover (F:=F) hT hn he hC hU hp hP hPlo hsmall
    hN hNheight h4 h8 hPD hg hsteps hgrowth le_rfl hrank hsparse trace⟩

end Source

#print axioms growth_gate
#print axioms log_budget
#print axioms pool_budget
#print axioms close_rank_budget
#print axioms choose_horizons
#print axioms relative_budget
#print axioms source_gate
#print axioms source_closed_rank_cover
end SpectrumRankBudget

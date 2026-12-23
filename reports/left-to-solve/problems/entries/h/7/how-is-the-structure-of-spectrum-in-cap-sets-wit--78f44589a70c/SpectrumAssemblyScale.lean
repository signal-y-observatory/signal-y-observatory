import SpectrumAssembleBlocks

/-! Normalize the exact assembled rank and piece losses to one small
power of dimension. The two finite horizons are independent. -/
noncomputable section
open scoped Classical BigOperators
open Finset Module MixedEnergyGraph SpectrumSecondDensity SpectrumUniverseScale
open SpectrumWideSecondLevel SpectrumAssembleBlocks SpectrumRankBudget
namespace SpectrumAssemblyScale
set_option maxHeartbeats 1500000

def localConstant (M C : ℝ) (m : ℕ) := densityBase M C m+1
def relativeConstant2 (M C : ℝ) (m m2 : ℕ) :=
  2*localConstant M C m*densityConstant M m*
    (1088*(poolConstant (2*auxiliaryConstant M C m) m2)^4)+1
def differenceConstant2 (M C : ℝ) (m m2 : ℕ) :=
  131072*(2*(2*localConstant M C m)^2)^6*(relativeConstant2 M C m m2)^4+1

def offsetConstant (M C : ℝ) (m : ℕ) :=
  densityConstant M m*(16*(2*localConstant M C m)^3)
def centerConstant (M C : ℝ) (m : ℕ) :=
  offsetConstant M C m*(4*localConstant M C m)*16
def coveredConstant (M C : ℝ) (m : ℕ) :=
  327680*M^8*(4*localConstant M C m)
def commonConstant (M C : ℝ) (m : ℕ) :=
  4*(coveredConstant M C m)^2*universeConstant M C m*centerConstant M C m
def pieceConstant (M C : ℝ) (m : ℕ) :=
  2+commonConstant M C m+4*centerConstant M C m+2*universeConstant M C m

theorem relative_envelope {M C n θ η : ℝ} {m m2 : ℕ}
    (hn : 1≤n) (hθ : 0≤θ) (hη : 0≤η) (hM : 1≤M) :
    (relativeBudget M C n θ η m m2:ℝ)≤relativeConstant2 M C m m2*n^(24*η)*(n^θ)^1128 := by
  let X := n^θ
  let A := 2*localConstant M C m*densityConstant M m*
    (1088*(poolConstant (2*auxiliaryConstant M C m) m2)^4)
  have hb : 1≤densityBase M C m := le_max_left _ _
  have hM0 : 0≤M := by linarith
  have hA : 0≤A := by
    unfold A localConstant densityConstant
    positivity [show 0≤densityBase M C m+1 by linarith]
  have hX : 1≤X := Real.one_le_rpow hn hθ
  have hN : 1≤n^(24*η) := Real.one_le_rpow hn (by positivity)
  have hpow : 1≤n^(24*η)*X^1128 :=
    one_le_mul_of_one_le_of_one_le hN (one_le_pow₀ hX)
  have h := Nat.ceil_lt_add_one (show 0≤A*n^(24*η)*X^1128 by positivity)
  change (relativeBudget M C n θ η m m2:ℝ)<A*n^(24*η)*X^1128+1 at h
  change _≤(A+1)*n^(24*η)*X^1128
  calc
    _ ≤ A*n^(24*η)*X^1128+1 := h.le
    _ ≤ A*n^(24*η)*X^1128+n^(24*η)*X^1128 := by linarith
    _ = _ := by ring

theorem difference_envelope {M C n θ η : ℝ} {m m2 : ℕ}
    (hn : 1≤n) (hθ : 0≤θ) (hη : 0≤η) (hM : 1≤M) :
    (differenceFactor M C n θ η m m2:ℝ)+1≤
      differenceConstant2 M C m m2*n^(96*η)*(n^θ)^16296 := by
  let X := n^θ
  let A := 131072*(2*(2*localConstant M C m)^2)^6*(relativeConstant2 M C m m2)^4
  have hn' : 0<n := by linarith
  have hX : 1≤X := Real.one_le_rpow hn hθ
  have hM0 : 0≤M := by linarith
  have hb : 1≤densityBase M C m := le_max_left _ _
  have hbase : 0≤localConstant M C m := by unfold localConstant; linarith
  have hR : 0≤relativeConstant2 M C m m2 := by unfold relativeConstant2 densityConstant; positivity
  have hL := (density_budget_envelope (M:=M) (C:=C) (m:=m) hX).2
  change (densityBudget M C X m:ℝ)≤localConstant M C m*X^982 at hL
  have hRel := relative_envelope (M:=M) (C:=C) (m:=m) (m2:=m2) hn hθ hη hM
  change (relativeBudget M C n θ η m m2:ℝ)≤relativeConstant2 M C m m2*n^(24*η)*X^1128 at hRel
  have hpow : (n^(24*η))^4=n^(96*η) := by
    rw [←Real.rpow_natCast,←Real.rpow_mul hn'.le]
    norm_num
    congr 1 <;> ring
  have hprod : 1≤n^(96*η)*X^16296 :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hn (by positivity)) (one_le_pow₀ hX)
  have hdiff : (differenceFactor M C n θ η m m2:ℝ)≤A*n^(96*η)*X^16296 := calc
    _ =131072*(2*(2*(densityBudget M C X m:ℝ))^2)^6*
        (relativeBudget M C n θ η m m2:ℝ)^4 := by unfold differenceFactor X; push_cast; rfl
    _ ≤131072*(2*(2*localConstant M C m*X^982)^2)^6*
        (relativeConstant2 M C m m2*n^(24*η)*X^1128)^4 := by
      have h2L : 2*(densityBudget M C X m:ℝ)≤2*localConstant M C m*X^982 := by linarith only [hL]
      have hInner := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h2L 2) (by norm_num : 0≤(2:ℝ))
      exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hInner 6) (by norm_num))
        (pow_le_pow_left₀ (by positivity) hRel 4) (by positivity) (by positivity)
    _ = _ := by
      unfold A
      rw [show (relativeConstant2 M C m m2*n^(24*η)*X^1128)^4=
        (relativeConstant2 M C m m2)^4*n^(96*η)*X^4512 by rw [mul_pow,mul_pow,hpow]; ring]
      ring
  change _≤(A+1)*n^(96*η)*X^16296
  calc
    _ ≤ A*n^(96*η)*X^16296+1 := by linarith
    _ ≤ A*n^(96*η)*X^16296+n^(96*η)*X^16296 := by linarith
    _ = _ := by ring

theorem piece_envelope {M C X : ℝ} {m : ℕ}
    (hM : 1≤M) (hC : 0≤C) (hX : 1≤X) :
    (pieceLoss M C X m:ℝ)≤pieceConstant M C m*X^6893 := by
  have hM0 : 0≤M := by linarith
  have hX0 : 0≤X := by linarith
  have hb : 1≤densityBase M C m := le_max_left _ _
  have hlc : 0≤localConstant M C m := by unfold localConstant; linarith
  have hL := (density_budget_envelope (M:=M) (C:=C) (m:=m) hX).2
  change (densityBudget M C X m:ℝ)≤localConstant M C m*X^982 at hL
  have hD0 : 0≤densityConstant M m := by unfold densityConstant; positivity
  have hO : offsetLoss M C X m≤offsetConstant M C m*X^3092 := calc
    _ ≤densityConstant M m*X^146*(16*(2*(localConstant M C m*X^982))^3) := by unfold offsetLoss; gcongr
    _ = _ := by unfold offsetConstant; ring
  have hCov : (coverFactor M C X m:ℝ)≤4*localConstant M C m*X^982 := by
    unfold coverFactor
    push_cast
    linarith only [hL]
  have hcenter : centerLoss M C X m≤centerConstant M C m*X^4077 := calc
    _ ≤ (offsetConstant M C m*X^3092)*(4*localConstant M C m*X^982)*16*X^3 := by
      unfold centerLoss
      have ho : 0≤offsetConstant M C m := by unfold offsetConstant; positivity
      gcongr
    _ = _ := by unfold centerConstant; ring
  have hcovered : coveredLoss M C X m≤coveredConstant M C m*X^990 := calc
    _ ≤ (327680*M^8*X^8)*(4*localConstant M C m*X^982) := by unfold coveredLoss blockLoss; gcongr
    _ = _ := by unfold coveredConstant; ring
  have hcommon : commonLoss M C X m≤commonConstant M C m*X^6893 := calc
    _ ≤4*(coveredConstant M C m*X^990)^2*(universeConstant M C m*X^836)*
      (centerConstant M C m*X^4077) := by
      unfold commonLoss universeLoss
      have hc : 0≤coveredLoss M C X m := by unfold coveredLoss blockLoss; positivity
      have hc' : 0≤coveredConstant M C m := by unfold coveredConstant; positivity
      have hu : 0≤universeConstant M C m := by unfold universeConstant; positivity
      have hce : 0≤centerLoss M C X m := by unfold centerLoss offsetLoss; positivity
      gcongr
    _ = _ := by unfold commonConstant; ring
  have hCc : 0≤commonConstant M C m := by unfold commonConstant coveredConstant centerConstant offsetConstant universeConstant; positivity
  have hCc2 : 0≤centerConstant M C m := by unfold centerConstant offsetConstant; positivity
  have hUc : 0≤universeConstant M C m := by unfold universeConstant; positivity
  have hxP : 1≤X^6893 := one_le_pow₀ hX
  let W := (1+commonConstant M C m+4*centerConstant M C m+2*universeConstant M C m)*X^6893
  have hW0 : 0≤W := by unfold W; positivity
  have h1 : 1≤W := calc
    _ ≤ X^6893 := hxP
    _ ≤ _ := by unfold W; nlinarith only [hCc,hCc2,hUc,hxP]
  have h2 : commonLoss M C X m≤W := hcommon.trans (by
    unfold W
    gcongr
    linarith)
  have h3 : 4*centerLoss M C X m≤W := calc
    _ ≤4*(centerConstant M C m*X^4077) := by gcongr
    _ ≤4*(centerConstant M C m*X^6893) := by gcongr; norm_num
    _ ≤ _ := by unfold W; ring_nf; nlinarith only [hCc,hCc2,hUc,hxP]
  have h4 : 2*universeLoss M C X m≤W := calc
    _ ≤2*(universeConstant M C m*X^6893) := by unfold universeLoss; gcongr; norm_num
    _ ≤ _ := by unfold W; ring_nf; nlinarith only [hCc,hCc2,hUc,hxP]
  let raw := max 1 (max (commonLoss M C X m) (max (4*centerLoss M C X m) (2*universeLoss M C X m)))
  have hraw : raw≤W := max_le h1 (max_le h2 (max_le h3 h4))
  have hceil := Nat.ceil_lt_add_one (show 0≤raw by exact zero_le_one.trans (le_max_left _ _))
  change (pieceLoss M C X m:ℝ)<raw+1 at hceil
  calc
    _ ≤ raw+1 := hceil.le
    _ ≤ W+1 := by linarith
    _ ≤ W+X^6893 := by linarith only [hxP]
    _ = _ := by unfold W pieceConstant; ring

def comparisonConstant (M C η : ℝ) (m m2 : ℕ) :=
  1+(2*differenceConstant2 M C m m2+1)*logConstant η+
    2*(pieceConstant M C m)^2

/-- The independent second horizon forces the inner exponent to
be small enough to absorb all the fixed polynomial losses. -/
theorem nested_margin {θ η : ℝ} {m2 : ℕ}
    (hθ : 0≤θ) (hη : 0<η) (hηmax : η≤1/36) (hm : 0<m2)
    (hmη : 8/(m2:ℝ)≤η) (hgate : 100*(20*θ)*(2:ℝ)^m2≤η) :
    16296*θ≤η ∧ 13786*θ≤η ∧ 836*θ≤1 := by
  have hm' : 0<(m2:ℝ) := by exact_mod_cast hm
  have h8 := (div_le_iff₀ hm').mp hmη
  have h4 : 4≤m2 := by
    by_contra! hz
    have hz' : (m2:ℝ)<4 := by exact_mod_cast hz
    have h := mul_le_mul_of_nonneg_right hηmax hm'.le
    linarith
  have hpow : (16:ℝ)≤(2:ℝ)^m2 := by
    have hh := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) h4
    norm_num at hh
    exact hh
  have hh := mul_le_mul_of_nonneg_left hpow (show 0≤100*(20*θ) by positivity)
  have h1 : 16296*θ≤η := by nlinarith only [hh,hgate,hθ]
  exact ⟨h1,by linarith,by linarith⟩

/-- Both the rank and the piece count losses are bounded by one
constant times n^(98η); the coefficient is independent of n. -/
theorem comparison_bounds {M C n θ η : ℝ} {m m2 q : ℕ}
    (hn : 1≤n) (hθ : 0≤θ) (hη : 0<η) (hηmax : η≤1/36)
    (hm2 : 0<m2) (hmη : 8/(m2:ℝ)≤η) (hgate : 100*(20*θ)*(2:ℝ)^m2≤η)
    (hM : 1≤M) (hC : 0≤C) (hq : 0<q)
    (hU : universeConstant M C m≤n)
    (hpool : (q:ℝ)≤universeConstant M C m*n*(n^θ)^836) :
    (((2*(differenceFactor M C n θ η m m2+1)+1)*(Nat.log 2 q+1):ℕ):ℝ)
      ≤comparisonConstant M C η m m2*n^(98*η) ∧
    ((2*(pieceLoss M C (n^θ) m)^2:ℕ):ℝ)
      ≤comparisonConstant M C η m m2*n^(98*η) := by
  let X := n^θ
  let K := differenceConstant2 M C m m2
  let B := pieceConstant M C m
  let Cp := comparisonConstant M C η m m2
  have hn' : 0<n := by linarith
  have hX : 1≤X := Real.one_le_rpow hn hθ
  have hX0 : 0≤X := by linarith
  have hM0 : 0≤M := by linarith
  have hb : 1≤densityBase M C m := le_max_left _ _
  have hbase : 0≤localConstant M C m := by unfold localConstant; linarith
  have hK : 0≤K := by unfold K differenceConstant2 relativeConstant2 densityConstant; positivity
  have hD0 : 0≤densityConstant M m := by unfold densityConstant; positivity
  have hU0 : 0≤universeConstant M C m := by unfold universeConstant; positivity
  have hB : 0≤B := by unfold B pieceConstant commonConstant coveredConstant centerConstant offsetConstant universeConstant; positivity
  have hlogC : 0≤logConstant η := by
    unfold logConstant
    have hl : 0<Real.log 2 := Real.log_pos (by norm_num)
    positivity
  obtain ⟨hθr,hθp,hθq⟩ := nested_margin hθ hη hηmax hm2 hmη hgate
  have hpw (a : ℕ) : X^a=n^(θ*(a:ℝ)) := by unfold X; rw [←Real.rpow_natCast,←Real.rpow_mul hn'.le]
  have hX836 : X^836≤n := calc
    _ = n^(θ*(836:ℝ)) := by simpa using hpw 836
    _ ≤ n^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le hn (by nlinarith only [hθq])
    _ = _ := Real.rpow_one _
  have hq3 : (q:ℝ)≤n^3 := calc
    _ ≤ universeConstant M C m*n*X^836 := hpool
    _ ≤ n*n*n := by gcongr
    _ = _ := by ring
  have hq8 : (q:ℝ)^2≤n^8 := calc
    _ ≤ (n^3)^2 := pow_le_pow_left₀ (by positivity) hq3 _
    _ = n^6 := by ring
    _ ≤ _ := by gcongr; norm_num
  have hlog := log_budget hn hη hq hq8
  have hq2 : q≤q^2 := by simpa [pow_two] using Nat.mul_le_mul_left q (show 1≤q by omega)
  have hlg : (Nat.log 2 q:ℝ)+1≤logConstant η*n^η :=
    (show (Nat.log 2 q:ℝ)+1≤(Nat.log 2 (q^2):ℝ)+1 by exact_mod_cast Nat.add_le_add_right (Nat.log_mono_right hq2) 1).trans hlog
  have hk := difference_envelope (M:=M) (C:=C) (m:=m) (m2:=m2) hn hθ hη.le hM
  have hprod : 1≤n^(96*η)*X^16296 :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hn (by positivity)) (one_le_pow₀ hX)
  have hk2 : 2*((differenceFactor M C n θ η m m2:ℝ)+1)+1≤(2*K+1)*n^(96*η)*X^16296 := by
    change (differenceFactor M C n θ η m m2:ℝ)+1≤K*n^(96*η)*X^16296 at hk
    calc
      _ ≤2*(K*n^(96*η)*X^16296)+1 := by linarith
      _ ≤2*(K*n^(96*η)*X^16296)+n^(96*η)*X^16296 := by linarith only [hprod]
      _ = _ := by ring
  have hpowR : n^(96*η)*X^16296*n^η≤n^(98*η) := by
    rw [hpw,←Real.rpow_add hn',←Real.rpow_add hn']
    exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num; linarith)
  have hpowB : X^13786≤n^(98*η) := by
    rw [hpw]
    exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num; linarith)
  have hCpR : (2*K+1)*logConstant η≤Cp := by unfold Cp comparisonConstant K; linarith only [sq_nonneg (pieceConstant M C m)]
  have hCpB : 2*B^2≤Cp := by
    unfold Cp comparisonConstant B
    have h : 0≤(2*K+1)*logConstant η := by positivity
    change 0≤(2*differenceConstant2 M C m m2+1)*logConstant η at h
    linarith
  have hCp0 : 0≤Cp := (show 0≤2*B^2 by positivity).trans hCpB
  have hPiece := piece_envelope (m:=m) hM hC hX
  constructor
  · push_cast
    calc
      _ ≤ ((2*K+1)*n^(96*η)*X^16296)*(logConstant η*n^η) := by gcongr
      _ = ((2*K+1)*logConstant η)*(n^(96*η)*X^16296*n^η) := by ring
      _ ≤ _ := mul_le_mul hCpR hpowR (by positivity) hCp0
  · push_cast
    calc
      _ ≤2*(B*X^6893)^2 := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact pow_le_pow_left₀ (by positivity) hPiece _
      _ = 2*B^2*X^13786 := by ring
      _ ≤ _ := mul_le_mul hCpB hpowB (by positivity) hCp0

section Scaled
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
variable {F : Type*} [Field F] [Module F G] [Module.Finite F G]

def scaledAssembly (J : Finset (Finset G)) (P D : Finset G)
    (M C n θ η : ℝ) (m m2 u : ℕ)
    (cov : CommonBlockHandoff.Covers J P D u
      (coverFactor M C (n^θ) m) (differenceFactor M C n θ η m m2)) : Prop :=
    ∃ j∈J,∃ V : Submodule F G,∃ labels : Finset G,
      ∃ offsets : G → Finset G,∃ Z rest : Finset G,
      let N := ⌊n⌋₊
      let B0 := pieceLoss M C (n^θ) m
      labels⊆J.biUnion cov.center ∧ Z⊆J.biUnion cov.covered ∧
      n^3≤commonLoss M C (n^θ) m*(Z.card:ℝ) ∧
      finrank F V < (2*(differenceFactor M C n θ η m m2+1)+1)*
        (Nat.log 2 (popular D u).card+1) ∧
      N^2≤2*B0^2*labels.card ∧
      (∀ a∈labels,N≤2*B0^2*(offsets a).card ∧
        offsets a⊆cov.offset j ∧ (∀ x∈offsets a,x∈V) ∧
        offsets a⊆popular D u ∧ SpectrumPieceExtraction.shift a (offsets a)⊆P) ∧
      (∀ a∈labels,∀ b∈labels,a≠b →
        Disjoint (SpectrumPieceExtraction.shift a (offsets a)) (SpectrumPieceExtraction.shift b (offsets b))) ∧
      (∀ a∈labels,Disjoint rest (SpectrumPieceExtraction.shift a (offsets a))) ∧
      rest ∪ labels.biUnion (fun a=>SpectrumPieceExtraction.shift a (offsets a))=Z ∧
      let Cp := comparisonConstant M C η m m2
      (finrank F V:ℝ)≤Cp*n^(98*η) ∧
      (N:ℝ)^2≤Cp*n^(98*η)*(labels.card:ℝ) ∧
      ∀ a∈labels,(N:ℝ)≤Cp*n^(98*η)*((offsets a).card:ℝ)

theorem scale_assembly (J : Finset (Finset G)) (P D : Finset G)
    {M C n θ η : ℝ} {m m2 u : ℕ}
    (cov : CommonBlockHandoff.Covers J P D u
      (coverFactor M C (n^θ) m) (differenceFactor M C n θ η m m2))
    (hn : 1≤n) (hθ : 0≤θ) (hη : 0<η) (hηmax : η≤1/36)
    (hm2 : 0<m2) (hmη : 8/(m2:ℝ)≤η) (hgate : 100*(20*θ)*(2:ℝ)^m2≤η)
    (hM : 1≤M) (hC : 0≤C) (hJ : J.Nonempty)
    (hU : universeConstant M C m≤n)
    (hpool : ((popular D u).card:ℝ)≤universeConstant M C m*n*(n^θ)^836)
    (h : assemblyWitness (F:=F) J P D M C n θ η m m2 u cov) :
    scaledAssembly (F:=F) J P D M C n θ η m m2 u cov := by
  obtain ⟨j,hj,V,labels,O,Z,rest,hlabels,hZ,hMass,hRank,hcount,hpieces,hdis,hrest,hpartition⟩ := h
  have hq : 0<(popular D u).card := card_pos.mpr ((cov.offset_nonempty j hj).mono (cov.offset_in j hj))
  obtain ⟨hr,hb⟩ := comparison_bounds hn hθ hη hηmax hm2 hmη hgate hM hC hq hU hpool
  let Cp := comparisonConstant M C η m m2
  let N := ⌊n⌋₊
  let B0 := pieceLoss M C (n^θ) m
  have hRank' : (finrank F V:ℝ)≤Cp*n^(98*η) := by
    have hh : (finrank F V:ℝ)≤(((2*(differenceFactor M C n θ η m m2+1)+1)*(Nat.log 2 (popular D u).card+1):ℕ):ℝ) := by exact_mod_cast hRank.le
    exact hh.trans hr
  have hcnt' : (N:ℝ)^2≤((2*B0^2:ℕ):ℝ)*(labels.card:ℝ) := by exact_mod_cast hcount
  refine ⟨j,hj,V,labels,O,Z,rest,hlabels,hZ,hMass,hRank,hcount,hpieces,hdis,hrest,hpartition,
    hRank',hcnt'.trans (mul_le_mul_of_nonneg_right hb (by positivity)),?_⟩
  intro a ha
  have hsize : (N:ℝ)≤((2*B0^2:ℕ):ℝ)*((O a).card:ℝ) := by exact_mod_cast (hpieces a ha).1
  exact hsize.trans (mul_le_mul_of_nonneg_right hb (by positivity))

end Scaled

#print axioms scale_assembly
open Finset Module SpectrumRankBudget SpectrumRankLocalCover
open SpectrumRestrictedGraph MixedEnergyGraph
open Finset Module SpectrumRankBudget SpectrumRankLocalCover SpectrumComityScale
open SpectrumLocalComity SpectrumLocalOverlapTrim SpectrumFixedAnchor
open SpectrumDifferenceFibers SpectrumCommonAnchors SpectrumOverlapBand
open SpectrumRecoveredScale SpectrumComity SpectrumHeightOrbit SpectrumOrbitBudget
open SpectrumTerminalScale SpectrumDisjointBlocks SpectrumBlockScale SpectrumCommonDisplacements
open SpectrumQuantitativeTrace SpectrumTrimmedOrbit SpectrumTrimmedFamily
open SpectrumDenseSelectedBlocks SpectrumRestrictedGraph SpectrumColumnExtraction RestrictedGraphPaths
open SpectrumLocalSpan SpectrumCommonLabels
open SpectrumCommonMixedEnergy






open SpectrumAllAnchors SpectrumCommonSecondLevel

open SpectrumAllAnchors SpectrumCommonSecondLevel

section Source
variable {G 𝔽 : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
  [Field 𝔽] [Module 𝔽 G] [Module.Finite 𝔽 G]

theorem source_scaled_span {Delta P : Finset G} {T : ℕ} {n ε C U : ℝ}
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
    (hsteps : 0<steps) (hθ : 0<θ) (hθmax : θ≤1/464)
    (he6 : ε≤1/6) (heθ : ε≤θ) (hmθ : 8/(steps:ℝ)≤θ)
    (hδ : 0≤lossExponent T ε)
    (hδθ : 100*lossExponent T ε*(2:ℝ)^steps≤θ)
    (hNrank : budgetThreshold (lossConstant T ε C U) θ steps≤n)
    (hNnew : budgetThreshold (2*lossConstant T ε C U) θ steps≤n)
    {η : ℝ} {m2 : ℕ} (hη : 0<η) (hηmax : η≤1/36) (heη : ε≤η)
    (hm2 : 0<m2) (hmη : 8/(m2:ℝ)≤η)
    (hδ2 : 100*(20*θ)*(2:ℝ)^m2≤η)
    (hNaux : budgetThreshold (2*auxiliaryConstant (lossConstant T ε C U) C steps) η m2≤n)
    (hUniverseN : universeConstant (lossConstant T ε C U) C steps≤n)
    (hNspan : spanThreshold (lossConstant T ε C U) θ steps≤n)
    (hsparse : ∀ W : Submodule 𝔽 G, 2*(finrank 𝔽 W:ℝ)≤n →
      (((Delta.filter (·∈W)).card):ℝ)≤16*(finrank 𝔽 W:ℝ)*n^(1+2*ε))
    {us : List (TrimmedPiece P T n ε C U)} {Rend : Finset G}
    (trace : TrimTrace P T n ε C U P us Rend) :
    let M := lossConstant T ε C U
    let Nspan := spanBudget P (lossConstant T ε C U) n θ steps
    let Nrank := rankBudget P (scaleCeiling (lossZ T n ε C U)) (growth n steps) steps
    (Nspan:ℝ)≤n^(232*θ) ∧ 2*(Nspan:ℝ)≤n ∧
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
      (let I := vs.toFinset
       let Q := fun B => localClass P H S R b B
       let V := labels H
       let t := commonThreshold I Q V (2*R*s)
       let D := commonPool I Q V t
       I.Nonempty ∧ D.Nonempty ∧ D⊆V ∧ 0<t ∧
       (∀ d∈D,t≤occurrence I Q d) ∧
       pairMass I Q≤2*pairMass I (fun B=>retainPairs (Q B) D) ∧
       n*(I.card:ℝ)≤2048*(R:ℝ)*Z^5*(bucketCount P:ℝ)^2*(2:ℝ)^b*(t:ℝ)) ∧
      (let I := vs.toFinset
       let Q := fun B => localClass P H S R b B
       let V := labels H
       let t := commonThreshold I Q V (2*R*s)
       let D := commonPool I Q V t
       let Q' := fun B=>retainPairs (Q B) D
       let J := heavyBlocks I (fun B=>(Q' B).card) (pairMass I Q)
       J.Nonempty ∧ J⊆I ∧ pairMass I Q≤4*pairMass J Q' ∧
       (I.card:ℝ)≤1024*Z^2*(bucketCount P:ℝ)^2*(J.card:ℝ) ∧
       (∀ B∈J,wholeWitness P B D H S s (bucketCount P) R b L Z) ∧
       (let Kcap := 1088*(poolConstant (2*M) steps)^4*n^(1+24*θ)
        let F := 524288*Z^29*n^(3*ε)
        let W := 2048*Z^2*(bucketCount P:ℝ)^2
        ∃ u : ℕ,0<u ∧
          ((popular D u).card:ℝ)≤C*(firstConstant M)^4*(secondConstant M steps)^2*n*(n^θ)^836 ∧
          (s:ℝ)^2≤secondConstant M steps*n*(n^θ)^335*(u:ℝ) ∧
          (s:ℝ)^2*n≤thresholdFactor R W Kcap F n*u ∧
          (popular D u).card*u^2*(t*2^b)^4≤E8 P ∧
          ∃ uB : Finset G → ℕ,(∃ B∈J,uB B=u) ∧
          (∀ B∈J,u≤uB B ∧
            SecondLevelBlockTransfer.second D (popular B (threshold B (64*L))) (uB B)⊆popular D u ∧
            wholeSelected P B D H S s (bucketCount P) R b L Z (uB B) ∧
            extractionWitness B D s L (uB B) M C n θ η steps m2) ∧
          ∃ cov : CommonBlockHandoff.Covers J P D u
            (coverFactor M C (n^θ) steps) (differenceFactor M C n θ η steps m2),
            cov.block=id ∧
            (∀ B∈J,cov.offset B⊆SecondLevelBlockTransfer.second D
              (popular B (threshold B (64*L))) (uB B)) ∧
            (∀ B∈J,n≤offsetLoss M C (n^θ) steps*((cov.offset B).card:ℝ)) ∧
            scaledAssembly (F:=𝔽) J P D M C n θ η steps m2 u cov) ∧
       (∀ d∈D,t*2^b≤rep P d) ∧
       ∃ u : ℕ,0<u ∧ (popular D u).card*u^2*(t*2^b)^4≤E8 P ∧
         ∃ uB : Finset G → ℕ, (∃ B∈J,uB B=u) ∧
         ∀ B∈J,u≤uB B ∧
           SecondLevelBlockTransfer.second D (popular B (threshold B (64*L))) (uB B)⊆popular D u ∧
           blockAt P B D H (Q' B) R b s L (bucketCount P) steps M n θ Z (uB B)) ∧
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
        (∀ q∈K,q∈Submodule.span 𝔽 (K : Set G)) ∧
        finrank 𝔽 (Submodule.span 𝔽 (K : Set G))<Nspan ∧
        finrank 𝔽 ↥(Submodule.span 𝔽 (K : Set G) ⊔ Submodule.span 𝔽 ({v} : Set G) : Submodule 𝔽 G)≤Nspan ∧
        T⊆Delta.filter (·∈(Submodule.span 𝔽 (K : Set G) ⊔ Submodule.span 𝔽 ({v} : Set G))) ∧
        (K.card:ℝ)≤16*n^(1+234*θ) ∧
        (A.card:ℝ)≤256*ceilingConstant M*n^(1+235*θ) ∧
        X⊆B ∧ D⊆B ∧ D⊆X.biUnion (fun x=>SpectrumPieceExtraction.shift x K) ∧
        s≤4*L*D.card ∧ X.card*K.card≤4*L*s ∧
        (∀ y∈D,∃ x∈X,y-x∈Submodule.span 𝔽 (K : Set G)) ∧
        ∀ e∈Y,(d,e)∈localClass P H S R b B ∧ a-e∈B ∧ (a,a-e)∈H := by
  obtain ⟨hNs,hNsRank,hNr,hNrRank,hW,j,hj,l,hl,k,hk,b,hb,hR,hL,hLmax,hZ,hJZ,hFfloor,hK,hbFloor,hvs,hpair,hcount,hlabel,hclass,hcommon,hheavy,hlocal⟩ :=
    source_assembled_span (𝔽:=𝔽) hT hn he hC hU hp hP hPlo hsmall hN hNheight h4 h8 hPD
      hsteps hθ hθmax he6 heθ hmθ hδ hδθ hNrank hNnew hη hηmax heη hm2 hmη hδ2 hNaux hNspan hsparse trace
  refine ⟨hNs,hNsRank,hNr,hNrRank,hW,j,hj,l,hl,k,hk,b,hb,hR,hL,hLmax,hZ,hJZ,hFfloor,hK,hbFloor,hvs,hpair,hcount,hlabel,hclass,hcommon,?_,hlocal⟩
  obtain ⟨hJ,hJI,hJM,hJcount,hwide,hcommon2,hfirst,hOld⟩ := hheavy
  refine ⟨hJ,hJI,hJM,hJcount,hwide,?_,hfirst,hOld⟩
  obtain ⟨u,hu,hUniverse,hscale,hthreshold,hE8,uB,huB,hallB,cov,hblock,hoffset,hOffset,hAssembly⟩ := hcommon2
  refine ⟨u,hu,hUniverse,hscale,hthreshold,hE8,uB,huB,hallB,cov,hblock,hoffset,hOffset,?_⟩
  exact scale_assembly _ _ _ cov hn hθ.le hη hηmax hm2 hmη hδ2
    (source_constant_ge_one (T:=T) he hC hU) hC hJ hUniverseN hUniverse hAssembly

#print axioms source_scaled_span
end Source

#print axioms nested_margin
#print axioms comparison_bounds
#print axioms relative_envelope
#print axioms difference_envelope
#print axioms piece_envelope
end SpectrumAssemblyScale

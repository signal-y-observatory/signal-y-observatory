import SpectrumCommonMixedEnergy
import MixedPoolRecovery

/-! Transfer the checked mixed energy of the surviving common-label
rows to popular differences of the very same original block. -/
noncomputable section
open scoped Classical BigOperators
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
namespace SpectrumFirstLevelPool
set_option maxHeartbeats 1200000
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- The stronger row restriction costs exactly a factor 64 in the
threshold loss. No new set or anchor is introduced. -/
theorem row_budget {s A Y v E R J : ℕ} {Z : ℝ}
    (hs : 0<s) (hZ : 0≤Z)
    (hy : (s:ℝ)≤4096*(R:ℝ)*Z^2*(J:ℝ)^2*Y)
    (hA : A≤2*R*v) (hE : (Y*v)^2≤s*E) :
    s*A^2≤(64*graphLoss R J Z)*E := by
  have hy' : (s:ℝ)≤512*(R:ℝ)*(J:ℝ)^2*Z^2*((8*Y:ℕ):ℝ) := by
    push_cast
    calc
      _ ≤4096*(R:ℝ)*Z^2*(J:ℝ)^2*Y := hy
      _ = _ := by ring
  have hE' : ((8*Y)*v)^2≤s*(64*E) := by
    calc
      _ =64*(Y*v)^2 := by ring
      _ ≤64*(s*E) := Nat.mul_le_mul_left _ hE
      _ = _ := by ring
  have h := relative_energy hs hZ hy' hA hE'
  calc
    _ ≤graphLoss R J Z*(64*E) := h
    _ = _ := by ring

/-- A genuine popular difference in B is recovered from the reflected
row with all original points still in B. The discarded energy is charged
before the square is taken. -/
theorem transfer (B A Y : Finset G) (a : G) {s L : ℕ}
    (hs : B.card=s) (hL : 0<L)
    (hend : ∀ y∈Y,a-y∈B)
    (hbudget : s*A.card^2≤L*energy Y A) :
    let t := threshold B L
    let K := popular B t
    0<t ∧ 2*(A.card^2*(t-1))≤energy Y A ∧
    (energy Y A)^2≤4*A.card^2*Y.card*energy Y K := by
  let t := threshold B L
  let K := popular B t
  have ht : 0<t := by simp [t,threshold]
  have hdiv : 2*L*(t-1)≤s := by
    unfold t threshold
    rw [Nat.add_sub_cancel,hs,mul_comm]
    exact Nat.div_mul_le_self _ _
  have hd : L*(2*(A.card^2*(t-1)))≤L*energy Y A := calc
    _ = (2*L*(t-1))*A.card^2 := by ring
    _ ≤ s*A.card^2 := Nat.mul_le_mul_right _ hdiv
    _ ≤ _ := hbudget
  have hd' : 2*(A.card^2*(t-1))≤energy Y A :=
    Nat.le_of_mul_le_mul_left hd hL
  have hr := MixedPoolRecovery.recovered_from_block Y A B a ht hend (le_refl A.card)
  have hkeep : energy Y A≤2*(energy Y A-A.card^2*(t-1)) := by omega
  refine ⟨ht,hd',?_⟩
  calc
    _ ≤ (2*(energy Y A-A.card^2*(t-1)))^2 := Nat.pow_le_pow_left hkeep _
    _ = 4*(energy Y A-A.card^2*(t-1))^2 := by ring
    _ ≤ 4*(A.card^2*(Y.card*energy Y K)) := Nat.mul_le_mul_left _ hr
    _ = _ := by ring

theorem recovered_row (B A Y : Finset G) (a : G) {s R J v : ℕ} {Z : ℝ}
    (hs : B.card=s) (hsp : 0<s) (hL : 0<graphLoss R J Z)
    (hZ : 0≤Z)
    (hy : (s:ℝ)≤4096*(R:ℝ)*Z^2*(J:ℝ)^2*Y.card)
    (hA : A.card≤2*R*v) (hE : (Y.card*v)^2≤s*energy Y A)
    (hend : ∀ y∈Y,a-y∈B) :
    let t := threshold B (64*graphLoss R J Z)
    let K := popular B t
    0<t ∧ 2*(A.card^2*(t-1))≤energy Y A ∧
    (energy Y A)^2≤4*A.card^2*Y.card*energy Y K := by
  exact transfer B A Y a hs (Nat.mul_pos (by decide) hL) hend
    (row_budget hsp hZ hy hA hE)

/-- Normalize the recovered energy by the actual row and anchor
counts, retaining the original common-height scale. -/
theorem recovered_floor {s v y A R E EK : ℕ}
    (hv : 0<v) (hy : 0<y) (hA : A≤2*R*v)
    (hE : (y*v)^2≤s*E) (htransfer : E^2≤4*A^2*y*EK) :
    y^3*v^2≤16*R^2*s^2*EK := by
  have hh : (y*v)^4≤s^2*(4*A^2*y*EK) := calc
    _ = ((y*v)^2)^2 := by ring
    _ ≤ (s*E)^2 := Nat.pow_le_pow_left hE _
    _ = s^2*E^2 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ htransfer
  have hbound : s^2*(4*A^2*y*EK)≤s^2*(4*(2*R*v)^2*y*EK) := by
    gcongr
  have hcancel : (y*v^2)*(y^3*v^2)≤(y*v^2)*(16*R^2*s^2*EK) := calc
    _ = (y*v)^4 := by ring
    _ ≤ _ := hh.trans hbound
    _ = _ := by ring
  exact Nat.le_of_mul_le_mul_left hcancel (Nat.mul_pos hy (Nat.pow_pos hv))

section Rank
variable {F : Type*} [Field F] [Module F G] [Module.Finite F G]

/-- Bound the entire first-level pool, not just its prior graph image. -/
theorem pool_bound (Delta P B : Finset G)
    {L Lmax R m U limit cap : ℕ} (hB : B.Nonempty)
    (hBP : B⊆P) (hPD : P⊆Delta) (hL : 0<L) (hLmax : L≤Lmax)
    (hR : 0<R) (hm : 0<m) (hgrowth : P.card^2≤R^m)
    (hbudget : rankBudget P Lmax R m≤U) (hlimit : U≤limit)
    (hsparse : ∀ W : Submodule F G, finrank F W≤limit →
      (Delta.filter (·∈W)).card≤cap*finrank F W) :
    (popular B (threshold B L)).card≤64*(maxPoolLoss Lmax m)^4*U*cap := by
  let Q := maxPoolLoss Lmax m
  have hp : 2≤2*L := by omega
  have hpool := PopularityScale.pool_nonempty B hB hp
  have hg : B.card^2≤R^m*(PopularityScale.pool B (2*L)).card := calc
    _ ≤ P.card^2 := Nat.pow_le_pow_left (card_le_card hBP) _
    _ ≤ R^m := hgrowth
    _ ≤ _ := by simpa using Nat.mul_le_mul_left (R^m) (card_pos.mpr hpool)
  have hQ (i : ℕ) (hi : i<m) : PopularityScale.loss (2*L) i≤Q :=
    (loss_mono_base (Nat.mul_le_mul_left _ hLmax) i).trans
      (loss_mono_index (by omega : 0<2*Lmax) hi.le)
  have hbudget' (i : ℕ) (hi : i<m) :
      (2*(131072*(2*(PopularityScale.loss (2*L) i)^2)^6*R^4)+1)*
        (Nat.log 2 (B.card^2)+1)≤U := by
    apply le_trans _ hbudget
    unfold rankBudget
    have hlog : Nat.log 2 (B.card^2)≤Nat.log 2 (P.card^2) :=
      Nat.log_mono_right (Nat.pow_le_pow_left (card_le_card hBP) _)
    change _≤(2*(131072*(2*Q^2)^6*R^4)+1)*(Nat.log 2 (P.card^2)+1)
    gcongr
    exact hQ i hi
  obtain ⟨i,hi,hi'⟩ := PopularPoolRankBound.initial_pool_bound (F := F) Delta B hB
    (hBP.trans hPD) hp hR hm hg hbudget' hlimit hsparse
  change (PopularityScale.pool B (2*L)).card≤_
  exact hi'.trans (by gcongr; exact hQ i hi)

/-- Increasing the fixed envelope constant absorbs the extra factor
in the popularity threshold without changing the loss exponent. -/
theorem enlarged_ceiling {Z : ℝ} (hZ : 1≤Z) :
    64*scaleCeiling Z≤scaleCeiling (2*Z) := by
  let c : ℝ := (1024*(16385:ℝ)^2)^2
  have hx : 1≤c*Z^100 := by
    have hc : 1≤c := by norm_num [c]
    exact one_le_mul_of_one_le_of_one_le hc (one_le_pow₀ hZ)
  have h := Nat.ceil_lt_add_one (show 0≤c*Z^100 by positivity [show 0≤Z by linarith])
  have hh := Nat.le_ceil (c*(2*Z)^100)
  have hpow : c*(2*Z)^100=(2:ℝ)^100*(c*Z^100) := by rw [mul_pow]; ring
  have hs : (64:ℝ)*(c*Z^100+1)≤(2:ℝ)^100*(c*Z^100) := by
    norm_num
    linarith
  have hle : (64:ℝ)*(scaleCeiling Z:ℝ)≤(scaleCeiling (2*Z):ℝ) := by
    change (scaleCeiling Z:ℝ)<c*Z^100+1 at h
    change c*(2*Z)^100≤(scaleCeiling (2*Z):ℝ) at hh
    rw [hpow] at hh
    linarith only [h,hs,hh]
  exact_mod_cast hle

theorem quantitative_pool (Delta P B : Finset G)
    {M n ε δ θ : ℝ} {m L : ℕ}
    (hM : 1≤M) (hθ : 0<θ) (hθmax : θ≤1/36) (he : 0≤ε)
    (he6 : ε≤1/6) (heθ : ε≤θ) (hδ : 0≤δ) (hm : 0<m)
    (hmθ : 8/(m:ℝ)≤θ) (hδθ : 100*δ*(2:ℝ)^m≤θ)
    (hN : budgetThreshold (2*M) θ m≤n)
    (hp : 0<P.card) (hP : (P.card:ℝ)≤16*n^(3+3*ε))
    (hB : B.Nonempty) (hBP : B⊆P) (hPD : P⊆Delta)
    (hL : 0<L) (hLmax : L≤scaleCeiling (M*n^δ))
    (hsparse : ∀ W : Submodule F G, 2*(finrank F W:ℝ)≤n →
      (((Delta.filter (·∈W)).card):ℝ)≤16*(finrank F W:ℝ)*n^(1+2*ε)) :
    ((popular B (threshold B (64*L))).card:ℝ)
      ≤1088*(poolConstant (2*M) m)^4*n^(1+24*θ) := by
  let Lmax := scaleCeiling ((2*M)*n^δ)
  let N := rankBudget P Lmax (growth n m) m
  let Q := maxPoolLoss Lmax m
  have hM' : 1≤2*M := by linarith
  have hn : 1≤n := by have := (le_max_left 256 ((budgetConstant (2*M) θ m)^(1/θ))).trans hN; linarith
  have hz : 1≤M*n^δ := one_le_mul_of_one_le_of_one_le hM (Real.one_le_rpow hn hδ)
  have hmax : 64*L≤Lmax := by
    calc
      _ ≤64*scaleCeiling (M*n^δ) := Nat.mul_le_mul_left _ hLmax
      _ ≤scaleCeiling (2*(M*n^δ)) := enlarged_ceiling hz
      _ = Lmax := by unfold Lmax; rw [mul_assoc]
  obtain ⟨hg,hgrowth,hNr,hNrHalf⟩ := close_rank_budget P hM' hθ hθmax hδ he6 hm hmθ hδθ hN hp hP
  have hQ : (Q:ℝ)≤poolConstant (2*M) m*n^θ := pool_budget hM' hn hδ hδθ
  have hb := pool_bound (F:=F) Delta P B (L:=64*L) (Lmax:=Lmax)
    (R:=growth n m) (m:=m) (U:=N) (limit:=N) (cap:=sourceCap n ε)
    hB hBP hPD (Nat.mul_pos (by decide) hL) hmax hg hm hgrowth
    le_rfl le_rfl (sparse_round Delta hNrHalf hsparse)
  have hpower : (n^θ)^4=n^(4*θ) := by
    rw [←Real.rpow_natCast,←Real.rpow_mul (by linarith : 0≤n)]
    norm_num
    congr 1 <;> ring
  calc
    _ ≤64*(Q:ℝ)^4*(N:ℝ)*(sourceCap n ε:ℝ) := by exact_mod_cast hb
    _ ≤64*(poolConstant (2*M) m*n^θ)^4*n^(18*θ)*(17*n^(1+2*ε)) := by
      gcongr
      exact cap_round hn he
    _ =1088*(poolConstant (2*M) m)^4*(n^(4*θ)*n^(18*θ)*n^(1+2*ε)) := by
      rw [mul_pow,hpower]; ring
    _ =1088*(poolConstant (2*M) m)^4*n^(1+22*θ+2*ε) := by
      rw [←Real.rpow_add (by linarith : 0<n),←Real.rpow_add (by linarith : 0<n)]
      congr 2 <;> ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Real.rpow_le_rpow_of_exponent_le hn (by linarith)

end Rank

section Source
variable {G 𝔽 : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
  [Field 𝔽] [Module 𝔽 G] [Module.Finite 𝔽 G]

theorem source_first_level_pool {Delta P : Finset G} {T : ℕ} {n ε C U : ℝ}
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
       ∀ B∈J, B⊆P ∧ B.card=s ∧
         (((popular B (threshold B (64*L))).card):ℝ)≤
           1088*(poolConstant (2*M) steps)^4*n^(1+24*θ) ∧
         ∃ d∈(Q' B).image Prod.fst, ∃ C : Finset G,
         let A := graphAnchor B (localGraph H B) d
         C⊆A ∧ A⊆B ∧ 2^b≤A.card ∧ A.card≤2*R*2^b ∧ 2^b≤2*C.card ∧
         ∀ a∈C, ∃ Y : Finset G,
           Y=atAnchor B (localGraph H B) (localRow (Q' B) d) a ∧ Y⊆D ∧
           (s:ℝ)≤4096*(R:ℝ)*Z^2*(bucketCount P:ℝ)^2*(Y.card:ℝ) ∧
           (Y.card*2^b)^2≤s*MixedEnergyGraph.energy Y A ∧
           (Y.card*2^b)^2≤s*MixedEnergyGraph.energy D A ∧
           (Y.card*2^b)^2≤s*MixedEnergyGraph.energy B A ∧
           (MixedEnergyGraph.energy Y A)^2≤
             4*A.card^2*Y.card*MixedEnergyGraph.energy Y (popular B (threshold B (64*L))) ∧
           Y.card^3*(2^b)^2≤16*R^2*s^2*
             MixedEnergyGraph.energy Y (popular B (threshold B (64*L))) ∧
           ∀ e∈Y,(d,e)∈Q' B ∧ a-e∈B ∧ (a,a-e)∈H) ∧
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
    source_common_mixed_energy (𝔽:=𝔽) hT hn he hC hU hp hP hPlo hsmall hN hNheight h4 h8 hPD
      hsteps hθ hθmax he6 heθ hmθ hδ hδθ hNrank hNspan hsparse trace
  refine ⟨hNs,hNsRank,hNr,hNrRank,hW,j,hj,l,hl,k,hk,b,hb,hR,hL,hLmax,hZ,hJZ,hFfloor,hK,hbFloor,hvs,hpair,hcount,hlabel,hclass,hcommon,?_,hlocal⟩
  dsimp only at hheavy ⊢
  obtain ⟨hJ,hJI,hMass,hCount,hdata⟩ := hheavy
  refine ⟨hJ,hJI,hMass,hCount,?_⟩
  intro B hB
  obtain ⟨hBP,hs,d,hd,C',hCA,hAB,hAlo,hAhi,hC',hY⟩ := hdata B hB
  have hBne : B.Nonempty := by
    apply card_pos.mp
    have h := card_le_card hAB
    have hv : 0<(2:ℕ)^b := Nat.pow_pos (by decide)
    omega
  have hsp : 0<targetSize n ε C T j := hs ▸ card_pos.mpr hBne
  have hPool := quantitative_pool (F:=𝔽) Delta P B
    (M:=lossConstant T ε C U) (δ:=lossExponent T ε) (L:=graphLoss (trimRatio (2^l) (2^k)) (bucketCount P) (lossZ T n ε C U))
    (source_constant_ge_one (T:=T) he hC hU) hθ (by linarith) he.le he6 heθ hδ hsteps hmθ hδθ
      hNnew hp hP hBne hBP hPD hL hLmax hsparse
  refine ⟨hBP,hs,hPool,d,hd,C',hCA,hAB,hAlo,hAhi,hC',?_⟩
  intro a ha
  obtain ⟨Y,hYeq,hYD,hYlo,hEY,hED,hEB,hend⟩ := hY a ha
  have htrans := recovered_row B _ Y a hs hsp hL (by linarith [hZ]) hYlo hAhi hEY
    (fun e he => (hend e he).2.1)
  have hypos : 0<Y.card := by
    by_contra! hc
    have hy0 : Y.card=0 := by omega
    have hsp' : 0<(targetSize n ε C T j:ℝ) := by exact_mod_cast hsp
    rw [hy0,Nat.cast_zero,mul_zero] at hYlo
    linarith only [hsp',hYlo]
  have hf := recovered_floor (Nat.pow_pos (by decide : 0<(2:ℕ))) hypos hAhi hEY htrans.2.2
  exact ⟨Y,hYeq,hYD,hYlo,hEY,hED,hEB,htrans.2.2,hf,hend⟩

#print axioms source_first_level_pool
end Source

#print axioms quantitative_pool
#print axioms enlarged_ceiling
#print axioms recovered_floor
#print axioms row_budget
#print axioms transfer
#print axioms recovered_row
#print axioms pool_bound
end SpectrumFirstLevelPool

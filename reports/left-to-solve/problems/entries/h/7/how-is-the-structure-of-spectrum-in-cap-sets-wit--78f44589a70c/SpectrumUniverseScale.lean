import SpectrumWideSecondLevel

/-! Close the numerical common-universe gate. Both popularity scales
refer to the actual original two-level pool, not to an assumed
cardinality or to an enlarged second-level vertex set. -/
noncomputable section
open scoped Classical BigOperators
open Finset Module MixedEnergyGraph SpectrumWideSecondLevel
open SpectrumRankBudget SpectrumComityScale
open SpectrumAllAnchors SpectrumCommonSecondLevel
namespace SpectrumUniverseScale
set_option maxHeartbeats 1500000

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- Disjoint nonempty original blocks cannot repeat. -/
theorem distinct_blocks (bs : List (Finset G))
    (hd : bs.Pairwise fun B C=>Disjoint B C)
    (hne : ∀ B∈bs,B.Nonempty) : bs.toFinset.card=bs.length := by
  apply List.toFinset_card_of_nodup
  induction bs with
  | nil => simp
  | cons B bs ih =>
    obtain ⟨hhead,htail⟩ := List.pairwise_cons.mp hd
    rw [List.nodup_cons]
    refine ⟨?_,ih htail (fun C hc=>hne C (List.mem_cons_of_mem B hc))⟩
    intro hB
    obtain ⟨x,hx⟩ := hne B (List.mem_cons_self)
    exact Finset.disjoint_left.mp (hhead B hB) hx hx

/-- The original edge mass and fourth-moment capacity bound the
number of distinct original blocks times their common size. -/
theorem block_count {p s h i Z bins : ℝ}
    (hp : 0<p) (hs : 0<s) (hh : 0≤h)
    (hf : p*s≤2*Z*h) (hc : h^2≤16*bins^2*p*i*s^3) :
    p≤64*Z^2*bins^2*i*s := by
  have hp0 : 0≤p*s := by positivity
  apply le_of_mul_le_mul_left _ (show 0<p*s^2 by positivity)
  calc
    _ = (p*s)^2 := by ring
    _ ≤ (2*Z*h)^2 := pow_le_pow_left₀ hp0 hf _
    _ = 4*Z^2*h^2 := by ring
    _ ≤4*Z^2*(16*bins^2*p*i*s^3) := mul_le_mul_of_nonneg_left hc (by positivity)
    _ = _ := by ring

/-- Multiply the witnessed first threshold by the original block
size, so the later cancellation uses exactly the same s. -/
theorem first_scale {n p s i R Z bins m : ℝ}
    (hn : 0≤n) (hs : 0≤s)
    (hP : n^3≤5*p) (hI : p≤64*Z^2*bins^2*i*s)
    (hm : n*i≤2048*R*Z^5*bins^2*m) :
    n^4≤655360*R*Z^7*bins^4*(m*s) := by
  calc
    _ = n*n^3 := by ring
    _ ≤ n*(5*p) := mul_le_mul_of_nonneg_left hP hn
    _ ≤ n*(5*(64*Z^2*bins^2*i*s)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hI (by norm_num)) hn
    _ = 320*Z^2*bins^2*s*(n*i) := by ring
    _ ≤ 320*Z^2*bins^2*s*(2048*R*Z^5*bins^2*m) :=
      mul_le_mul_of_nonneg_left hm (by positivity)
    _ = _ := by ring

def firstConstant (M : ℝ) : ℝ := 655360*16385*M^34
def secondConstant (M : ℝ) (steps : ℕ) : ℝ :=
  factorConstant (16385*M^23) (2048*M^4)
    (1088*(poolConstant (2*M) steps)^4) (524288*M^29)

theorem z_envelope {M n δ θ : ℝ} (hn : 1≤n) (hM : 1≤M)
    (hδ : 0≤δ) (hδθ : δ≤θ) :
    1≤M*n^δ ∧ M*n^δ≤M*n^θ := by
  exact ⟨one_le_mul_of_one_le_of_one_le hM (Real.one_le_rpow hn hδ),
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn hδθ) (by linarith)⟩

theorem ratio_envelope {R Z M X : ℝ} (hZ : 1≤Z) (hZX : Z≤M*X)
    (hR : R≤16384*Z^23+1) :
    R≤16385*M^23*X^23 := by
  have hz23 : 1≤Z^23 := one_le_pow₀ hZ
  calc
    _ ≤16384*Z^23+1 := hR
    _ ≤16385*Z^23 := by linarith
    _ ≤16385*(M*X)^23 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hZX _) (by norm_num)
    _ = _ := by ring

theorem first_envelope {n s R Z bins m M X : ℝ}
    (hs : 0≤s) (hm : 0≤m) (hR : 0≤R) (hbin : 0≤bins)
    (hZ : 1≤Z) (hZX : Z≤M*X) (hbins : bins≤Z)
    (hRb : R≤16384*Z^23+1)
    (hscale : n^4≤655360*R*Z^7*bins^4*(m*s)) :
    n^4≤firstConstant M*X^34*(m*s) := by
  calc
    _ ≤655360*R*Z^7*bins^4*(m*s) := hscale
    _ ≤655360*(16385*M^23*X^23)*(M*X)^7*(M*X)^4*(m*s) := by
      have hR' := ratio_envelope hZ hZX hRb
      have hR0 : 0≤16385*M^23*X^23 := hR.trans hR'
      have hZX0 : 0≤M*X := by linarith
      have hbins' := hbins.trans hZX
      gcongr
    _ = _ := by unfold firstConstant; ring

/-- Instantiate the checked broad-anchor factor by a fixed loss
constant and the common small exponent. -/
theorem second_envelope {n ε θ δ M R Z bins s u : ℝ} {steps : ℕ}
    (hn : 1≤n) (hθ : 0≤θ) (he : 0≤ε) (heθ : ε≤θ)
    (hM : 1≤M) (hδ : 0≤δ) (hδθ : δ≤θ) (hZe : Z=M*n^δ)
    (hR : 0≤R) (hbin : 0≤bins) (hbins : bins≤Z)
    (hRb : R≤16384*Z^23+1) (hu : 0≤u)
    (hscale : s^2*n≤thresholdFactor R (2048*Z^2*bins^2)
      (1088*(poolConstant (2*M) steps)^4*n^(1+24*θ))
      (524288*Z^29*n^(3*ε)) n*u) :
    s^2≤secondConstant M steps*n*(n^θ)^335*u := by
  let X := n^θ
  let W := 2048*Z^2*bins^2
  let K := 1088*(poolConstant (2*M) steps)^4*n^(1+24*θ)
  let F := 524288*Z^29*n^(3*ε)
  let r := 16385*M^23
  let w := 2048*M^4
  let k := 1088*(poolConstant (2*M) steps)^4
  let f := 524288*M^29
  have hn' : 0<n := by linarith
  have hM0 : 0≤M := by linarith
  have hX : 1≤X := Real.one_le_rpow hn hθ
  obtain ⟨hZ,hZX⟩ := z_envelope hn hM hδ hδθ
  rw [←hZe] at hZ hZX
  have hZ0 : 0≤Z := by linarith
  have hRb' : R≤r*X^23 := ratio_envelope hZ hZX hRb
  have hWb : W≤w*X^4 := calc
    _ ≤2048*(M*X)^2*(M*X)^2 := by unfold W; gcongr; exact hbins.trans hZX
    _ = _ := by unfold w; ring
  have hpow (a : ℕ) : X^a=n^(θ*(a:ℝ)) := by
    unfold X
    rw [←Real.rpow_natCast,←Real.rpow_mul hn'.le]
  have hKb : K≤k*n*X^24 := by
    unfold K k
    rw [hpow]
    have h : n^(1+24*θ)=n*n^(θ*(24:ℝ)) := by
      rw [Real.rpow_add hn',Real.rpow_one]
      congr 2 <;> ring
    rw [h]
    ring_nf
    rfl
  have hFb : F≤f*X^32 := calc
    _ ≤524288*(M*X)^29*X^3 := by
      unfold F
      gcongr
      rw [hpow]
      exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num; linarith)
    _ = _ := by unfold f; ring
  have hfactor := factor_envelope (R:=R) (W:=W) (Kcap:=K) (F:=F) (r:=r) (w:=w) (k:=k) (f:=f)
    hn' hX hR (by unfold W; positivity) (by unfold K; positivity) (by unfold F; positivity)
    (by unfold r; positivity) (by unfold w; positivity) (by unfold k; positivity) (by unfold f; positivity)
    hRb' hWb hKb hFb
  apply le_of_mul_le_mul_right _ hn'
  calc
    _ ≤thresholdFactor R W K F n*u := hscale
    _ ≤(factorConstant r w k f*n^2*X^335)*u := mul_le_mul_of_nonneg_right hfactor hu
    _ = _ := by unfold secondConstant r w k f X; ring

/-- Exactly cancel the block size between the two popularity scales.
The E8 budget is charged to the actual whole common universe. -/
theorem cancel_scales {n s m u q A B C X : ℝ}
    (hn : 0<n) (hs : 0≤s) (hm : 0≤m) (hu : 0≤u) (hq : 0≤q)
    (hA : 0≤A) (hB : 0≤B) (hX : 0≤X)
    (h1 : n^4≤A*X^34*(m*s))
    (h2 : s^2≤B*n*X^335*u)
    (h8 : q*u^2*m^4≤C*n^15*X^30) :
    q≤C*A^4*B^2*n*X^836 := by
  have hpow : n^16≤A^4*B^2*n^2*X^806*m^4*u^2 := calc
    _ = (n^4)^4 := by ring
    _ ≤ (A*X^34*(m*s))^4 := pow_le_pow_left₀ (by positivity) h1 _
    _ = (A*X^34)^4*m^4*(s^2)^2 := by ring
    _ ≤ (A*X^34)^4*m^4*(B*n*X^335*u)^2 := by gcongr
    _ = _ := by ring
  have h14 : n^14≤A^4*B^2*X^806*m^4*u^2 := by
    apply le_of_mul_le_mul_left _ (pow_pos hn 2)
    calc
      _ = n^16 := by ring
      _ ≤ _ := hpow
      _ = _ := by ring
  apply le_of_mul_le_mul_left _ (pow_pos hn 14)
  calc
    _ =q*n^14 := by ring
    _ ≤q*(A^4*B^2*X^806*m^4*u^2) := mul_le_mul_of_nonneg_left h14 hq
    _ = A^4*B^2*X^806*(q*u^2*m^4) := by ring
    _ ≤ A^4*B^2*X^806*(C*n^15*X^30) := mul_le_mul_of_nonneg_left h8 (by positivity)
    _ = _ := by ring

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





section Source
variable {G 𝔽 : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
  [Field 𝔽] [Module 𝔽 G] [Module.Finite 𝔽 G]

theorem source_universe_scale {Delta P : Finset G} {T : ℕ} {n ε C U : ℝ}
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
          ∀ B∈J,u≤uB B ∧
            SecondLevelBlockTransfer.second D (popular B (threshold B (64*L))) (uB B)⊆popular D u ∧
            wholeSelected P B D H S s (bucketCount P) R b L Z (uB B)) ∧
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
    source_wide_second_level (𝔽:=𝔽) hT hn he hC hU hp hP hPlo hsmall hN hNheight h4 h8 hPD
      hsteps hθ hθmax he6 heθ hmθ hδ hδθ hNrank hNnew hNspan hsparse trace
  refine ⟨hNs,hNsRank,hNr,hNrRank,hW,j,hj,l,hl,k,hk,b,hb,hR,hL,hLmax,hZ,hJZ,hFfloor,hK,hbFloor,hvs,hpair,hcount,hlabel,hclass,hcommon,?_,hlocal⟩
  let ws := trimHeightGroup us j
  let H := offEdges (selectedEdges (trimEdgeUnion ws) l)
  let bs := ws.map fun u=>u.vertices
  let S := overlapClass P H k
  let R := trimRatio (2^l) (2^k)
  let s := targetSize n ε C T j
  let Z := lossZ T n ε C U
  let L := graphLoss R (bucketCount P) Z
  let vs := selectedBlocks P H S R b bs
  let I := vs.toFinset
  let Q := fun B=>localClass P H S R b B
  let V := labels H
  let t := commonThreshold I Q V (2*R*s)
  let D := commonPool I Q V t
  let Q' := fun B=>retainPairs (Q B) D
  let J := heavyBlocks I (fun B=>(Q' B).card) (pairMass I Q)
  let M := lossConstant T ε C U
  let X := n^θ
  let δ := lossExponent T ε
  let m0 := t*(2^b)
  have hn' : 0<n := by linarith
  have hM : 1≤M := source_constant_ge_one (T:=T) he hC hU
  have hδθ' : δ≤θ := by
    have htwo : 1≤(2:ℝ)^steps := one_le_pow₀ (by norm_num)
    have hh := mul_le_mul_of_nonneg_left htwo hδ
    have hh' : δ≤100*δ*(2:ℝ)^steps := by nlinarith only [hh,hδ]
    exact hh'.trans hδθ
  have hZeq : Z=M*n^δ := rfl
  have hZX : Z≤M*X := by
    rw [hZeq]; exact (z_envelope hn hM hδ hδθ').2
  obtain ⟨hI,hD,hDV,ht,hocc,hMass,hfloor⟩ := hcommon
  have hdata : ∀ B∈vs,B.card=s ∧ B.Nonempty := by
    intro B hB
    obtain ⟨d,a,Y,w,T',K',X',D',hAB,hBP,hs,ha,_⟩ := hlocal B hB
    exact ⟨hs,⟨a,hAB ha⟩⟩
  have hIcard : I.card=vs.length := distinct_blocks vs hpair (fun B hB=>(hdata B hB).2)
  obtain ⟨B0,hB0⟩ := hI
  have hs : 0<s := by
    obtain ⟨hh,hne⟩ := hdata B0 (List.mem_toFinset.mp hB0)
    rw [←hh]; exact card_pos.mpr hne
  have hs' : 0<(s:ℝ) := by exact_mod_cast hs
  have hp' : 0<(P.card:ℝ) := by exact_mod_cast hp
  have hcount' : (H.card:ℝ)^2≤16*(bucketCount P:ℝ)^2*(P.card:ℝ)*(I.card:ℝ)*(s:ℝ)^3 := by
    rw [hIcard]
    exact_mod_cast hcount
  have hi : (P.card:ℝ)≤64*Z^2*(bucketCount P:ℝ)^2*(I.card:ℝ)*(s:ℝ) :=
    block_count hp' hs' (by positivity) hFfloor hcount'
  have hf : n*(I.card:ℝ)≤2048*(R:ℝ)*Z^5*(bucketCount P:ℝ)^2*(m0:ℝ) := by
    unfold m0
    push_cast
    calc
      _ ≤2048*(R:ℝ)*Z^5*(bucketCount P:ℝ)^2*(2:ℝ)^b*(t:ℝ) := hfloor
      _ = _ := by ring
  have hfirst0 := first_scale (by linarith : 0≤n) hs'.le hPlo hi hf
  have hfirstScale := first_envelope hs'.le (by positivity : 0≤(m0:ℝ))
    (by positivity : 0≤(R:ℝ)) (by positivity : 0≤(bucketCount P:ℝ))
    hZ hZX hJZ hR hfirst0
  obtain ⟨hJ,hJI,hJM,hJcount,hwide,huWide,hfirst,huOld⟩ := hheavy
  obtain ⟨u,hu,hthreshold,hUniverse,uB,huB,hallB⟩ := huWide
  have hsecondScale := second_envelope hn hθ.le he.le heθ hM hδ hδθ' hZeq
    (by positivity : 0≤(R:ℝ)) (by positivity : 0≤(bucketCount P:ℝ))
    hJZ hR (by positivity : 0≤(u:ℝ)) hthreshold
  have hUniverse' : ((popular D u).card:ℝ)*(u:ℝ)^2*(m0:ℝ)^4≤(E8 P:ℝ) := by
    exact_mod_cast hUniverse
  have h8' : (E8 P:ℝ)≤C*n^15*X^30 := calc
    _ ≤ C*n^(15+30*ε) := h8
    _ = C*n^15*n^(30*ε) := by
      rw [Real.rpow_add hn']
      norm_num
      ring
    _ ≤ C*n^15*X^30 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      unfold X
      rw [←Real.rpow_natCast,←Real.rpow_mul hn'.le]
      exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num; linarith)
  have hX : 0≤X := by unfold X; positivity
  have hA : 0≤firstConstant M := by unfold firstConstant; positivity
  have hB : 0≤secondConstant M steps := by unfold secondConstant factorConstant; positivity
  have hbound := cancel_scales hn' hs'.le (by positivity : 0≤(m0:ℝ))
    (by positivity : 0≤(u:ℝ)) (by positivity : 0≤((popular D u).card:ℝ))
    hA hB hX hfirstScale hsecondScale (hUniverse'.trans h8')
  exact ⟨hJ,hJI,hJM,hJcount,hwide,⟨u,hu,hbound,hsecondScale,hthreshold,hUniverse,uB,huB,hallB⟩,hfirst,huOld⟩

#print axioms source_universe_scale
end Source

#print axioms distinct_blocks
#print axioms block_count
#print axioms first_scale
#print axioms z_envelope
#print axioms ratio_envelope
#print axioms first_envelope
#print axioms second_envelope
#print axioms cancel_scales
end SpectrumUniverseScale

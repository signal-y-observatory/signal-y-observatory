import SpectrumColumnExtraction
import PopularPoolRankBound

/-! The rank bound is applied to the original spectrum, not to a
replacement for the selected block. The popularity orbit changes only
the threshold for the auxiliary label pool; the graph and cover
remain the ones already extracted. -/
noncomputable section
open scoped Classical BigOperators
open Finset Module SpectrumLocalComity SpectrumLocalOverlapTrim SpectrumFixedAnchor
open SpectrumDifferenceFibers SpectrumCommonAnchors SpectrumOverlapBand
open SpectrumRecoveredScale SpectrumComity SpectrumHeightOrbit SpectrumOrbitBudget
open SpectrumTerminalScale SpectrumDisjointBlocks SpectrumBlockScale
open SpectrumCommonDisplacements SpectrumQuantitativeTrace SpectrumTrimmedOrbit SpectrumTrimmedFamily
open SpectrumDenseSelectedBlocks SpectrumComityScale SpectrumRestrictedGraph SpectrumColumnExtraction
open RestrictedGraphPaths
namespace SpectrumRankLocalCover
set_option maxHeartbeats 600000
variable {G F : Type*} [AddCommGroup G] [DecidableEq G] [Field F] [Module F G] [Module.Finite F G]

theorem loss_mono_base {p q : ℕ} (h : p≤q) (i : ℕ) :
    PopularityScale.loss p i≤PopularityScale.loss q i := by
  induction i with
  | zero => exact h
  | succ i ih =>
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ih _)

theorem loss_mono_step {p : ℕ} (hp : 0<p) (i : ℕ) :
    PopularityScale.loss p i≤PopularityScale.loss p (i+1) := by
  have h := PopularityScale.loss_pos hp i
  have h' : PopularityScale.loss p i≤(PopularityScale.loss p i)^2 := by
    rw [pow_two]
    simpa using Nat.mul_le_mul_left (PopularityScale.loss p i) (show 1≤PopularityScale.loss p i by omega)
  exact h'.trans (by simp [PopularityScale.loss]; omega)

theorem loss_mono_index {p i j : ℕ} (hp : 0<p) (h : i≤j) :
    PopularityScale.loss p i≤PopularityScale.loss p j :=
  monotone_nat_of_le_succ (loss_mono_step hp) h

def maxPoolLoss (L m : ℕ) : ℕ := PopularityScale.loss (2*L) m

def rankBudget (P : Finset G) (L R m : ℕ) : ℕ :=
  (2*(131072*(2*(maxPoolLoss L m)^2)^6*R^4)+1)*(Nat.log 2 (P.card^2)+1)

def sourceCap (n ε : ℝ) : ℕ := ⌈16*n^(1+2*ε)⌉₊

/-- A uniform rank budget bounds the initial label pool of every
actual block. No later, enlarged label pool is substituted into the graph. -/
theorem initial_bound (Delta P B A : Finset G)
    {L Lmax R m U limit cap : ℕ} (hB : B.Nonempty)
    (hBP : B⊆P) (hPD : P⊆Delta) (hL : 0<L) (hLmax : L≤Lmax)
    (hR : 0<R) (hm : 0<m)
    (hgrowth : P.card^2≤R^m) (hbudget : rankBudget P Lmax R m≤U)
    (hlimit : U≤limit)
    (hsparse : ∀ W : Submodule F G, finrank F W≤limit →
      (Delta.filter (·∈W)).card≤cap*finrank F W) :
    ((MixedEnergyGraph.good B A (MixedEnergyGraph.threshold B L)).image MixedEnergyGraph.diff).card
      ≤64*(maxPoolLoss Lmax m)^4*U*cap := by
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
  have ht : 0<MixedEnergyGraph.threshold B L := by simp [MixedEnergyGraph.threshold]
  have hsub := MixedEnergyGraph.graph_restricted B A ht
  calc
    _ ≤ (PopularityScale.pool B (2*L)).card := card_le_card hsub
    _ ≤ 64*(PopularityScale.loss (2*L) i)^4*U*cap := hi'
    _ ≤ _ := by gcongr; exact hQ i hi

/-- The source rank-local bound converts to its integer counting form
with no rounding loss greater than one copy of the basic scale. -/
theorem cap_round {n ε : ℝ} (hn : 1≤n) (he : 0≤ε) :
    (sourceCap n ε:ℝ)≤17*n^(1+2*ε) := by
  have hscale : 1≤n^(1+2*ε) := Real.one_le_rpow hn (by linarith)
  have h := Nat.ceil_lt_add_one (show 0≤16*n^(1+2*ε) by positivity)
  unfold sourceCap
  linarith

theorem sparse_round (Delta : Finset G) {n ε : ℝ} {U : ℕ}
    (hU : 2*(U:ℝ)≤n)
    (hsparse : ∀ W : Submodule F G, 2*(finrank F W:ℝ)≤n →
      (((Delta.filter (·∈W)).card):ℝ)≤16*(finrank F W:ℝ)*n^(1+2*ε)) :
    ∀ W : Submodule F G, finrank F W≤U →
      (Delta.filter (·∈W)).card≤sourceCap n ε*finrank F W := by
  intro W hW
  have hWr : (finrank F W:ℝ)≤U := by exact_mod_cast hW
  have hs := hsparse W (by linarith)
  have hc : 16*n^(1+2*ε)≤(sourceCap n ε:ℝ) := Nat.le_ceil _
  exact_mod_cast (calc
    (((Delta.filter (·∈W)).card):ℝ)≤16*(finrank F W:ℝ)*n^(1+2*ε) := hs
    _ = (16*n^(1+2*ε))*(finrank F W:ℝ) := by ring
    _ ≤ (sourceCap n ε:ℝ)*(finrank F W:ℝ) := by gcongr)

/-- Normalize by the actual anchor count, using the recovered lower
height rather than treating the original block and anchor set as equal. -/
def relativeLoss (Q U : ℕ) (n ε Z : ℝ) : ℝ :=
  (1088*524288)* (Q:ℝ)^4*(U:ℝ)*Z^29*n^(5*ε)

theorem relative_bound {n ε Z : ℝ} {Q U a d : ℕ}
    (hn : 1≤n) (he : 0≤ε) (hZ : 1≤Z)
    (hFloor : n≤524288*Z^29*n^(3*ε)*(a:ℝ))
    (hPool : d≤64*Q^4*U*sourceCap n ε) :
    (d:ℝ)≤relativeLoss Q U n ε Z*(a:ℝ) := by
  have hnp : 0<n := by linarith
  have hcap := cap_round hn he
  have hpow : n^(1+2*ε)=n*n^(2*ε) := by rw [Real.rpow_add hnp]; simp
  have hpow' : n^(3*ε)*n^(2*ε)=n^(5*ε) := by rw [←Real.rpow_add hnp]; congr 1; ring
  calc
    (d:ℝ)≤64*(Q:ℝ)^4*(U:ℝ)*(sourceCap n ε:ℝ) := by exact_mod_cast hPool
    _ ≤64*(Q:ℝ)^4*(U:ℝ)*(17*n^(1+2*ε)) := by gcongr
    _ =1088*(Q:ℝ)^4*(U:ℝ)*n^(2*ε)*n := by rw [hpow]; ring
    _ ≤1088*(Q:ℝ)^4*(U:ℝ)*n^(2*ε)*(524288*Z^29*n^(3*ε)*(a:ℝ)) := by gcongr
    _ = relativeLoss Q U n ε Z*(a:ℝ) := by unfold relativeLoss; rw [←hpow']; ring

/-- Once the label budget is controlled, the already extracted K
inherits the normalized difference bound, with no reselection. -/
theorem normalize_difference {a d k l z : ℕ} {W : ℝ}
    (ha : 0<a) (hW : 0≤W) (hlabel : (d:ℝ)≤W*(a:ℝ))
    (hsize : a≤16*l*k)
    (hpath : a^3*z≤16384*(2*l)^5*d^4) :
    (z:ℝ)≤131072*(2*(l:ℝ))^6*W^4*(k:ℝ) := by
  have ha' : 0<(a:ℝ) := by exact_mod_cast ha
  have hp : (a:ℝ)^3*(z:ℝ)≤16384*(2*(l:ℝ))^5*(d:ℝ)^4 := by exact_mod_cast hpath
  have hsize' : (a:ℝ)≤16*(l:ℝ)*(k:ℝ) := by exact_mod_cast hsize
  apply le_of_mul_le_mul_left _ (by positivity : 0<(a:ℝ)^3)
  calc
    _ ≤ 16384*(2*(l:ℝ))^5*(d:ℝ)^4 := hp
    _ ≤ 16384*(2*(l:ℝ))^5*(W*(a:ℝ))^4 := by gcongr
    _ = (a:ℝ)^3*(16384*(2*(l:ℝ))^5*W^4*(a:ℝ)) := by ring
    _ ≤ (a:ℝ)^3*(16384*(2*(l:ℝ))^5*W^4*(16*(l:ℝ)*(k:ℝ))) := by gcongr
    _ = _ := by ring


variable [Fintype G]

theorem source_ranked_column_cover {Delta P : Finset G} {T : ℕ} {n ε C U : ℝ}
    (hT : 128≤T) (hn : 1≤n) (he : 0<ε) (hC : 0≤C) (hU : 0≤U)
    (hp : 0<P.card) (hP : (P.card:ℝ)≤16*n^(3+3*ε))
    (hPlo : n^3≤5*(P.card:ℝ))
    (hsmall : ε*(324+18*(charge T:ℝ))≤1/4)
    (hN : diagonalThreshold T ε C U≤n)
    (hNheight : heightThreshold T ε C U≤n)
    (h4 : (E4 P:ℝ)≤U*n^(7+12*ε))
    (h8 : (E8 P:ℝ)≤C*n^(15+30*ε))
    (hPD : P⊆Delta)
    {g steps Nrank : ℕ}
    (hg : 0<g) (hsteps : 0<steps)
    (hgrowth : P.card^2≤g^steps)
    (hbudget : rankBudget P ⌈(1024*(16385:ℝ)^2)^2*(lossZ T n ε C U)^100⌉₊ g steps≤Nrank)
    (hrank : 2*(Nrank:ℝ)≤n)
    (hsparse : ∀ W : Submodule F G, 2*(finrank F W:ℝ)≤n →
      (((Delta.filter (·∈W)).card):ℝ)≤16*(finrank F W:ℝ)*n^(1+2*ε))
    {us : List (TrimmedPiece P T n ε C U)} {Rend : Finset G}
    (trace : TrimTrace P T n ε C U P us Rend) :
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
  obtain ⟨j,hj,l,hl,k,hk,b,hb,hR,hL,hLmax,hZ,hJZ,hFfloor,hK,hbFloor,hvs,hpair,hcount,hlabelBudget,hlocalFloor,hlocal⟩ :=
    source_column_cover hT hn he hC hU hp hP hPlo hsmall hN hNheight h4 h8 trace
  refine ⟨j,hj,l,hl,k,hk,b,hb,hR,hL,hLmax,hZ,hJZ,hFfloor,hK,hbFloor,hvs,hpair,hcount,hlabelBudget,hlocalFloor,?_⟩
  intro B hB
  obtain ⟨d,a,Y,v,T',K',X,D,hAB,hBP,hs,ha,hlo,hhi,hy,hE,hden,hgraph,hpop,hpool,
    hv,hTA,hKdef,hKcard,hTed,hKlabel,hKpop,hkeep,hdiffExact,hdiff,hX,hD,hcover,hmass,hcent,hoff⟩ :=
      hlocal B hB
  let ws := trimHeightGroup us j
  let W := trimEdgeUnion ws
  let H := offEdges (selectedEdges W l)
  let Z := lossZ T n ε C U
  let L := graphLoss (trimRatio (2^l) (2^k)) (bucketCount P) Z
  let Q := maxPoolLoss ⌈(1024*(16385:ℝ)^2)^2*Z^100⌉₊ steps
  let A := graphAnchor B (localGraph H B) d
  have hBne : B.Nonempty := ⟨a,hAB ha⟩
  have hcap := sparse_round (F := F) Delta hrank hsparse
  have hbound := initial_bound (F := F) Delta P B A hBne hBP hPD hL hLmax hg hsteps hgrowth
    hbudget (le_refl Nrank) hcap
  have hfloor : n≤524288*Z^29*n^(3*ε)*(A.card:ℝ) := by
    have hlo' : (2:ℝ)^b≤(A.card:ℝ) := by exact_mod_cast hlo
    exact hbFloor.trans (by gcongr)
  have hrel := relative_bound hn he.le hZ hfloor hbound
  have hAp : 0<A.card := card_pos.mpr ⟨a,ha⟩
  have hW : 0≤relativeLoss Q Nrank n ε Z := by
    have hZ' : 0≤Z := by linarith
    unfold relativeLoss
    positivity
  have hdiffNorm := normalize_difference hAp hW hrel hkeep hdiffExact
  exact ⟨d,a,Y,v,T',K',X,D,hAB,hBP,hs,ha,hlo,hhi,hy,hE,hden,hgraph,hpop,hpool,
    hv,hTA,hKdef,hKcard,hTed,hKlabel,hKpop,hkeep,hdiffExact,hdiff,hbound,hrel,hdiffNorm,
    hX,hD,hcover,hmass,hcent,hoff⟩

#print axioms initial_bound
#print axioms relative_bound
#print axioms normalize_difference
#print axioms source_ranked_column_cover
end SpectrumRankLocalCover

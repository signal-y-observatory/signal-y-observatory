import SpectrumSecondLevelPool
import CommonBlockHandoff

/-! Place the actual second-level pools on a common popularity threshold.
The threshold is attained by an original block; no vertex set is enlarged.
The eighth moment charges both levels back to original spectrum pairs. -/
noncomputable section
open scoped Classical BigOperators
open Finset Module MixedEnergyGraph SpectrumLocalComity SpectrumLocalOverlapTrim
open SpectrumFixedAnchor SpectrumCommonLabels SpectrumCommonMixedEnergy SpectrumFirstLevelPool
open SpectrumSecondLevelPool
namespace SpectrumCommonSecondLevel
set_option maxHeartbeats 1500000
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

/-- The actual first-level label pool is witnessed by distinct original
block anchors, not by the number of label pairs. -/
theorem first_popularity (P : Finset G) (I : Finset (Finset G))
    (H S : Finset (G × G)) (R b t : ℕ) (d : G)
    (hdis : (I : Set (Finset G)).PairwiseDisjoint id)
    (hH : H⊆P ×ˢ P)
    (ht : t≤occurrence I (fun B=>localClass P H S R b B) d) :
    t*2^b≤rep P d := by
  let Is := I.filter fun B=>d∈touched (localClass P H S R b B)
  let F := fun B=>graphAnchor P H d ∩ B
  have hIs : t≤Is.card := ht
  have hlo : ∀ B∈Is,2^b≤(F B).card := by
    intro B hB
    have htouch := (mem_filter.mp hB).2
    rcases mem_union.mp htouch with hfst|hsnd
    · obtain ⟨q,hq,hr⟩ := mem_image.mp hfst
      have h := (local_class_bounds P H S R b B q hq).2.1
      change 2^b≤(graphAnchor P H d∩B).card
      rw [←hr]
      exact h.trans (card_le_card (by
        intro a ha
        obtain ⟨hcom,hb⟩ := mem_inter.mp ha
        exact mem_inter.mpr ⟨(mem_inter.mp hcom).1,hb⟩))
    · obtain ⟨q,hq,hr⟩ := mem_image.mp hsnd
      have h := (local_class_bounds P H S R b B q hq).2.1
      change 2^b≤(graphAnchor P H d∩B).card
      rw [←hr]
      exact h.trans (card_le_card (by
        intro a ha
        obtain ⟨hcom,hb⟩ := mem_inter.mp ha
        exact mem_inter.mpr ⟨(mem_inter.mp hcom).2,hb⟩))
  have hd : (Is : Set (Finset G)).PairwiseDisjoint F := by
    intro B hB C hC hne
    change Disjoint (F B) (F C)
    rw [Finset.disjoint_left]
    intro a ha hc
    exact (Finset.disjoint_left.mp (hdis (mem_filter.mp hB).1 (mem_filter.mp hC).1 hne))
      (mem_inter.mp ha).2 (mem_inter.mp hc).2
  have hsub : Is.biUnion F⊆representations P d := by
    intro a ha
    obtain ⟨B,hB,hF⟩ := mem_biUnion.mp ha
    obtain ⟨hA,_⟩ := mem_inter.mp hF
    obtain ⟨haP,hEdge⟩ := mem_filter.mp hA
    exact mem_filter.mpr ⟨haP,(mem_product.mp (hH hEdge)).2⟩
  calc
    _ ≤ Is.card*2^b := Nat.mul_le_mul_right _ hIs
    _ = ∑ _B∈Is,2^b := by simp
    _ ≤ ∑ B∈Is,(F B).card := sum_le_sum hlo
    _ = (Is.biUnion F).card := (card_biUnion hd).symm
    _ ≤ _ := card_le_card hsub

theorem list_disjoint (bs : List (Finset G))
    (h : bs.Pairwise fun B C=>Disjoint B C) :
    (bs.toFinset : Set (Finset G)).PairwiseDisjoint id := by
  intro B hB C hC hne
  have hb : B∈bs := List.mem_toFinset.mp hB
  have hc : C∈bs := List.mem_toFinset.mp hC
  induction bs with
  | nil => simp at hb
  | cons A as ih =>
    obtain ⟨hhead,htail⟩ := List.pairwise_cons.mp h
    rcases List.mem_cons.mp hb with rfl|hb'
    · rcases List.mem_cons.mp hc with rfl|hc'
      · exact (hne rfl).elim
      · exact hhead C hc'
    · rcases List.mem_cons.mp hc with rfl|hc'
      · exact (hhead B hb').symm
      · exact ih htail (List.mem_toFinset.mpr hb') (List.mem_toFinset.mpr hc') hb' hc'

def secondAt (B C D K : Finset G) (H Q : Finset (G × G))
    (R b s bins : ℕ) (Z : ℝ) (d : G) (u : ℕ) : Prop :=
  let Y := fun a=>atAnchor B (localGraph H B) (localRow Q d) a
  ∃ p E : ℕ, 0<p ∧ 0<E ∧
    (s:ℝ)≤4096*(R:ℝ)*Z^2*(bins:ℝ)^2*(p:ℝ) ∧
    p^3*(2^b)^2≤16*R^2*s^2*E ∧
    (∀ a∈C,p≤(Y a).card ∧ E≤energy (Y a) K) ∧
    let l := deletion p E K.card
    ∃ J⊆C, ∃ pieces : G → Finset G,
      J.Nonempty ∧ (∀ a∈J,pieces a⊆Y a ∧ (Y a\pieces a).card≤l ∧
        ∀ e∈pieces a,a-e∈B) ∧
      (J : Set G).PairwiseDisjoint pieces ∧ J.biUnion pieces⊆D ∧
      C.card*(l+1)≤J.card*s*(2*R*2^b) ∧
      let mass := ∑ a∈J,energy (pieces a) K
      let K2 := SecondLevelBlockTransfer.second D K u
      u=mass/(2*K.card^2)+1 ∧ 0<mass ∧ J.card*E≤2*mass ∧
      C.card*(l+1)*E≤2*mass*(s*(2*R*2^b)) ∧
      0<u ∧ 2*(K.card^2*(u-1))≤mass ∧
      mass≤2*(∑ q∈good D K u,∑ a∈J,rep (pieces a) (MixedEnergyGraph.diff q)) ∧
      K2⊆popular D u ∧
      mass^2≤(2*J.card*K.card)^2*(s*energy B K2) ∧
      E^2≤16*K.card^2*s*energy B K2 ∧
      K2.Nonempty ∧ 0<K.card ∧
      E≤4*K.card*SecondLevelExtraction.incidence B K2 ∧
      E≤4*K.card*s*K2.card ∧
      C.card*(l+1)*E≤4*K.card^2*u*(s*(2*R*2^b))

/-- Expose the actual chosen threshold and incidence certificate,
without recomputing the disjoint row selection. -/
theorem expose (B C D K : Finset G) (H Q : Finset (G × G))
    (R b s bins : ℕ) (Z : ℝ) (d : G)
    (hs : B.card=s) (h : secondWitness B C D K H Q R b s bins Z d) :
    ∃ u,0<u ∧ secondAt B C D K H Q R b s bins Z d u := by
  obtain ⟨p,E,hp,hE,hpScale,hEScale,hfloor,J,hJC,pieces,hJ,hP,hd,hU,hcount,
    hm,hlocal,hbound,ht,htbound,hkeep,hK2,htransfer,hNorm⟩ := h
  let mass := ∑ a∈J,energy (pieces a) K
  let u := mass/(2*K.card^2)+1
  let K2 := SecondLevelBlockTransfer.second D K u
  have hKpos : 0<K.card := by
    by_contra! hzero
    have hz : K.card=0 := by omega
    rw [hz,zero_pow (by decide : 2≠0),mul_zero,zero_mul,zero_mul] at hNorm
    exact (not_le_of_gt (Nat.pow_pos hE)) hNorm
  have hK2ne : K2.Nonempty := by
    by_contra! hzero
    have hz : K2=∅ := hzero
    have hzeroE : energy B K2=0 := by simp [hz,energy,tuples]
    change E^2≤16*K.card^2*s*energy B K2 at hNorm
    rw [hzeroE,mul_zero] at hNorm
    exact (not_le_of_gt (Nat.pow_pos hE)) hNorm
  have hPsub : ∀ a∈J,pieces a⊆D := by
    intro a ha e he
    exact hU (mem_biUnion.mpr ⟨a,ha,he⟩)
  have hPrel : ∀ a∈J,∀ e∈pieces a,a-e∈B := fun a ha=>(hP a ha).2.2
  have hinc := SecondLevelBlockTransfer.transfer_incidence J B D K pieces hPsub hd hPrel u
  change mass≤J.card*K.card*SecondLevelExtraction.incidence B K2+K.card^2*(u-1) at hinc
  have hinc' : mass≤2*(J.card*K.card*SecondLevelExtraction.incidence B K2) := by
    change 2*(K.card^2*(u-1))≤mass at htbound
    omega
  have hEinc : E≤4*K.card*SecondLevelExtraction.incidence B K2 := by
    apply Nat.le_of_mul_le_mul_left (c:=J.card) _ (card_pos.mpr hJ)
    calc
      _ ≤2*mass := hlocal
      _ ≤2*(2*(J.card*K.card*SecondLevelExtraction.incidence B K2)) := Nat.mul_le_mul_left _ hinc'
      _ = _ := by ring
  have hincupper : SecondLevelExtraction.incidence B K2≤K2.card*s := calc
    _ ≤ ∑ _q∈K2,B.card := sum_le_sum fun q _=>rep_le B q
    _ = _ := by simp [hs]
  have hEsize : E≤4*K.card*s*K2.card := by
    calc
      _ ≤4*K.card*SecondLevelExtraction.incidence B K2 := hEinc
      _ ≤4*K.card*(K2.card*s) := Nat.mul_le_mul_left _ hincupper
      _ = _ := by ring
  have hdivpos : 0<2*K.card^2 := Nat.mul_pos (by decide) (Nat.pow_pos hKpos)
  have hmassUpper : mass≤2*K.card^2*u := by
    have hm' := Nat.mod_add_div mass (2*K.card^2)
    have hl := Nat.mod_lt mass hdivpos
    unfold u
    rw [Nat.mul_add,Nat.mul_one]
    omega
  have hthreshold : C.card*(deletion p E K.card+1)*E≤4*K.card^2*u*(s*(2*R*2^b)) := calc
    _ ≤2*mass*(s*(2*R*2^b)) := hbound
    _ ≤2*(2*K.card^2*u)*(s*(2*R*2^b)) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hmassUpper)
    _ = _ := by ring
  exact ⟨u,ht,p,E,hp,hE,hpScale,hEScale,hfloor,J,hJC,pieces,hJ,hP,hd,hU,hcount,
    rfl,hm,hlocal,hbound,ht,htbound,hkeep,hK2,htransfer,hNorm,hK2ne,hKpos,hEinc,hEsize,hthreshold⟩

section Family
variable {I : Type*} [DecidableEq I]

/-- A common threshold is an attained minimum of actual thresholds;
it is not a guessed exponent or an enlarged local vertex set. -/
theorem common_min (J : Finset I) (hJ : J.Nonempty) (W : I → ℕ → Prop)
    (hW : ∀ j∈J,∃ u,0<u ∧ W j u) :
    ∃ u,0<u ∧ ∃ uB : I → ℕ,
      (∃ j∈J,uB j=u) ∧ ∀ j∈J,u≤uB j ∧ W j (uB j) := by
  classical
  have hall : ∀ j : I,∃ u,j∈J → 0<u ∧ W j u := by
    intro j
    by_cases hj : j∈J
    · obtain ⟨u,hu⟩ := hW j hj
      exact ⟨u,fun _=>hu⟩
    · exact ⟨1,fun h=>(hj h).elim⟩
  choose uB hB using hall
  obtain ⟨j,hj,hmin⟩ := exists_min_image J uB hJ
  exact ⟨uB j,(hB j hj).1,uB,⟨j,hj,rfl⟩,fun i hi=>⟨hmin i hi,(hB i hi).2⟩⟩

end Family

/-- Charge the whole common second-level universe to eight original
spectrum occurrences at the actual thresholds. -/
theorem universe_bound (P D : Finset G) {m u : ℕ}
    (hD : ∀ d∈D,m≤rep P d) :
    (popular D u).card*u^2*m^4≤(SpectrumFourierMoment.collisions P 4).card := by
  rw [SpectrumOverlapBand.sum_energy_match,←PopularDifferenceEnergy.energy8_eq_sum]
  apply PopularDifferenceEnergy.two_level_bound P D (popular D u)
  · intro d hd
    rw [←CommonBlockHandoff.rep_eq_fiber]
    exact hD d hd
  · intro d hd
    rw [←CommonBlockHandoff.rep_eq_fiber]
    exact (mem_filter.mp hd).2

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


def blockAt (P B D : Finset G) (H Q : Finset (G × G))
    (R b s L bins steps : ℕ) (M n θ Z : ℝ) (u : ℕ) : Prop :=
  B⊆P ∧ B.card=s ∧
         (((popular B (threshold B (64*L))).card):ℝ)≤
           1088*(poolConstant (2*M) steps)^4*n^(1+24*θ) ∧
         ∃ d∈Q.image Prod.fst, ∃ C : Finset G,
         let A := graphAnchor B (localGraph H B) d
         C⊆A ∧ A⊆B ∧ 2^b≤A.card ∧ A.card≤2*R*2^b ∧ 2^b≤2*C.card ∧
         (∀ a∈C, ∃ Y : Finset G,
           Y=atAnchor B (localGraph H B) (localRow Q d) a ∧ Y⊆D ∧
           (s:ℝ)≤4096*(R:ℝ)*Z^2*(bins:ℝ)^2*(Y.card:ℝ) ∧
           (Y.card*2^b)^2≤s*MixedEnergyGraph.energy Y A ∧
           (Y.card*2^b)^2≤s*MixedEnergyGraph.energy D A ∧
           (Y.card*2^b)^2≤s*MixedEnergyGraph.energy B A ∧
           (MixedEnergyGraph.energy Y A)^2≤
             4*A.card^2*Y.card*MixedEnergyGraph.energy Y (popular B (threshold B (64*L))) ∧
           Y.card^3*(2^b)^2≤16*R^2*s^2*
             MixedEnergyGraph.energy Y (popular B (threshold B (64*L))) ∧
           ∀ e∈Y,(d,e)∈Q ∧ a-e∈B ∧ (a,a-e)∈H) ∧
         secondAt B C D (popular B (threshold B (64*L))) H Q R b s bins Z d u

section Source
variable {G 𝔽 : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
  [Field 𝔽] [Module 𝔽 G] [Module.Finite 𝔽 G]

theorem source_common_second_level {Delta P : Finset G} {T : ℕ} {n ε C U : ℝ}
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
       (∀ d∈D,t*2^b≤rep P d) ∧
       ∃ u,0<u ∧ (popular D u).card*u^2*(t*2^b)^4≤E8 P ∧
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
    source_second_level_pool (𝔽:=𝔽) hT hn he hC hU hp hP hPlo hsmall hN hNheight h4 h8 hPD
      hsteps hθ hθmax he6 heθ hmθ hδ hδθ hNrank hNnew hNspan hsparse trace
  refine ⟨hNs,hNsRank,hNr,hNrRank,hW,j,hj,l,hl,k,hk,b,hb,hR,hL,hLmax,hZ,hJZ,hFfloor,hK,hbFloor,hvs,hpair,hcount,hlabel,hclass,hcommon,?_,hlocal⟩
  let ws := trimHeightGroup us j
  let W := trimEdgeUnion ws
  let H := offEdges (selectedEdges W l)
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
  obtain ⟨hI,hD,hDV,ht,hocc,hMass,hfloor⟩ := hcommon
  have hHW : H⊆W := (filter_subset _ _).trans (filter_subset _ _)
  have hHP : H⊆P ×ˢ P := by
    intro q hq
    obtain ⟨u,hu,hqu⟩ := (union_mem ws q).mp (hHW hq)
    have hu' : u∈us := (List.mem_filter.mp hu).1
    obtain ⟨ha,hb⟩ := mem_product.mp (u.edge_endpoints hqu)
    have hsub := trim_trace_members trace u hu'
    exact mem_product.mpr ⟨hsub ha,hsub hb⟩
  have hfirst : ∀ d∈D,t*2^b≤rep P d := fun d hd=>
    first_popularity P I H S R b t d (list_disjoint vs hpair) hHP (hocc d hd)
  obtain ⟨hJ,hJI,hJM,hJcount,hdata⟩ := hheavy
  have hall : ∀ B∈J,∃ u,0<u ∧ blockAt P B D H (Q' B) R b s L (bucketCount P) steps M n θ Z u := by
    intro B hB
    obtain ⟨hBP,hs,hPool,d,hd,C',hCA,hAB,hAlo,hAhi,hC',hY,hw⟩ := hdata B hB
    obtain ⟨u,hu,hAt⟩ := expose B C' D _ H (Q' B) R b s (bucketCount P) Z d hs hw
    exact ⟨u,hu,hBP,hs,hPool,d,hd,C',hCA,hAB,hAlo,hAhi,hC',hY,hAt⟩
  obtain ⟨u,hu,uB,huB,hallB⟩ := common_min J hJ _ hall
  refine ⟨hJ,hJI,hJM,hJcount,hfirst,u,hu,universe_bound P D (u:=u) hfirst,uB,huB,?_⟩
  intro B hB
  obtain ⟨hle,hAt⟩ := hallB B hB
  refine ⟨hle,?_,hAt⟩
  intro q hq
  have hh := MixedEnergyGraph.graph_restricted D (popular B (threshold B (64*L))) (by
    have hh := hu.trans_le hle
    exact hh) hq
  exact mem_filter.mpr ⟨(mem_filter.mp hh).1,hle.trans (mem_filter.mp hh).2⟩

#print axioms source_common_second_level
end Source

#print axioms first_popularity
#print axioms list_disjoint
#print axioms expose
#print axioms common_min
#print axioms universe_bound
end SpectrumCommonSecondLevel

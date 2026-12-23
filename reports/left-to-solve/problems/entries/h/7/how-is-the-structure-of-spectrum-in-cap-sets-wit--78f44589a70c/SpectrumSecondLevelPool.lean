import SpectrumFirstLevelPool
import SecondLevelBlockTransfer

/-! Select almost-disjoint rows of the original graph. Incidence is
bounded by the selected graph fibers, not by all representations in B.
Transfer retained energy to genuine second-level differences. -/
noncomputable section
open scoped Classical BigOperators
open Finset Module MixedEnergyGraph SpectrumLocalComity SpectrumLocalOverlapTrim
open SpectrumFixedAnchor SpectrumCommonLabels SpectrumCommonMixedEnergy SpectrumFirstLevelPool
namespace SpectrumSecondLevelPool
set_option maxHeartbeats 1500000

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- Count the actual original graph witnesses. No bound on the number
of representations outside the graph is needed. -/
theorem graph_incidence_cap [Fintype G] (P B C : Finset G)
    (H S : Finset (G × G)) (R b : ℕ) (d : G) (Y : G → Finset G)
    (hBP : B⊆P) (hCB : C⊆B)
    (hend : ∀ a∈C, ∀ e∈Y a,(d,e)∈localClass P H S R b B ∧ (a,a-e)∈H) :
    ∀ e : G,(C.filter fun a=>e∈Y a).card≤2*R*2^b := by
  intro e
  by_cases he : (C.filter fun a=>e∈Y a).Nonempty
  · obtain ⟨a,ha⟩ := he
    have hc := local_class_bounds P H S R b B (d,e)
      (hend a (mem_filter.mp ha).1 e (mem_filter.mp ha).2).1
    have hsub : C.filter (fun a=>e∈Y a)⊆graphAnchor P H e∩B := by
      intro x hx
      obtain ⟨hxC,hxe⟩ := mem_filter.mp hx
      exact mem_inter.mpr ⟨mem_filter.mpr ⟨hBP (hCB hxC),(hend x hxC e hxe).2⟩,hCB hxC⟩
    calc
      _ ≤ anchorSize P H B e := card_le_card hsub
      _ ≤ R*commonSize P H B (d,e) := hc.2.2.2.2
      _ ≤ 2*R*2^b := by
        have h := Nat.mul_le_mul_left R hc.2.2.1.le
        simpa [pow_succ,mul_assoc,mul_comm,mul_left_comm] using h
  · simp [Finset.not_nonempty_iff_eq_empty.mp he]

/-- Every row embeds into the very same source block by reflection. -/
theorem row_card_bound (B Y : Finset G) (a : G)
    (hrel : ∀ e∈Y,a-e∈B) : Y.card≤B.card := by
  have hsub : Y.image (fun e=>a-e)⊆B := by
    intro x hx
    obtain ⟨e,he,rfl⟩ := mem_image.mp hx
    exact hrel e he
  have hc : (Y.image (fun e=>a-e)).card=Y.card :=
    card_image_of_injective _ (fun _ _ h=>sub_right_inj.mp h)
  rw [←hc]
  exact card_le_card hsub

def deletion (p E k : ℕ) : ℕ := min ((p-1)/2) (E/(4*k^2))

theorem deletion_budget {p E k : ℕ} (hp : 0<p) :
    2*deletion p E k<p ∧ 2*(2*deletion p E k*k^2)≤E := by
  have h1 := Nat.mul_le_mul_left 2 (min_le_left ((p-1)/2) (E/(4*k^2)))
  have h2 := Nat.mul_le_mul_left (4*k^2) (min_le_right ((p-1)/2) (E/(4*k^2)))
  have hd1 := Nat.div_mul_le_self (p-1) 2
  have hd2 := Nat.div_mul_le_self E (4*k^2)
  unfold deletion
  constructor
  · omega
  · calc
      _ = (4*k^2)*min ((p-1)/2) (E/(4*k^2)) := by ring
      _ ≤ (4*k^2)*(E/(4*k^2)) := h2
      _ ≤ E := by simpa [mul_comm] using hd2

/-- The selected family has an exact retained-energy floor; choose
its second-level threshold from that same mass. -/
theorem select_and_transfer (C B D K : Finset G) (Y : G → Finset G)
    {p E u s : ℕ} (hC : C.Nonempty) (hp : 0<p) (hE : 0<E)
    (hs : B.card=s) (hsub : ∀ a∈C,Y a⊆D)
    (hrel : ∀ a∈C,∀ e∈Y a,a-e∈B)
    (hsize : ∀ a∈C,p≤(Y a).card)
    (henergy : ∀ a∈C,E≤energy (Y a) K)
    (hcap : ∀ e∈D,(C.filter fun a=>e∈Y a).card≤u) :
    let l := deletion p E K.card
    ∃ J⊆C, ∃ pieces : G → Finset G,
      J.Nonempty ∧
      (∀ a∈J,pieces a⊆Y a ∧ (Y a\pieces a).card≤l ∧
        ∀ e∈pieces a,a-e∈B) ∧
      (J : Set G).PairwiseDisjoint pieces ∧ J.biUnion pieces⊆D ∧
      C.card*(l+1)≤J.card*s*u ∧
      let mass := ∑ a∈J,energy (pieces a) K
      let t := mass/(2*K.card^2)+1
      let K2 := SecondLevelBlockTransfer.second D K t
      0<mass ∧ J.card*E≤2*mass ∧
      C.card*(l+1)*E≤2*mass*(s*u) ∧
      0<t ∧ 2*(K.card^2*(t-1))≤mass ∧
      mass≤2*(∑ q∈good D K t,∑ a∈J,rep (pieces a) (MixedEnergyGraph.diff q)) ∧
      K2⊆popular D t ∧
      mass^2≤(2*J.card*K.card)^2*(s*energy B K2) ∧
      E^2≤16*K.card^2*s*energy B K2 := by
  let l := deletion p E K.card
  obtain ⟨hlp,hlE⟩ := deletion_budget (k:=K.card) (E:=E) hp
  have hlarge : ∀ a∈C,2*l<(Y a).card := fun a ha=>hlp.trans_le (hsize a ha)
  obtain ⟨J,hJC,pieces,hpieces,hd,hU,hlargeU⟩ :=
    NearDisjointSource.maximal_selection C D Y (l:=l) hsub hlarge
  have hmass := NearDisjointSource.incidence_budget C (J.biUnion pieces) Y hlargeU
    (fun e he=>hcap e (hU he))
  have hupper : (J.biUnion pieces).card≤J.card*s :=
    card_biUnion_le_card_mul _ _ _ fun a ha=>
      (card_le_card (hpieces a ha).1).trans (by rw [←hs]; exact row_card_bound B (Y a) a (hrel a (hJC ha)))
  have hcount := hmass.trans (Nat.mul_le_mul_right u hupper)
  have hJ : J.Nonempty := by
    apply card_pos.mp
    by_contra! hz
    have hzero : J.card=0 := by omega
    rw [hzero,zero_mul,zero_mul] at hcount
    exact (not_le_of_gt (Nat.mul_pos (card_pos.mpr hC) (Nat.succ_pos l))) hcount
  let mass := ∑ a∈J,energy (pieces a) K
  let t := mass/(2*K.card^2)+1
  let K2 := SecondLevelBlockTransfer.second D K t
  have hlocal : J.card*E≤2*mass :=
    SecondLevelBlockTransfer.selected_local_energy J K Y pieces hpieces
      (fun a ha=>henergy a (hJC ha)) hlE
  have hm : 0<mass := by
    have hh := Nat.mul_pos (card_pos.mpr hJ) hE
    omega
  have hbound : C.card*(l+1)*E≤2*mass*(s*u) := calc
    _ ≤ (J.card*s*u)*E := Nat.mul_le_mul_right _ hcount
    _ = (J.card*E)*(s*u) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ hlocal
  have ht : 0<t := Nat.succ_pos _
  have htbound : 2*(K.card^2*(t-1))≤mass := by
    unfold t
    rw [Nat.add_sub_cancel]
    calc
      _ = (mass/(2*K.card^2))*(2*K.card^2) := by ring
      _ ≤ _ := Nat.div_mul_le_self _ _
  have hPsub : ∀ a∈J,pieces a⊆D := fun a ha=>(hpieces a ha).1.trans (hsub a (hJC ha))
  have hPrel : ∀ a∈J,∀ e∈pieces a,a-e∈B :=
    fun a ha e he=>hrel a (hJC ha) e ((hpieces a ha).1 he)
  have hrecovered := SecondLevelBlockTransfer.local_energy_split J D K pieces hPsub hd t
  have hkeep : mass≤2*(∑ q∈good D K t,∑ a∈J,rep (pieces a) (MixedEnergyGraph.diff q)) := by
    change mass≤_+K.card^2*(t-1) at hrecovered
    omega
  obtain ⟨htransfer,hK2⟩ := SecondLevelBlockTransfer.transfer_energy J B D K pieces hPsub hd hPrel ht htbound
  rw [hs] at htransfer
  have hnorm : E^2≤16*K.card^2*s*energy B K2 := by
    apply Nat.le_of_mul_le_mul_left (c:=J.card^2) _ (Nat.pow_pos (card_pos.mpr hJ))
    calc
      _ = (J.card*E)^2 := by ring
      _ ≤ (2*mass)^2 := Nat.pow_le_pow_left hlocal _
      _ =4*mass^2 := by ring
      _ ≤4*((2*J.card*K.card)^2*(s*energy B K2)) := Nat.mul_le_mul_left _ htransfer
      _ = _ := by ring
  exact ⟨J,hJC,pieces,hJ,fun a ha=>⟨(hpieces a ha).1,(hpieces a ha).2,hPrel a ha⟩,hd,hU,hcount,
    hm,hlocal,hbound,ht,htbound,hkeep,hK2,htransfer,hnorm⟩

def secondWitness [Fintype G] (B C D K : Finset G) (H Q : Finset (G × G))
    (R b s bins : ℕ) (Z : ℝ) (d : G) : Prop :=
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
        let t := mass/(2*K.card^2)+1
        let K2 := SecondLevelBlockTransfer.second D K t
        0<mass ∧ J.card*E≤2*mass ∧
        C.card*(l+1)*E≤2*mass*(s*(2*R*2^b)) ∧
        0<t ∧ 2*(K.card^2*(t-1))≤mass ∧
        mass≤2*(∑ q∈good D K t,∑ a∈J,rep (pieces a) (MixedEnergyGraph.diff q)) ∧
        K2⊆popular D t ∧
        mass^2≤(2*J.card*K.card)^2*(s*energy B K2) ∧
        E^2≤16*K.card^2*s*energy B K2

/-- Use the minimum of the actual retained row sizes and energies.
These are attained on original anchors, not guessed scale inputs. -/
theorem local_second_level [Fintype G] (P B C D K : Finset G)
    (H S Q : Finset (G × G)) (R b s bins : ℕ) (Z : ℝ) (d : G)
    (hs : B.card=s) (hsp : 0<s) (hBP : B⊆P) (hCB : C⊆B)
    (hC : 2^b≤2*C.card) (hQ : Q⊆localClass P H S R b B)
    (hrow : ∀ a∈C, ∃ Y : Finset G,
       Y=atAnchor B (localGraph H B) (localRow Q d) a ∧ Y⊆D ∧
       (s:ℝ)≤4096*(R:ℝ)*Z^2*(bins:ℝ)^2*(Y.card:ℝ) ∧
       Y.card^3*(2^b)^2≤16*R^2*s^2*energy Y K ∧
       ∀ e∈Y,(d,e)∈Q ∧ a-e∈B ∧ (a,a-e)∈H) :
    secondWitness B C D K H Q R b s bins Z d := by
  let Y := fun a=>atAnchor B (localGraph H B) (localRow Q d) a
  have hv : 0<(2:ℕ)^b := Nat.pow_pos (by decide)
  have hCne : C.Nonempty := card_pos.mp (by omega)
  have hdata (a : G) (ha : a∈C) :
      Y a⊆D ∧ (s:ℝ)≤4096*(R:ℝ)*Z^2*(bins:ℝ)^2*((Y a).card:ℝ) ∧
      (Y a).card^3*(2^b)^2≤16*R^2*s^2*energy (Y a) K ∧
      ∀ e∈Y a,(d,e)∈Q ∧ a-e∈B ∧ (a,a-e)∈H := by
    obtain ⟨W,hw,hsub,hsize,hfloor,hend⟩ := hrow a ha
    subst W
    exact ⟨hsub,hsize,hfloor,hend⟩
  obtain ⟨a,ha,hpmin⟩ := exists_min_image C (fun a=>(Y a).card) hCne
  obtain ⟨e,he,hEmin⟩ := exists_min_image C (fun a=>energy (Y a) K) hCne
  let p := (Y a).card
  let E := energy (Y e) K
  have hpr := (hdata a ha).2.1
  have hp : 0<p := by
    by_contra! h
    have hz : (Y a).card=0 := by change p≤0 at h; omega
    rw [hz,Nat.cast_zero,mul_zero] at hpr
    exact (not_le_of_gt (by exact_mod_cast hsp : 0<(s:ℝ))) hpr
  have hpr := (hdata a ha).2.1
  have hEfloor : p^3*(2^b)^2≤16*R^2*s^2*E := by
    calc
      _ ≤ (Y e).card^3*(2^b)^2 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (hpmin e he) _)
      _ ≤ _ := (hdata e he).2.2.1
  have hE : 0<E := by
    by_contra! hz
    have hz' : E=0 := by omega
    rw [hz',mul_zero] at hEfloor
    exact (not_le_of_gt (Nat.mul_pos (Nat.pow_pos hp) (Nat.pow_pos hv))) hEfloor
  have hcap := graph_incidence_cap P B C H S R b d Y hBP hCB
    (fun a ha e he=>⟨hQ ((hdata a ha).2.2.2 e he).1,((hdata a ha).2.2.2 e he).2.2⟩)
  refine ⟨p,E,hp,hE,hpr,hEfloor,fun a ha=>⟨hpmin a ha,hEmin a ha⟩,?_⟩
  exact select_and_transfer C B D K Y hCne hp hE hs
    (fun a ha=>(hdata a ha).1)
    (fun a ha e he=>((hdata a ha).2.2.2 e he).2.1)
    hpmin hEmin (fun e _=>hcap e)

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

theorem source_second_level_pool {Delta P : Finset G} {T : ℕ} {n ε C U : ℝ}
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
         (∀ a∈C, ∃ Y : Finset G,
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
         secondWitness B C D (popular B (threshold B (64*L))) H (Q' B) R b s (bucketCount P) Z d) ∧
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
    source_first_level_pool (𝔽:=𝔽) hT hn he hC hU hp hP hPlo hsmall hN hNheight h4 h8 hPD
      hsteps hθ hθmax he6 heθ hmθ hδ hδθ hNrank hNnew hNspan hsparse trace
  refine ⟨hNs,hNsRank,hNr,hNrRank,hW,j,hj,l,hl,k,hk,b,hb,hR,hL,hLmax,hZ,hJZ,hFfloor,hK,hbFloor,hvs,hpair,hcount,hlabel,hclass,hcommon,?_,hlocal⟩
  dsimp only at hheavy ⊢
  obtain ⟨hJ,hJI,hMass,hCount,hdata⟩ := hheavy
  refine ⟨hJ,hJI,hMass,hCount,?_⟩
  intro B hB
  obtain ⟨hBP,hs,hPool,d,hd,C',hCA,hAB,hAlo,hAhi,hC',hY⟩ := hdata B hB
  have hBne : B.Nonempty := by
    apply card_pos.mp
    have h := card_le_card hAB
    have hv : 0<(2:ℕ)^b := Nat.pow_pos (by decide)
    omega
  have hsp : 0<targetSize n ε C T j := hs ▸ card_pos.mpr hBne
  refine ⟨hBP,hs,hPool,d,hd,C',hCA,hAB,hAlo,hAhi,hC',hY,?_⟩
  apply local_second_level P B C' _ _ _ _ _ _ _ _ _ _ d hs hsp hBP (hCA.trans hAB) hC'
  · exact filter_subset _ _
  · intro a ha
    obtain ⟨Y,hYeq,hYD,hYlo,hEY,hED,hEB,htrans,hfloor,hend⟩ := hY a ha
    exact ⟨Y,hYeq,hYD,hYlo,hfloor,hend⟩

#print axioms source_second_level_pool
end Source

#print axioms local_second_level
#print axioms graph_incidence_cap
#print axioms row_card_bound
#print axioms deletion_budget
#print axioms select_and_transfer
end SpectrumSecondLevelPool

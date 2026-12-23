import SpectrumLocalSpan

/-! The common label pool is a filter of the actual original graph labels.
A rare label is charged once per original block in which it occurs, and
only its actual incident local pairs can be removed. -/
noncomputable section
open scoped Classical BigOperators
open Finset Module SpectrumRankBudget SpectrumRankLocalCover SpectrumComityScale
open SpectrumLocalComity SpectrumLocalOverlapTrim SpectrumFixedAnchor
open SpectrumDifferenceFibers SpectrumCommonAnchors SpectrumOverlapBand
open SpectrumRecoveredScale SpectrumComity SpectrumHeightOrbit SpectrumOrbitBudget
open SpectrumTerminalScale SpectrumDisjointBlocks SpectrumBlockScale SpectrumCommonDisplacements
open SpectrumQuantitativeTrace SpectrumTrimmedOrbit SpectrumTrimmedFamily
open SpectrumDenseSelectedBlocks SpectrumRestrictedGraph SpectrumColumnExtraction RestrictedGraphPaths
open SpectrumLocalSpan
namespace SpectrumCommonLabels
set_option maxHeartbeats 500000

section Count
variable {G I : Type*} [DecidableEq G] [DecidableEq I]

def touched (Q : Finset (G × G)) : Finset G := Q.image Prod.fst ∪ Q.image Prod.snd

def occurrence (J : Finset I) (Q : I → Finset (G × G)) (d : G) : ℕ :=
  (J.filter fun i=>d∈touched (Q i)).card

def commonPool (J : Finset I) (Q : I → Finset (G × G)) (V : Finset G) (t : ℕ) : Finset G :=
  V.filter fun d=>t≤occurrence J Q d

def retainPairs (Q : Finset (G × G)) (D : Finset G) : Finset (G × G) :=
  Q.filter fun p=>p.1∈D ∧ p.2∈D

def pairMass (J : Finset I) (Q : I → Finset (G × G)) : ℕ :=
  ∑ i∈J,(Q i).card

/-- All removed pairs are charged to a rare endpoint. Counting by
either coordinate retains the same original ordered pairs. -/
theorem removed_bound (Q : Finset (G × G)) (V D : Finset G) (dmax : ℕ)
    (hQ : Q⊆V ×ˢ V)
    (hrow : ∀ d,(Q.filter fun p=>p.1=d).card≤dmax)
    (hcol : ∀ d,(Q.filter fun p=>p.2=d).card≤dmax) :
    Q.card≤(retainPairs Q D).card+
      2*dmax*((V\D)∩touched Q).card := by
  let R := Q.filter fun p=>p.1∉D
  let C := Q.filter fun p=>p.2∉D
  let E := (V\D)∩touched Q
  have hR : ∀ p∈R,p.1∈E := by
    intro p hp
    obtain ⟨hpQ,hpD⟩ := mem_filter.mp hp
    exact mem_inter.mpr ⟨mem_sdiff.mpr ⟨(mem_product.mp (hQ hpQ)).1,hpD⟩,
      mem_union_left _ (mem_image_of_mem _ hpQ)⟩
  have hC : ∀ p∈C,p.2∈E := by
    intro p hp
    obtain ⟨hpQ,hpD⟩ := mem_filter.mp hp
    exact mem_inter.mpr ⟨mem_sdiff.mpr ⟨(mem_product.mp (hQ hpQ)).2,hpD⟩,
      mem_union_right _ (mem_image_of_mem _ hpQ)⟩
  have hRsize : R.card≤dmax*E.card := by
    calc
      _ = ∑ d∈E,(R.filter fun p=>p.1=d).card := card_eq_sum_card_fiberwise hR
      _ ≤ ∑ d∈E,dmax := sum_le_sum fun d _=>
        (card_le_card (fun p hp=>mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hp).1).1,(mem_filter.mp hp).2⟩)).trans (hrow d)
      _ = _ := by simp [mul_comm]
  have hCsize : C.card≤dmax*E.card := by
    calc
      _ = ∑ d∈E,(C.filter fun p=>p.2=d).card := card_eq_sum_card_fiberwise hC
      _ ≤ ∑ d∈E,dmax := sum_le_sum fun d _=>
        (card_le_card (fun p hp=>mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hp).1).1,(mem_filter.mp hp).2⟩)).trans (hcol d)
      _ = _ := by simp [mul_comm]
  have hsub : Q⊆retainPairs Q D ∪ (R∪C) := by
    intro p hp
    by_cases h1 : p.1∈D
    · by_cases h2 : p.2∈D
      · exact mem_union_left _ (mem_filter.mpr ⟨hp,h1,h2⟩)
      · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hp,h2⟩))
    · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hp,h1⟩))
  calc
    _ ≤ (retainPairs Q D ∪ (R∪C)).card := card_le_card hsub
    _ ≤ (retainPairs Q D).card+(R∪C).card := card_union_le _ _
    _ ≤ (retainPairs Q D).card+(R.card+C.card) := Nat.add_le_add_left (card_union_le _ _) _
    _ ≤ (retainPairs Q D).card+(dmax*E.card+dmax*E.card) :=
      Nat.add_le_add_left (Nat.add_le_add hRsize hCsize) _
    _ = _ := by ring

theorem occurrence_sum (J : Finset I) (Q : I → Finset (G × G)) (V D : Finset G) :
    (∑ i∈J,((V\D)∩touched (Q i)).card)=∑ d∈V\D, occurrence J Q d := by
  unfold occurrence
  simp_rw [←filter_mem_eq_inter,card_filter]
  exact sum_comm

/-- Removing every rare endpoint costs at most the number of possible
rare labels times the per-block degree and the occurrence threshold. -/
theorem common_mass (J : Finset I) (Q : I → Finset (G × G)) (V : Finset G)
    (t dmax : ℕ)
    (hQ : ∀ i∈J,Q i⊆V ×ˢ V)
    (hrow : ∀ i∈J,∀ d,((Q i).filter fun p=>p.1=d).card≤dmax)
    (hcol : ∀ i∈J,∀ d,((Q i).filter fun p=>p.2=d).card≤dmax) :
    pairMass J Q≤pairMass J (fun i=>retainPairs (Q i) (commonPool J Q V t))+
      2*dmax*V.card*(t-1) := by
  let D := commonPool J Q V t
  have hrare : ∀ d∈V\D, occurrence J Q d≤t-1 := by
    intro d hd
    have hh := mem_sdiff.mp hd
    have ht : ¬ t≤occurrence J Q d := fun h=>hh.2 (mem_filter.mpr ⟨hh.1,h⟩)
    omega
  have hsum : (∑ d∈V\D,occurrence J Q d)≤V.card*(t-1) := calc
    _ ≤ ∑ _d∈V\D,(t-1) := sum_le_sum hrare
    _ = (V\D).card*(t-1) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (card_le_card sdiff_subset)
  unfold pairMass
  calc
    _ ≤ ∑ i∈J,((retainPairs (Q i) D).card+2*dmax*((V\D)∩touched (Q i)).card) :=
      sum_le_sum fun i hi=>removed_bound (Q i) V D dmax (hQ i hi) (hrow i hi) (hcol i hi)
    _ = (∑ i∈J,(retainPairs (Q i) D).card)+2*dmax*(∑ i∈J,((V\D)∩touched (Q i)).card) := by
      rw [sum_add_distrib,mul_sum]
    _ ≤ _ := by rw [occurrence_sum]; exact Nat.add_le_add_left (by simpa [mul_assoc] using Nat.mul_le_mul_left (2*dmax) hsum) _

def commonThreshold (J : Finset I) (Q : I → Finset (G × G)) (V : Finset G) (dmax : ℕ) : ℕ :=
  pairMass J Q/(4*dmax*V.card)+1

/-- The chosen threshold is positive and retains half the total pair
mass, with no per-label occurrence hypothesis added. -/
theorem choose_common (J : Finset I) (Q : I → Finset (G × G)) (V : Finset G)
    (dmax : ℕ)
    (hQ : ∀ i∈J,Q i⊆V ×ˢ V)
    (hrow : ∀ i∈J,∀ d,((Q i).filter fun p=>p.1=d).card≤dmax)
    (hcol : ∀ i∈J,∀ d,((Q i).filter fun p=>p.2=d).card≤dmax)
    (hV : V.Nonempty) (hdmax : 0<dmax) :
    let t := commonThreshold J Q V dmax
    let D := commonPool J Q V t
    0<t ∧ pairMass J Q≤4*dmax*V.card*t ∧
    pairMass J Q≤2*pairMass J (fun i=>retainPairs (Q i) D) := by
  let t := commonThreshold J Q V dmax
  let D := commonPool J Q V t
  have hpos : 0<4*dmax*V.card := by positivity
  have hround : 4*dmax*V.card*(t-1)≤pairMass J Q := by
    unfold t commonThreshold
    simp only [Nat.add_sub_cancel]
    rw [Nat.mul_comm]
    exact Nat.div_mul_le_self _ _
  have hfloor : pairMass J Q≤4*dmax*V.card*t := by
    have hm := Nat.mod_lt (pairMass J Q) hpos
    have hn := Nat.mod_add_div (pairMass J Q) (4*dmax*V.card)
    unfold t commonThreshold
    rw [Nat.mul_add,Nat.mul_one]
    omega
  have h := common_mass J Q V t dmax hQ hrow hcol
  have hround' : 4*dmax*V.card*(t-1)=2*(2*dmax*V.card*(t-1)) := by ring
  rw [hround'] at hround
  have hm : pairMass J Q≤2*pairMass J (fun i=>retainPairs (Q i) (commonPool J Q V t)) := by omega
  exact ⟨by simp [t,commonThreshold],hfloor,hm⟩

end Count

section Geometry
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- Degree bound from the old fixed-anchor averaging theorem. Every
retained label at that anchor recovers a different original endpoint. -/

theorem row_degree (B : Finset G) (K Q : Finset (G × G)) (d : G) {v R : ℕ}
    (hK : K⊆B ×ˢ B) (hv : 0<v)
    (hlo : ∀ p∈Q,v≤(graphCommon B K p.1 p.2).card)
    (hhi : ∀ p∈Q,(graphCommon B K p.1 p.2).card<2*v)
    (hsub : ∀ p∈Q,(graphAnchor B K p.1).card≤R*(graphCommon B K p.1 p.2).card) :
    (Q.filter fun p=>p.1=d).card≤2*R*B.card := by
  by_cases hd : d∈Q.image Prod.fst
  · obtain ⟨a,ha,hrow⟩ := fixed_anchor B K Q d v R hv hd hlo hhi hsub
    have hsize : (atAnchor B K (localRow Q d) a).card≤B.card := by
      apply card_le_card_of_injOn (fun e=>a-e)
      · intro e he
        have hh : a∈graphAnchor B K e := (mem_filter.mp he).2
        exact (mem_product.mp (hK (mem_filter.mp hh).2)).2
      · intro e he f hf hh
        change a-e=a-f at hh
        calc
          e=a-(a-e) := by abel
          _=a-(a-f) := by rw [hh]
          _=f := by abel
    rw [←row_mass]
    exact hrow.trans (Nat.mul_le_mul_left _ hsize)
  · have hzero : (Q.filter fun p=>p.1=d)=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      exact hd (mem_image.mpr ⟨p,(mem_filter.mp hp).1,(mem_filter.mp hp).2⟩)
    rw [hzero,card_empty]
    exact Nat.zero_le _

/-- Apply the same bound to the other endpoint by the involution
swapping ordered label pairs. -/
theorem col_degree (B : Finset G) (K Q : Finset (G × G)) (d : G) {v R : ℕ}
    (hK : K⊆B ×ˢ B) (hv : 0<v)
    (hlo : ∀ p∈Q,v≤(graphCommon B K p.1 p.2).card)
    (hhi : ∀ p∈Q,(graphCommon B K p.1 p.2).card<2*v)
    (hsub : ∀ p∈Q,(graphAnchor B K p.2).card≤R*(graphCommon B K p.1 p.2).card) :
    (Q.filter fun p=>p.2=d).card≤2*R*B.card := by
  let E := (Equiv.prodComm G G).toEmbedding
  let Q' := Q.map E
  have hsym (x y : G) : graphCommon B K x y=graphCommon B K y x := by
    unfold graphCommon
    exact inter_comm _ _
  have heq : (Q.filter fun p=>p.2=d).map E=Q'.filter (fun p=>p.1=d) := by
    ext p
    simp only [Q',mem_map,mem_filter]
    constructor
    · rintro ⟨q,⟨hq,hd⟩,rfl⟩
      exact ⟨⟨q,hq,rfl⟩,hd⟩
    · rintro ⟨⟨q,hq,rfl⟩,hd⟩
      exact ⟨q,⟨hq,hd⟩,rfl⟩
  have hh := row_degree B K Q' d hK hv
    (fun p hp=>by obtain ⟨q,hq,rfl⟩:=mem_map.mp hp; change v≤(graphCommon B K q.2 q.1).card; rw [hsym]; exact hlo q hq)
    (fun p hp=>by obtain ⟨q,hq,rfl⟩:=mem_map.mp hp; change (graphCommon B K q.2 q.1).card<2*v; rw [hsym]; exact hhi q hq)
    (fun p hp=>by obtain ⟨q,hq,rfl⟩:=mem_map.mp hp; change (graphAnchor B K q.2).card≤R*(graphCommon B K q.2 q.1).card; rw [hsym]; exact hsub q hq)
  rw [←heq,card_map] at hh
  exact hh

theorem class_degrees (P : Finset G) (H S : Finset (G × G))
    (bs : List (Finset G)) (hd : bs.Pairwise fun B C=>Disjoint B C)
    (hH : H⊆pairUnion bs) {B : Finset G} (hB : B∈bs) (hBP : B⊆P)
    (R b : ℕ) :
    ∀ d,
      ((localClass P H S R b B).filter fun p=>p.1=d).card≤2*R*B.card ∧
      ((localClass P H S R b B).filter fun p=>p.2=d).card≤2*R*B.card := by
  let K := localGraph H B
  let Q := localClass P H S R b B
  have hK : K⊆B ×ˢ B := inter_subset_right
  have hc (p : G × G) : commonSize P H B p=(graphCommon B K p.1 p.2).card :=
    congrArg Finset.card (local_common_exact P H bs hd hH hB hBP p)
  have ha (d : G) : anchorSize P H B d=(graphAnchor B K d).card :=
    congrArg Finset.card (local_anchor_exact P H bs hd hH hB hBP d)
  have hv : 0<(2:ℕ)^b := by positivity
  have hlo (p : G × G) (hp : p∈Q) : 2^b≤(graphCommon B K p.1 p.2).card := by
    rw [←hc]; exact (local_class_bounds P H S R b B p hp).2.1
  have hhi (p : G × G) (hp : p∈Q) : (graphCommon B K p.1 p.2).card<2*(2^b) := by
    rw [←hc]
    simpa [pow_succ,mul_comm] using (local_class_bounds P H S R b B p hp).2.2.1
  have hs1 (p : G × G) (hp : p∈Q) : (graphAnchor B K p.1).card≤R*(graphCommon B K p.1 p.2).card := by
    rw [←ha,←hc]
    exact (local_class_bounds P H S R b B p hp).2.2.2.1
  have hs2 (p : G × G) (hp : p∈Q) : (graphAnchor B K p.2).card≤R*(graphCommon B K p.1 p.2).card := by
    rw [←ha,←hc]
    exact (local_class_bounds P H S R b B p hp).2.2.2.2
  intro d
  exact ⟨row_degree B K Q d hK hv hlo hhi hs1,col_degree B K Q d hK hv hlo hhi hs2⟩

end Geometry
section Source
variable {G 𝔽 : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
  [Field 𝔽] [Module 𝔽 G] [Module.Finite 𝔽 G]

/-- Quantitative common-label threshold. It is measured on the exact
local class counts, rather than on an unrelated popular pool. -/
theorem threshold_scale {I G : Type*} [DecidableEq G] [DecidableEq I]
    (J : Finset I) (Q : I → Finset (G × G)) (V : Finset G)
    {n s Z bins v R : ℝ} {t dmax : ℕ}
    (hn : 0<n) (hs : 0<s) (hZ : 0≤Z) (hbins : 0≤bins)
    (hv : 0≤v) (hR : 0≤R)
    (hfloor : ∀ i∈J,s^3≤256*Z^2*bins^2*v*((Q i).card:ℝ))
    (hV : n*(V.card:ℝ)≤Z^3*s^2)
    (hdmax : (dmax:ℝ)=2*R*s)
    (ht : pairMass J Q≤4*dmax*V.card*t) :
    n*(J.card:ℝ)≤2048*R*Z^5*bins^2*v*(t:ℝ) := by
  have hm : (J.card:ℝ)*s^3≤256*Z^2*bins^2*v*(pairMass J Q:ℝ) := calc
    _ = ∑ _i∈J,s^3 := by simp [mul_comm]
    _ ≤ ∑ i∈J,256*Z^2*bins^2*v*((Q i).card:ℝ) := sum_le_sum hfloor
    _ = _ := by unfold pairMass; push_cast; rw [mul_sum]
  have ht' : (pairMass J Q:ℝ)≤4*(dmax:ℝ)*(V.card:ℝ)*(t:ℝ) := by exact_mod_cast ht
  apply le_of_mul_le_mul_left _ (by positivity : 0<s^3)
  calc
    _ = n*((J.card:ℝ)*s^3) := by ring
    _ ≤ n*(256*Z^2*bins^2*v*(pairMass J Q:ℝ)) := by gcongr
    _ ≤ n*(256*Z^2*bins^2*v*(4*(dmax:ℝ)*(V.card:ℝ)*(t:ℝ))) := by gcongr
    _ = 2048*R*Z^2*bins^2*v*(t:ℝ)*s*(n*(V.card:ℝ)) := by rw [hdmax]; ring
    _ ≤ 2048*R*Z^2*bins^2*v*(t:ℝ)*s*(Z^3*s^2) := by gcongr
    _ = _ := by ring

theorem source_common_label_pool {Delta P : Finset G} {T : ℕ} {n ε C U : ℝ}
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
  obtain ⟨hNs,hNsRank,hNr,hNrRank,hW,j,hj,l,hl,k,hk,b,hb,hR,hL,hLmax,hZ,hJZ,hFfloor,hK,hbFloor,hvs,hpair,hcount,hlabel,hclass,hlocal⟩ :=
    source_span_cover (𝔽:=𝔽) hT hn he hC hU hp hP hPlo hsmall hN hNheight h4 h8 hPD
      hsteps hθ hθmax he6 heθ hmθ hδ hδθ hNrank hNspan hsparse trace
  refine ⟨hNs,hNsRank,hNr,hNrRank,hW,j,hj,l,hl,k,hk,b,hb,hR,hL,hLmax,hZ,hJZ,hFfloor,hK,hbFloor,hvs,hpair,hcount,hlabel,hclass,?_,hlocal⟩
  let ws := trimHeightGroup us j
  let W := trimEdgeUnion ws
  let H := offEdges (selectedEdges W l)
  let bs := ws.map fun u=>u.vertices
  let S := overlapClass P H k
  let R := trimRatio (2^l) (2^k)
  let s := targetSize n ε C T j
  let Z := lossZ T n ε C U
  let vs := selectedBlocks P H S R b bs
  let I := vs.toFinset
  let Q := fun B=>localClass P H S R b B
  let V := labels H
  let t := commonThreshold I Q V (2*R*s)
  let D := commonPool I Q V t
  have hbpair : bs.Pairwise (fun B C=>Disjoint B C) := by
    change (ws.map fun u=>u.vertices).Pairwise _
    exact List.pairwise_map.mpr ((trim_trace_disjoint trace).sublist List.filter_sublist)
  have hHW : H⊆W := (filter_subset _ _).trans (filter_subset _ _)
  have hH : H⊆pairUnion bs := by
    intro p hp'
    obtain ⟨u,hu,hp''⟩ := (union_mem ws p).mp (hHW hp')
    exact (pair_union_mem bs p).mpr ⟨u.vertices,List.mem_map.mpr ⟨u,hu,rfl⟩,
      mem_product.mp (u.edge_endpoints hp'')⟩
  have hI : I.Nonempty := by
    have hne : vs≠[] := List.length_pos_iff.mp hvs
    obtain ⟨B,hB⟩ := List.exists_mem_of_ne_nil vs hne
    exact ⟨B,List.mem_toFinset.mpr hB⟩
  have hdata : ∀ B∈I,B∈bs ∧ B⊆P ∧ B.card=s ∧ B.Nonempty := by
    intro B hB
    have hB' : B∈vs := List.mem_toFinset.mp hB
    obtain ⟨d,a,Y,v,T',K',X,D,hAB,hBP,hs,ha,_⟩ := hlocal B hB'
    have hb : B∈bs := (List.mem_filter.mp hB').1
    exact ⟨hb,hBP,hs,⟨a,hAB ha⟩⟩
  obtain ⟨B0,hB0⟩ := hI
  have hsp : 0<s := by rw [←(hdata B0 hB0).2.2.1]; exact card_pos.mpr (hdata B0 hB0).2.2.2
  have hQ : ∀ B∈I,Q B⊆V ×ˢ V := by
    intro B hB p hp'
    exact (class_bounds P H k p (local_class_bounds P H S R b B p hp').1).1
  have hQpos : 0<(Q B0).card := by
    by_contra! hz
    have hh : (Q B0).card=0 := by omega
    have h := hclass B0 (List.mem_toFinset.mp hB0)
    change (s:ℝ)^3≤256*Z^2*(bucketCount P:ℝ)^2*(2:ℝ)^b*((Q B0).card:ℝ) at h
    rw [hh,Nat.cast_zero,mul_zero] at h
    have hsp' : 0<(s:ℝ) := by exact_mod_cast hsp
    exact (not_le_of_gt (pow_pos hsp' 3)) h
  have hV : V.Nonempty := by
    obtain ⟨p,hp'⟩ := card_pos.mp hQpos
    exact ⟨p.1,(mem_product.mp (hQ B0 hB0 hp')).1⟩
  have hRpos : 0<R := by unfold R trimRatio; exact Nat.succ_pos _
  have hdmax : 0<2*R*s := by positivity
  have hdegrees : ∀ B∈I,∀ d,
      ((Q B).filter fun p=>p.1=d).card≤2*R*s ∧
      ((Q B).filter fun p=>p.2=d).card≤2*R*s := by
    intro B hB d
    obtain ⟨hB',hBP,hs,_⟩ := hdata B hB
    have hh := class_degrees P H S bs hbpair hH hB' hBP R b d
    simpa only [hs] using hh
  obtain ⟨ht,htfloor,hmass⟩ := choose_common I Q V (2*R*s) hQ
    (fun B hB d=>(hdegrees B hB d).1) (fun B hB d=>(hdegrees B hB d).2) hV hdmax
  have hscale := threshold_scale I Q V (by linarith : 0<n) (by exact_mod_cast hsp : 0<(s:ℝ))
    (by linarith : 0≤Z) (by positivity : 0≤(bucketCount P:ℝ)) (by positivity : 0≤(2:ℝ)^b)
    (by positivity : 0≤(R:ℝ)) (fun B hB=>hclass B (List.mem_toFinset.mp hB))
    hlabel (show ((2*R*s:ℕ):ℝ)=2*(R:ℝ)*(s:ℝ) by push_cast; rfl) htfloor
  have hmasspos : 0<pairMass I Q := by
    unfold pairMass
    exact hQpos.trans_le (single_le_sum (f:=fun i=>(Q i).card) (fun i hi=>Nat.zero_le _) hB0)
  have hDne : D.Nonempty := by
    by_contra h
    have heq : D=∅ := Finset.not_nonempty_iff_eq_empty.mp h
    have hzero : pairMass I (fun B=>retainPairs (Q B) D)=0 := by
      simp [pairMass,retainPairs,heq]
    change pairMass I Q≤2*pairMass I (fun B=>retainPairs (Q B) D) at hmass
    rw [hzero,mul_zero] at hmass
    exact (Nat.not_le_of_gt hmasspos) hmass
  exact ⟨⟨B0,hB0⟩,hDne,filter_subset _ _,ht,fun d hd=>(mem_filter.mp hd).2,hmass,hscale⟩

#print axioms removed_bound
#print axioms common_mass
#print axioms choose_common
#print axioms row_degree
#print axioms col_degree
#print axioms class_degrees
#print axioms threshold_scale
#print axioms source_common_label_pool
end Source
end SpectrumCommonLabels

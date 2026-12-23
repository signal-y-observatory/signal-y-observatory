import SpectrumRestrictedGraph
import PopularOffsetCover

/-! Keep the graph's actual column, the pruned vertices and the
original popular displacement witnesses. The loss from unequal block
and anchor sizes is recorded, not silently bounded by a constant. -/
noncomputable section
open scoped Classical BigOperators
open Finset SpectrumLocalComity SpectrumLocalOverlapTrim SpectrumFixedAnchor
open SpectrumDifferenceFibers SpectrumCommonAnchors SpectrumOverlapBand
open SpectrumRecoveredScale SpectrumComity SpectrumHeightOrbit SpectrumOrbitBudget
open SpectrumTerminalScale SpectrumDisjointBlocks SpectrumBlockScale
open SpectrumCommonDisplacements SpectrumQuantitativeTrace SpectrumTrimmedOrbit SpectrumTrimmedFamily
open SpectrumDenseSelectedBlocks SpectrumComityScale SpectrumRestrictedGraph
open RestrictedGraphPaths
namespace SpectrumColumnExtraction
set_option maxHeartbeats 500000
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- Retain the actual common column and witnesses, with an unnormalized
path count valid even when the label pool is much larger than the anchor set. -/
theorem extract_column (C K : Finset G) (E : Finset (G × G)) {Q : ℕ}
    (hC : C.Nonempty) (hQ : 0<Q) (hE : E ⊆ C ×ˢ C)
    (hdense : C.card^2 ≤ Q*E.card)
    (hlabels : ∀ e ∈ E, e.1-e.2 ∈ K) :
    ∃ v ∈ C, ∃ T ⊆ column C E v,
      C.card ≤ 8*Q*T.card ∧
      C.card^3*(differences T).card ≤ 16384*Q^5*K.card^4 := by
  obtain ⟨v,hv,hcol,hbad⟩ := choose_column C E hC hQ hE hdense
  let U := column C E v
  let n := C.card
  let t := pathThreshold C Q
  have hn : 0<n := card_pos.mpr hC
  have hU : U.Nonempty := by
    apply card_pos.mp
    by_contra! hh
    have hz : U.card=0 := by omega
    change n ≤ 2*Q*U.card at hcol
    rw [hz,mul_zero] at hcol
    omega
  obtain ⟨T,hT,hkeep,hdiff⟩ := prune_quarter U C K E t hU hlabels hbad
  have hsize : n ≤ 8*Q*T.card := calc
    _ ≤ 2*Q*U.card := hcol
    _ ≤ 2*Q*(4*T.card) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring
  let m := U.card-2*(U.card/4)
  have hm : n ≤ 4*Q*m := calc
    _ ≤ 2*Q*U.card := hcol
    _ ≤ 2*Q*(2*m) := Nat.mul_le_mul_left _ (by dsimp [m]; omega)
    _ = _ := by ring
  have ht : n ≤ 64*Q^2*t := by
    have hb : 0<64*Q^2 := Nat.mul_pos (by decide) (Nat.pow_pos hQ)
    have hmod := Nat.mod_lt n hb
    have hdiv := Nat.mod_add_div n (64*Q^2)
    dsimp [t,pathThreshold]
    change n ≤ (64*Q^2)*(n/(64*Q^2)+1)
    rw [Nat.mul_add,Nat.mul_one]
    omega
  have hscale : n^3 ≤ 16384*Q^5*(m*t^2) := calc
    _ = n*(n*n) := by ring
    _ ≤ (4*Q*m)*((64*Q^2*t)*(64*Q^2*t)) := Nat.mul_le_mul hm (Nat.mul_le_mul ht ht)
    _ = _ := by ring
  refine ⟨v,hv,T,hT,hsize,?_⟩
  calc
    _ ≤ (16384*Q^5*(m*t^2))*(differences T).card := Nat.mul_le_mul_right _ hscale
    _ = (16384*Q^5)*((differences T).card*(m*t^2)) := by ring
    _ ≤ (16384*Q^5)*K.card^4 := Nat.mul_le_mul_left _ hdiff

/-- Translation of the retained column leaves all differences unchanged. -/
theorem shift_differences (T : Finset G) (a : G) :
    differences (SpectrumPieceExtraction.shift a T) = differences T := by
  ext q
  simp only [differences,mem_image,mem_product,SpectrumPieceExtraction.mem_shift]
  constructor
  · rintro ⟨⟨x,y⟩,⟨hx,hy⟩,rfl⟩
    exact ⟨(x-a,y-a),⟨hx,hy⟩,by dsimp; abel⟩
  · rintro ⟨⟨x,y⟩,⟨hx,hy⟩,rfl⟩
    refine ⟨(a+x,a+y),⟨?_,?_⟩,by dsimp; abel⟩
    · simpa [add_comm] using hx
    · simpa [add_comm] using hy

/-- The actual column yields offsets popular in B. The translated set
has the same difference count, and its translates cover a certified
fraction of the original block, even before the ratio loss is resolved. -/
theorem extract_cover (B A : Finset G) {L : ℕ}
    (hA : A.Nonempty) (hL : 0<L)
    (hden : A.card^2≤2*L*(MixedEnergyGraph.good B A (MixedEnergyGraph.threshold B L)).card)
    (hpool : (MixedEnergyGraph.popular B (MixedEnergyGraph.threshold B L)).card≤2*L*B.card) :
    ∃ v∈A, ∃ T⊆A, ∃ K X D : Finset G,
      K=SpectrumPieceExtraction.shift (-v) T ∧ K.card=T.card ∧
      (∀ x∈T,(x,v)∈MixedEnergyGraph.good B A (MixedEnergyGraph.threshold B L)) ∧
      K⊆(MixedEnergyGraph.good B A (MixedEnergyGraph.threshold B L)).image MixedEnergyGraph.diff ∧
      K⊆MixedEnergyGraph.popular B (MixedEnergyGraph.threshold B L) ∧
      A.card≤16*L*K.card ∧
      A.card^3*(differences K).card≤16384*(2*L)^5*
        ((MixedEnergyGraph.good B A (MixedEnergyGraph.threshold B L)).image MixedEnergyGraph.diff).card^4 ∧
      A.card^3*(differences K).card≤16384*(2*L)^5*(2*L*B.card)^4 ∧
      X⊆B ∧ D⊆B ∧ D⊆X.biUnion (fun x=>SpectrumPieceExtraction.shift x K) ∧
      B.card≤4*L*D.card ∧ X.card*K.card≤4*L*B.card := by
  let Q := 2*L
  let t := MixedEnergyGraph.threshold B L
  let E := MixedEnergyGraph.good B A t
  let P := MixedEnergyGraph.popular B t
  have hQ : 0<Q := Nat.mul_pos (by decide) hL
  have ht : 0<t := by simp [t,MixedEnergyGraph.threshold]
  have hrestrict := MixedEnergyGraph.graph_restricted B A ht
  obtain ⟨v,hv,T,hT,hkeep,hdiff⟩ :=
    extract_column A (E.image MixedEnergyGraph.diff) E hA hQ (filter_subset _ _) hden
      (fun e he=>mem_image.mpr ⟨e,he,rfl⟩)
  let K := SpectrumPieceExtraction.shift (-v) T
  have hKcard : K.card=T.card := by simp [K,SpectrumPieceExtraction.shift]
  have hKne : K.Nonempty := by
    apply card_pos.mp
    by_contra! hz
    have hk : K.card=0 := by omega
    rw [hKcard] at hk
    rw [hk,mul_zero] at hkeep
    exact (Nat.not_le_of_gt (card_pos.mpr hA)) hkeep
  have hTedge : ∀ x∈T,(x,v)∈E := fun x hx=>(mem_filter.mp (hT hx)).2
  have hKlabel : K⊆E.image MixedEnergyGraph.diff := by
    intro q hq
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hq
    apply mem_image.mpr
    exact ⟨(x,v),hTedge x hx,by change x-v = -v+x; abel⟩
  have hKpop : K⊆P := hKlabel.trans hrestrict
  have hsize : B.card≤Q*t := by
    have hm := Nat.mod_lt B.card hQ
    have hd := Nat.mod_add_div B.card Q
    change B.card≤Q*(B.card/Q+1)
    rw [Nat.mul_add,Nat.mul_one]
    omega
  obtain ⟨X,hX,D,hD,hcover,hmass,hcount⟩ :=
    PopularOffsetCover.cover_popular B K hQ hKne hsize
      (fun q hq=>(mem_filter.mp (hKpop hq)).2)
  refine ⟨v,hv,T,hT.trans (filter_subset _ _),K,X,D,rfl,hKcard,hTedge,hKlabel,hKpop,?_,?_,?_,hX,hD,hcover,?_,?_⟩
  · rw [hKcard]
    simpa [Q,← mul_assoc] using hkeep
  · change A.card^3*(differences (SpectrumPieceExtraction.shift (-v) T)).card≤_
    rw [shift_differences]
    exact hdiff
  · change A.card^3*(differences (SpectrumPieceExtraction.shift (-v) T)).card≤_
    rw [shift_differences]
    have hh : (E.image MixedEnergyGraph.diff).card≤2*L*B.card :=
      (card_le_card hrestrict).trans hpool
    exact hdiff.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hh 4))
  · simpa [Q,← mul_assoc] using hmass
  · simpa [Q,← mul_assoc] using hcount

variable [Fintype G]
theorem source_column_cover {P : Finset G} {T : ℕ} {n ε C U : ℝ}
    (hT : 128≤T) (hn : 1≤n) (he : 0<ε) (hC : 0≤C) (hU : 0≤U)
    (hp : 0<P.card) (hP : (P.card:ℝ)≤16*n^(3+3*ε))
    (hPlo : n^3≤5*(P.card:ℝ))
    (hsmall : ε*(324+18*(charge T:ℝ))≤1/4)
    (hN : diagonalThreshold T ε C U≤n)
    (hNheight : heightThreshold T ε C U≤n)
    (h4 : (E4 P:ℝ)≤U*n^(7+12*ε))
    (h8 : (E8 P:ℝ)≤C*n^(15+30*ε))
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
        X⊆B ∧ D⊆B ∧ D⊆X.biUnion (fun x=>SpectrumPieceExtraction.shift x K) ∧
        s≤4*L*D.card ∧ X.card*K.card≤4*L*s ∧
        ∀ e∈Y,(d,e)∈localClass P H S R b B ∧ a-e∈B ∧ (a,a-e)∈H := by
  obtain ⟨j,hj,l,hl,k,hk,b,hb,hR,hL,hLupper,hZ,hJZ,hFfloor,hK,hbFloor,hvs,hpair,hcount,hlabelBudget,hlocalFloor,hlocal⟩ :=
    source_restricted_graph hT hn he hC hU hp hP hPlo hsmall hN hNheight h4 h8 trace
  refine ⟨j,hj,l,hl,k,hk,b,hb,hR,hL,hLupper,hZ,hJZ,hFfloor,hK,hbFloor,hvs,hpair,hcount,hlabelBudget,hlocalFloor,?_⟩
  intro B hB
  obtain ⟨d,a,Y,hAB,hBP,hs,ha,hlo,hhi,hy,hE,hden,hgraph,hpop,hpool,hoff⟩ := hlocal B hB
  have hpB := hpool
  rw [← hs] at hpB
  obtain ⟨v,hv,T,hTA,K,X,D,hKdef,hKcard,hTed,hKlabel,hKpop,hkeep,hdiffExact,hdiff,hX,hD,hcover,hmass,hcent⟩ :=
    extract_cover B _ ⟨a,ha⟩ hL hden hpB
  rw [hs] at hdiff hmass hcent
  exact ⟨d,a,Y,v,T,K,X,D,hAB,hBP,hs,ha,hlo,hhi,hy,hE,hden,hgraph,hpop,hpool,
    hv,hTA,hKdef,hKcard,hTed,hKlabel,hKpop,hkeep,hdiffExact,hdiff,hX,hD,hcover,hmass,hcent,hoff⟩

#print axioms extract_column
#print axioms shift_differences
#print axioms extract_cover
#print axioms source_column_cover
end SpectrumColumnExtraction

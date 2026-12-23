import SpectrumFixedAnchor

/-! The second-comity mixed energy is measured against the same
original block, not the entire spectrum. Keep the actual recovered
local anchor set and count its popular differences in that block. -/
noncomputable section
open scoped Classical BigOperators
open Finset SpectrumLocalComity SpectrumLocalOverlapTrim SpectrumFixedAnchor
open SpectrumDifferenceFibers SpectrumCommonAnchors SpectrumOverlapBand
open SpectrumRecoveredScale SpectrumComity SpectrumHeightOrbit SpectrumOrbitBudget
open SpectrumTerminalScale SpectrumDisjointBlocks SpectrumBlockScale
open SpectrumCommonDisplacements SpectrumQuantitativeTrace SpectrumTrimmedOrbit SpectrumTrimmedFamily
open SpectrumDenseSelectedBlocks SpectrumComityScale
namespace SpectrumRestrictedGraph
set_option maxHeartbeats 500000
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

theorem selected_mass_le (P : Finset G) (H S : Finset (G × G))
    (R b : ℕ) (bs : List (Finset G)) :
    total (localClassMass P H S R b) (selectedBlocks P H S R b bs)≤
      total (localClassMass P H S R b) bs := by
  unfold total
  apply List.Sublist.sum_le_sum
  · apply List.Sublist.map
    exact List.filter_sublist
  · intro x hx
    exact Nat.zero_le x

/-- The exact source edge and vertex budgets force a large row of
offsets. All losses are retained, without dropping a scale. -/
theorem anchor_floor {p s h K J M R y Z : ℝ}
    (hp : 0<p) (hs : 0<s) (hK : 0<K)
    (hh : 0≤h) (hJ : 0≤J) (hM : 0≤M) (hR : 0≤R) (hy : 0≤y) (hZ : 0≤Z)
    (hF : p*s≤2*Z*h) (hcover : h^2≤16*J^2*p*M)
    (hvert : K*s≤p) (hrow : M≤8*K*R*s^2*y) :
    s≤512*R*J^2*Z^2*y := by
  have h1 : (p*s)^2≤(2*Z*h)^2 := pow_le_pow_left₀ (by positivity) hF 2
  have h2 : (p*s)^2≤64*Z^2*J^2*p*M := by
    calc
      _ ≤ (2*Z*h)^2 := h1
      _ = (4*Z^2)*h^2 := by ring
      _ ≤ (4*Z^2)*(16*J^2*p*M) := mul_le_mul_of_nonneg_left hcover (by positivity)
      _ = _ := by ring
  have h3 : p*s^2≤64*Z^2*J^2*M := by
    apply le_of_mul_le_mul_left _ hp
    calc
      _ = (p*s)^2 := by ring
      _ ≤ 64*Z^2*J^2*p*M := h2
      _ = _ := by ring
  have h4 : p≤512*Z^2*J^2*K*R*y := by
    apply le_of_mul_le_mul_right _ (by positivity : 0<s^2)
    calc
      _ ≤ 64*Z^2*J^2*M := h3
      _ ≤ (64*Z^2*J^2)*(8*K*R*s^2*y) := mul_le_mul_of_nonneg_left hrow (by positivity)
      _ = _ := by ring
  apply le_of_mul_le_mul_left _ hK
  calc
    _ ≤ p := hvert
    _ ≤ 512*Z^2*J^2*K*R*y := h4
    _ = _ := by ring

def graphLoss (R J : ℕ) (Z : ℝ) : ℕ :=
  ⌈(1024*(R:ℝ)^2*(J:ℝ)^2*Z^2)^2⌉₊

theorem graphLoss_pos {R J : ℕ} {Z : ℝ}
    (hR : 0<R) (hJ : 0<J) (hZ : 1≤Z) : 0<graphLoss R J Z := by
  unfold graphLoss
  apply Nat.pos_of_ne_zero
  intro h
  have hle := Nat.le_ceil ((1024*(R:ℝ)^2*(J:ℝ)^2*Z^2)^2)
  rw [h,Nat.cast_zero] at hle
  have hZ0 : 0<Z := by linarith
  have hpos : 0<(1024*(R:ℝ)^2*(J:ℝ)^2*Z^2)^2 := by positivity
  linarith

theorem graphLoss_bound {R J : ℕ} {Z : ℝ} (hZ : 1≤Z)
    (hR : (R:ℝ)≤16384*Z^23+1) (hJ : (J:ℝ)≤Z) :
    graphLoss R J Z≤⌈(1024*(16385:ℝ)^2)^2*Z^100⌉₊ := by
  have hZ0 : 0≤Z := by linarith
  have hpow : 1≤Z^23 := by
    have hh := pow_le_pow_left₀ (by norm_num : 0≤(1:ℝ)) hZ 23
    simpa using hh
  have hR' : (R:ℝ)≤16385*Z^23 := by linarith
  unfold graphLoss
  apply Nat.ceil_mono
  have hD : 1024*(R:ℝ)^2*(J:ℝ)^2*Z^2≤1024*(16385*Z^23)^2*Z^2*Z^2 := by
    gcongr
  calc
    _ ≤ (1024*(16385*Z^23)^2*Z^2*Z^2)^2 := pow_le_pow_left₀ (by positivity) hD 2
    _ = _ := by ring

theorem relative_energy {s A Y v E R J : ℕ} {Z : ℝ}
    (hs : 0<s) (hZ : 0≤Z)
    (hy : (s:ℝ)≤512*(R:ℝ)*(J:ℝ)^2*Z^2*Y)
    (hA : A≤2*R*v) (hE : (Y*v)^2≤s*E) :
    s*A^2≤graphLoss R J Z*E := by
  let D : ℝ := 1024*(R:ℝ)^2*(J:ℝ)^2*Z^2
  have hA' : (A:ℝ)≤2*(R:ℝ)*v := by exact_mod_cast hA
  have hE' : ((Y:ℝ)*v)^2≤(s:ℝ)*E := by exact_mod_cast hE
  have hsA : (s:ℝ)*A≤D*((Y:ℝ)*v) := by
    calc
      _ ≤ (512*(R:ℝ)*(J:ℝ)^2*Z^2*Y)*(2*(R:ℝ)*v) := mul_le_mul hy hA' (by positivity) (by positivity)
      _ = _ := by unfold D; ring
  have hsq : ((s:ℝ)*A)^2≤(D*((Y:ℝ)*v))^2 :=
    pow_le_pow_left₀ (by positivity) hsA 2
  have hD : D^2≤(graphLoss R J Z:ℝ) := Nat.le_ceil _
  have hm : (s:ℝ)*(A:ℝ)^2≤(graphLoss R J Z:ℝ)*E := by
    apply le_of_mul_le_mul_left _ (by exact_mod_cast hs : 0<(s:ℝ))
    calc
      _ = ((s:ℝ)*A)^2 := by ring
      _ ≤ (D*((Y:ℝ)*v))^2 := hsq
      _ = D^2*((Y:ℝ)*v)^2 := by ring
      _ ≤ D^2*((s:ℝ)*E) := mul_le_mul_of_nonneg_left hE' (by positivity)
      _ ≤ (graphLoss R J Z:ℝ)*((s:ℝ)*E) := mul_le_mul_of_nonneg_right hD (by positivity)
      _ = _ := by ring
  exact_mod_cast hm

/-- Each popular offset consumes at least t actual ordered pairs in
the original block; counting all such offsets cannot duplicate pairs. -/
theorem popular_capacity (B : Finset G) (t : ℕ) :
    t*(MixedEnergyGraph.popular B t).card≤B.card^2 := by
  let K := B ×ˢ B
  have he : ∀ d : G, MixedEnergyGraph.rep B d=(edgeFiber K d).card := by
    intro d
    rw [←anchor_card B K (by exact fun _ h => h) d]
    unfold MixedEnergyGraph.rep MixedEnergyGraph.representations graphAnchor K
    congr 1
    ext a
    simp [and_assoc]
  have hsub : MixedEnergyGraph.popular B t⊆labels K := filter_subset _ _
  calc
    _ = ∑ _d∈MixedEnergyGraph.popular B t,t := by simp [mul_comm]
    _ ≤ ∑ d∈MixedEnergyGraph.popular B t,MixedEnergyGraph.rep B d :=
      sum_le_sum (fun d hd => (mem_filter.mp hd).2)
    _ = ∑ d∈MixedEnergyGraph.popular B t,(edgeFiber K d).card := sum_congr rfl (fun d _ => he d)
    _ ≤ ∑ d∈labels K,(edgeFiber K d).card := sum_le_sum_of_subset hsub
    _ = K.card := by
      symm
      exact card_eq_sum_card_fiberwise (fun p hp => mem_image_of_mem _ hp)
    _ = _ := by simp [K,pow_two]

theorem popular_threshold_bound (B : Finset G) (L : ℕ) (hL : 0<L) :
    (MixedEnergyGraph.popular B (MixedEnergyGraph.threshold B L)).card≤2*L*B.card := by
  let t := MixedEnergyGraph.threshold B L
  have ht : 0<t := by simp [t,MixedEnergyGraph.threshold]
  have hh : B.card≤2*L*t := by
    have hd : B.card/(2*L)<t := by simp [t,MixedEnergyGraph.threshold]
    exact ((Nat.div_lt_iff_lt_mul (by omega : 0<2*L)).mp hd).le.trans_eq (by ring)
  apply Nat.le_of_mul_le_mul_left _ ht
  calc
    _ ≤ B.card^2 := popular_capacity B t
    _ ≤ (2*L*t)*B.card := by rw [pow_two]; exact Nat.mul_le_mul_right _ hh
    _ = _ := by ring

/-- The actual local anchor set is bounded above and below by the
same common-overlap height, and every retained offset stays in the block. -/
theorem anchor_height (P : Finset G) (H S : Finset (G × G))
    (bs : List (Finset G)) (hd : bs.Pairwise fun B C => Disjoint B C)
    (hH : H⊆pairUnion bs) {B : Finset G} (hB : B∈bs) (hP : B⊆P)
    (R b : ℕ) (d e : G) (hde : (d,e)∈localClass P H S R b B) :
    2^b≤(graphAnchor B (localGraph H B) d).card ∧
    (graphAnchor B (localGraph H B) d).card≤2*R*2^b := by
  obtain ⟨_,hlo,hhi,hA,_⟩ := local_class_bounds P H S R b B (d,e) hde
  rw [←local_anchor_exact P H bs hd hH hB hP d]
  change 2^b≤anchorSize P H B d ∧ anchorSize P H B d≤2*R*2^b
  refine ⟨hlo.trans (local_le_anchor P H B (d,e)).1,?_⟩
  exact hA.trans (by
    have h := Nat.mul_le_mul_left R hhi.le
    simpa [pow_succ,mul_assoc,mul_comm,mul_left_comm] using h)

theorem source_restricted_graph {P : Finset G} {T : ℕ} {n ε C U : ℝ}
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
      ∀ B∈vs, ∃ d a : G, ∃ Y : Finset G,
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
        ∀ e∈Y,(d,e)∈localClass P H S R b B ∧ a-e∈B ∧ (a,a-e)∈H := by
  obtain ⟨j,hj,l,hl,k,hk,b,hb,hR,hpos,hpair',hcover,hZ,hFfloor,hJZ,hK,hbFloor,hlabelBudget,hlocalFloor,hlocal⟩ :=
    source_local_trim hT hn he hC hU hp hP hPlo hsmall hN hNheight h4 h8 trace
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
  have hd : bs.Pairwise (fun B C => Disjoint B C) := by
    change (ws.map fun u => u.vertices).Pairwise _
    exact List.pairwise_map.mpr ((trim_trace_disjoint trace).sublist List.filter_sublist)
  have hHW : H⊆W := (filter_subset _ _).trans (filter_subset _ _)
  have hH : H⊆pairUnion bs := by
    intro p hp'
    obtain ⟨u,hu,hp''⟩ := (union_mem ws p).mp (hHW hp')
    exact (pair_union_mem bs p).mpr ⟨u.vertices,List.mem_map.mpr ⟨u,hu,rfl⟩,
      mem_product.mp (u.edge_endpoints hp'')⟩
  have hbs : ∀ B∈bs,B⊆P ∧ B.card=s ∧ 2≤B.card := by
    intro B hB
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hB
    have hh : u.parent.height=j := by simpa using (List.mem_filter.mp hu).2
    exact ⟨u.vertices_source.trans u.parent.source_sub,by rw [u.size_eq,hh],u.size_two⟩
  obtain ⟨hcount,hw⟩ := selected_family_witness P H S bs hd hH R b s
    (16*(bucketCount P)^2*P.card) (fun B hB => ⟨(hbs B hB).1,(hbs B hB).2.1⟩) hpos hcover
  have hRp : 0<R := by unfold R trimRatio; exact Nat.succ_pos _
  have hJp : 0<bucketCount P := by unfold bucketCount; omega
  have hL : 0<L := graphLoss_pos hRp hJp hZ
  have hLupper : L≤⌈(1024*(16385:ℝ)^2)^2*Z^100⌉₊ := graphLoss_bound hZ hR hJZ
  have hvs : 0<vs.length := by
    have hh := (selected_blocks P H S R b bs hd hpos).2.1
    change total (localClassMass P H S R b) bs≤2*total (localClassMass P H S R b) vs at hh
    by_contra! hz
    have hz' : vs=[] := List.length_eq_zero_iff.mp (by omega)
    have hz'' : total (localClassMass P H S R b) vs=0 := by simp [hz',total]
    rw [hz'',mul_zero] at hh
    exact (Nat.not_le_of_gt hpos) hh
  refine ⟨j,hj,l,hl,k,hk,b,hb,hR,hL,hLupper,hZ,hJZ,hFfloor,hK,hbFloor,hvs,hpair',hcount,hlabelBudget,hlocalFloor,?_⟩
  intro B hB
  obtain ⟨d,a,Y,ha,hy,hE,hY⟩ := hw B hB
  have hB' : B∈bs := (hlocal B hB).1
  obtain ⟨hBP,hs,hB2⟩ := hbs B hB'
  have hsp : 0<s := by omega
  have hKp : 0<bs.length := List.length_pos_iff.mpr (List.ne_nil_of_mem hB')
  let A := graphAnchor B (localGraph H B) d
  let t := MixedEnergyGraph.threshold B L
  let G' := MixedEnergyGraph.good B A t
  have hmass : H.card^2≤16*(bucketCount P)^2*P.card*total (localClassMass P H S R b) bs :=
    hcover.trans (Nat.mul_le_mul_left _ (selected_mass_le P H S R b bs))
  have hmassR : (H.card:ℝ)^2≤16*(bucketCount P:ℝ)^2*(P.card:ℝ)*
      (total (localClassMass P H S R b) bs:ℝ) := by exact_mod_cast hmass
  have hvert : (bs.length:ℝ)*(s:ℝ)≤P.card := by exact_mod_cast hK
  have hrow : (total (localClassMass P H S R b) bs:ℝ)≤
      8*(bs.length:ℝ)*(R:ℝ)*(s:ℝ)^2*(Y.card:ℝ) := by exact_mod_cast hy
  have hyfloor : (s:ℝ)≤512*(R:ℝ)*(bucketCount P:ℝ)^2*Z^2*(Y.card:ℝ) :=
    anchor_floor (by exact_mod_cast hp) (by exact_mod_cast hsp) (by exact_mod_cast hKp)
      (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
      (by linarith) hFfloor hmassR hvert hrow
  have hYn : Y.Nonempty := by
    apply card_pos.mp
    by_contra! hz
    have h0 : Y.card=0 := by omega
    rw [h0,Nat.cast_zero,mul_zero] at hyfloor
    have hh : 0<(s:ℝ) := by exact_mod_cast hsp
    linarith
  obtain ⟨e,he'⟩ := hYn
  obtain ⟨hAlo,hAhi⟩ := anchor_height P H S bs hd hH hB' hBP R b d e (hY e he').1
  have hrel : s*A.card^2≤L*MixedEnergyGraph.energy B A :=
    relative_energy hsp (by linarith : 0≤Z) hyfloor hAhi hE
  have hrelB : B.card*A.card^2≤L*MixedEnergyGraph.energy B A := by simpa only [hs] using hrel
  obtain ⟨hgraph,hpop⟩ := MixedEnergyGraph.dense_restricted_graph B A (card_pos.mp (by omega)) hrelB
  have hbudget := popular_threshold_bound B L hL
  rw [hs] at hbudget
  exact ⟨d,a,Y,filter_subset _ _,hBP,hs,ha,hAlo,hAhi,hyfloor,hrel,hgraph,
    filter_subset _ _,hpop,hbudget,hY⟩

#print axioms selected_mass_le
#print axioms anchor_floor
#print axioms graphLoss_pos
#print axioms graphLoss_bound
#print axioms relative_energy
#print axioms popular_capacity
#print axioms popular_threshold_bound
#print axioms anchor_height
#print axioms source_restricted_graph
end SpectrumRestrictedGraph

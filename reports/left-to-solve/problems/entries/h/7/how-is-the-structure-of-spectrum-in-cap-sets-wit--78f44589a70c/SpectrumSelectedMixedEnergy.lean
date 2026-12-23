import SpectrumDenseSelectedBlocks
import MixedEnergyGraph

/-! Recover mixed energy against the original spectrum from the actual
nonzero edges of each selected block. The original diagonal is counted
separately. The uniform integer loss feeds the pre-existing restricted
graph theorem without claiming that its newly selected graph is the same
as the earlier nonzero edge family. -/
noncomputable section
open scoped Classical BigOperators
open Finset SpectrumDifferenceFibers SpectrumCommonAnchors SpectrumOverlapBand
open SpectrumRecoveredScale SpectrumComity SpectrumHeightOrbit SpectrumOrbitBudget
open SpectrumTerminalScale SpectrumDenseBlock SpectrumDisjointBlocks SpectrumBlockScale
open SpectrumCommonDisplacements SpectrumQuantitativeTrace SpectrumTrimmedOrbit SpectrumTrimmedFamily
open SpectrumDenseSelectedBlocks
namespace SpectrumSelectedMixedEnergy
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- A representation b,b-d recovers the original directed pair exactly. -/
theorem rep_eq_m (P : Finset G) (d : G) :
    MixedEnergyGraph.rep P d=m P d := by
  change MixedEnergyGraph.rep P d=SpectrumDifferenceFibers.multiplicity P d
  rw [←ambient_fiber_count P d]
  unfold MixedEnergyGraph.rep
  apply card_bij (fun b _ => (b,b-d))
  · intro b hb
    obtain ⟨hb,hs⟩ := mem_filter.mp hb
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hb,hs⟩,by
      unfold PopularDifferenceEnergy.diff
      simp⟩
  · intro a _ b _ h
    exact congrArg Prod.fst h
  · intro p hp
    obtain ⟨hp,hd⟩ := mem_filter.mp hp
    obtain ⟨ha,hb⟩ := mem_product.mp hp
    have he : p.1-d=p.2 := by
      change p.1-p.2=d at hd
      rw [←hd]
      abel
    exact ⟨p.1,mem_filter.mpr ⟨ha,by rwa [he]⟩,Prod.ext rfl he⟩

omit [Fintype G] in
theorem rep_zero (P : Finset G) : MixedEnergyGraph.rep P 0=P.card := by
  simp [MixedEnergyGraph.rep,MixedEnergyGraph.representations]

def diag (W : Finset G) := W.image fun a => (a,a)

omit [AddCommGroup G] [Fintype G] in
theorem diag_card (W : Finset G) : (diag W).card=W.card := by
  unfold diag
  exact card_image_of_injective _ (fun a b h => congrArg Prod.fst h)

omit [AddCommGroup G] [Fintype G] in
theorem diag_sub (W : Finset G) : diag W⊆W ×ˢ W := by
  intro p hp
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hp
  exact mem_product.mpr ⟨ha,ha⟩

omit [Fintype G] in
/-- The nonzero local graph and the entire original diagonal give
disjoint collections of original mixed-energy tuples. -/
theorem mixed_nonzero_floor (P W : Finset G) (H : Finset (G × G)) (t : ℕ)
    (hH : H⊆W ×ˢ W)
    (hne : ∀ p∈H, p.1-p.2≠0)
    (hpop : ∀ p∈H, t≤MixedEnergyGraph.rep P (p.1-p.2)) :
    P.card*W.card+t*H.card≤MixedEnergyGraph.energy P W := by
  have hd : Disjoint (diag W) H := by
    rw [disjoint_left]
    intro p hp hph
    obtain ⟨a,_,rfl⟩ := mem_image.mp hp
    exact hne (a,a) hph (sub_self a)
  have hsub : diag W∪H⊆W ×ˢ W := union_subset (diag_sub W) hH
  have hdiag : ∑ p∈diag W, MixedEnergyGraph.rep P (MixedEnergyGraph.diff p)=P.card*W.card := by
    calc
      _ = ∑ _p∈diag W, P.card := by
        apply sum_congr rfl
        intro p hp
        obtain ⟨a,_,rfl⟩ := mem_image.mp hp
        simpa [MixedEnergyGraph.diff] using rep_zero P
      _ = _ := by simp [diag_card,mul_comm]
  have hsum : t*H.card≤∑ p∈H,MixedEnergyGraph.rep P (MixedEnergyGraph.diff p) := by
    calc
      _ = ∑ _p∈H,t := by simp [mul_comm]
      _ ≤ _ := sum_le_sum hpop
  rw [MixedEnergyGraph.energy_eq_sum]
  calc
    _ ≤ (∑ p∈diag W,MixedEnergyGraph.rep P (MixedEnergyGraph.diff p))+
        (∑ p∈H,MixedEnergyGraph.rep P (MixedEnergyGraph.diff p)) := by
          rw [hdiag]
          exact Nat.add_le_add_left hsum _
    _ = ∑ p∈diag W∪H,MixedEnergyGraph.rep P (MixedEnergyGraph.diff p) :=
      (sum_union hd).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)

/-- A single integer threshold belongs to the actual common height,
rather than selecting a new threshold for every block. -/
def mixedThreshold (P : Finset G) (n ε C U : ℝ) (T j : ℕ) : ℕ :=
  ⌊(2:ℝ)^j*(retainedConstant ε C T)^4 /
    (4*coefficient ε C U*factor P n ε T)⌋₊+1

omit [AddCommGroup G] [Fintype G] [DecidableEq G] in
theorem mixedThreshold_pos (P : Finset G) (n ε C U : ℝ) (T j : ℕ) :
    0<mixedThreshold P n ε C U T j := by simp [mixedThreshold]

theorem threshold_admits {P : Finset G} {n ε C U : ℝ} {T j : ℕ} {d : G}
    (hden : 0<4*coefficient ε C U*factor P n ε T)
    (hpop : (2:ℝ)^j*(retainedConstant ε C T)^4<
      4*coefficient ε C U*(m P d:ℝ)*factor P n ε T) :
    mixedThreshold P n ε C U T j≤MixedEnergyGraph.rep P d := by
  rw [rep_eq_m]
  have hh : (2:ℝ)^j*(retainedConstant ε C T)^4 /
      (4*coefficient ε C U*factor P n ε T)<(m P d:ℝ) := by
    apply (div_lt_iff₀ hden).mpr
    simpa only [mul_assoc,mul_comm,mul_left_comm] using hpop
  have hm0 : m P d ≠ 0 := by
    intro h
    rw [h,Nat.cast_zero] at hh
    have hpos : 0≤(2:ℝ)^j*(retainedConstant ε C T)^4 /
      (4*coefficient ε C U*factor P n ε T) := div_nonneg (by positivity) hden.le
    linarith
  have hfloor := (Nat.floor_lt' hm0).mpr hh
  unfold mixedThreshold
  omega

theorem popular_rep_floor (P : Finset G) (n ε C U : ℝ) (T j : ℕ)
    (hden : 0<4*coefficient ε C U*factor P n ε T)
    {d : G} (hd : d∈MixedEnergyGraph.popular P (mixedThreshold P n ε C U T j)) :
    (2:ℝ)^j*(retainedConstant ε C T)^4≤
      (4*coefficient ε C U*factor P n ε T)*(m P d:ℝ) := by
  have hpop := (mem_filter.mp hd).2
  rw [rep_eq_m] at hpop
  have h := Nat.lt_floor_add_one ((2:ℝ)^j*(retainedConstant ε C T)^4 /
    (4*coefficient ε C U*factor P n ε T))
  have hcast : (mixedThreshold P n ε C U T j:ℝ)≤(m P d:ℝ) := by exact_mod_cast hpop
  unfold mixedThreshold at hcast
  push_cast at hcast
  have hr := (div_le_iff₀ hden).mp (h.le.trans hcast)
  simpa only [mul_comm (m P d:ℝ)] using hr

theorem popular_fourth_budget (P : Finset G) (n ε C U : ℝ) (T j : ℕ)
    (hden : 0<4*coefficient ε C U*factor P n ε T) :
    let K := MixedEnergyGraph.popular P (mixedThreshold P n ε C U T j)
    ((2:ℝ)^j*(retainedConstant ε C T)^4)^2*(K.card:ℝ)≤
      (4*coefficient ε C U*factor P n ε T)^2*(E4 P:ℝ) := by
  exact fourth_budget P _ (by positivity) hden.le
    (fun d hd => popular_rep_floor P n ε C U T j hden hd)

/-- Each actual nonzero selected edge survives the mixed-energy
threshold graph, with a uniform integer density floor. -/
theorem local_mixed {P : Finset G} {T j l : ℕ} {n ε C U : ℝ}
    (us : List (TrimmedPiece P T n ε C U))
    (u : TrimmedPiece P T n ε C U) (_hu : u∈us)
    (hheight : u.parent.height=j)
    (hden : 0<4*coefficient ε C U*factor P n ε T) :
    let W := trimEdgeUnion us
    let F := selectedEdges W l
    let D := offEdges F
    let H := localEdges D u
    let t := mixedThreshold P n ε C U T j
    P.card*u.vertices.card+t*H.card≤MixedEnergyGraph.energy P u.vertices ∧
    H⊆MixedEnergyGraph.good P u.vertices t ∧
    H.image MixedEnergyGraph.diff⊆MixedEnergyGraph.popular P t := by
  let W := trimEdgeUnion us
  let F := selectedEdges W l
  let D := offEdges F
  let H := localEdges D u
  let t := mixedThreshold P n ε C U T j
  have hprod : H⊆u.vertices ×ˢ u.vertices :=
    fun p hp => u.edge_endpoints (mem_inter.mp hp).1
  have hne : ∀ p∈H, p.1-p.2≠0 := by
    intro p hp
    exact sub_ne_zero.mpr (mem_filter.mp (mem_inter.mp hp).2).2
  have hpop : ∀ p∈H, t≤MixedEnergyGraph.rep P (p.1-p.2) := by
    intro p hp
    apply threshold_admits hden
    simpa only [←hheight] using (u.popularity p (mem_inter.mp hp).1).2
  have hgood : H⊆MixedEnergyGraph.good P u.vertices t := by
    intro p hp
    exact mem_filter.mpr ⟨hprod hp,hpop p hp⟩
  refine ⟨mixed_nonzero_floor P u.vertices H t hprod hne hpop,hgood,?_⟩
  exact (image_subset_image hgood).trans
    (MixedEnergyGraph.graph_restricted P u.vertices (mixedThreshold_pos P n ε C U T j))

/-- The exact same selected mass bounds the local energy of every
retained block. Subtract the diagonal before applying the graph count. -/
theorem local_scaled_energy {p s t H F k E D : ℕ}
    (hD : F≤2*D) (hlocal : D≤2*k*H) (hE : p*s+t*H≤E) :
    t*F≤4*k*(E-p*s) := by
  have hh : F≤4*k*H := hD.trans (calc
    _ ≤ 2*(2*k*H) := Nat.mul_le_mul_left 2 hlocal
    _ = _ := by ring)
  have hdiff : t*H≤E-p*s := by omega
  calc
    _ ≤ t*(4*k*H) := Nat.mul_le_mul_left t hh
    _ = 4*k*(t*H) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hdiff

def uniformLoss (p s t F k : ℕ) : ℕ :=
  (4*k*(p*s^2))/(t*F)+1

/-- A common integer loss converts the actual local lower bound into
the previously checked mixed-energy restricted-graph hypothesis. -/
theorem uniform_energy_gate {p s t F k E : ℕ}
    (ht : 0<t) (hF : 0<F) (hk : 0<k)
    (h : t*F≤4*k*E) :
    p*s^2≤uniformLoss p s t F k*E := by
  let N := 4*k*(p*s^2)
  let D := t*F
  have hD : 0<D := Nat.mul_pos ht hF
  have hmod := Nat.mod_lt N hD
  have hsplit := Nat.mod_add_div N D
  have hh : N<(N/D+1)*D := by
    rw [Nat.add_mul,one_mul,Nat.mul_comm (N/D) D]
    omega
  have hcharge : 4*k*(p*s^2)≤4*k*(uniformLoss p s t F k*E) := by
    calc
      _ ≤ uniformLoss p s t F k*(t*F) := hh.le
      _ ≤ uniformLoss p s t F k*(4*k*E) := Nat.mul_le_mul_left _ h
      _ = _ := by ring
  exact Nat.le_of_mul_le_mul_left hcharge (by omega)

/-- The same source family produces a mixed-energy certificate for
every individual retained block. The loss is a common integer, and
the additional restricted graph is separately labeled. -/
theorem source_mixed_family {P : Finset G} {T : ℕ} {n ε C U : ℝ}
    (hT : 24≤T) (hn : 1≤n) (he : 0<ε) (hC : 0≤C) (hU : 0≤U)
    (hp : 0<P.card) (hP : (P.card:ℝ)≤16*n^(3+3*ε))
    (hsmall : ε*(5*(charge T:ℝ)+66)≤1/2)
    (hN : diagonalThreshold T ε C U≤n)
    {us : List (TrimmedPiece P T n ε C U)} {R : Finset G}
    (H : TrimTrace P T n ε C U P us R) :
    ∃ j∈range (bucketCount P), ∃ l∈range (bucketCount P),
      let ws := trimHeightGroup us j
      let W := trimEdgeUnion ws
      let F := selectedEdges W l
      let D := offEdges F
      let vs := denseBlocks D ws
      let s := targetSize n ε C T j
      let t := mixedThreshold P n ε C U T j
      let L := uniformLoss P.card s t F.card ws.length
      vs.Pairwise (fun u v => Disjoint u.vertices v.vertices) ∧
      2≤s ∧ 0<t ∧ 0<L ∧
      2*P.card<F.card ∧ F.card≤4*vs.length*s^2 ∧
      ((2:ℝ)^j*(retainedConstant ε C T)^4)^2*
        ((MixedEnergyGraph.popular P t).card:ℝ)≤
          (4*coefficient ε C U*factor P n ε T)^2*(E4 P:ℝ) ∧
      ∀ u∈vs,
        let A := localEdges D u
        let E := MixedEnergyGraph.energy P u.vertices
        let B := MixedEnergyGraph.good P u.vertices (MixedEnergyGraph.threshold P L)
        u.vertices.card=s ∧
        P.card*s+t*A.card≤E ∧
        A⊆MixedEnergyGraph.good P u.vertices t ∧
        A.image MixedEnergyGraph.diff⊆MixedEnergyGraph.popular P t ∧
        t*F.card≤4*ws.length*(E-P.card*s) ∧
        P.card*s^2≤L*E ∧
        s^2≤2*L*B.card ∧
        B.image MixedEnergyGraph.diff⊆MixedEnergyGraph.popular P (MixedEnergyGraph.threshold P L) := by
  obtain ⟨j,hj,l,hl,hpair,hs,hfloor,hbig,hhalf,hcount,hlocal⟩ :=
    source_dense_family hT hn he hC hU hp hP hsmall hN H
  let ws := trimHeightGroup us j
  let W := trimEdgeUnion ws
  let F := selectedEdges W l
  let D := offEdges F
  let vs := denseBlocks D ws
  let s := targetSize n ε C T j
  let t := mixedThreshold P n ε C U T j
  let L := uniformLoss P.card s t F.card ws.length
  have ht : 0<t := mixedThreshold_pos P n ε C U T j
  have hL : 0<L := by simp [L,uniformLoss]
  have hFpos : 0<F.card := (Nat.zero_le _).trans_lt hbig
  have ha := retained_pos (ε:=ε) (C:=C) (T:=T) he
  have hden : 0<4*coefficient ε C U*factor P n ε T := by
    have hpos : 0<80*coefficient ε C U*factor P n ε T*(bucketCount P:ℝ)^2*(F.card:ℝ) :=
      lt_of_le_of_lt (by positivity) hfloor
    by_contra! hh
    have hle := mul_nonpos_of_nonpos_of_nonneg hh
      (by positivity : 0≤20*(bucketCount P:ℝ)^2*(F.card:ℝ))
    exact (not_lt_of_ge (by convert hle using 1; ring)) hpos
  have hFW : F⊆W := filter_subset _ _
  have hFP : F⊆P ×ˢ P := hFW.trans (union_original ws)
  have hD := nonzero_mass P F hFP hbig.le
  change F.card≤2*D.card at hD
  refine ⟨j,hj,l,hl,hpair,hs,ht,hL,hbig,hcount,popular_fourth_budget P n ε C U T j hden,?_⟩
  intro u hu
  obtain ⟨hustr,hcard,hdegree,hne,hw⟩ := hlocal u hu
  have hheight : u.parent.height=j := by
    simpa using (List.mem_filter.mp hustr).2
  obtain ⟨henergy,hgood,hpopular⟩ := local_mixed ws u hustr hheight hden
  rw [hcard] at henergy
  have hscaled := local_scaled_energy hD hdegree henergy
  have hk : 0<ws.length := List.length_pos_iff.mpr (List.ne_nil_of_mem hustr)
  have hscaled' : t*F.card≤4*ws.length*MixedEnergyGraph.energy P u.vertices :=
    hscaled.trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  have hgate := uniform_energy_gate (p:=P.card) (s:=s) ht hFpos hk hscaled'
  have hgate' : P.card*u.vertices.card^2≤L*MixedEnergyGraph.energy P u.vertices := by
    rw [hcard]
    exact hgate
  obtain ⟨hgraph,hpool⟩ := MixedEnergyGraph.dense_restricted_graph P u.vertices
    (card_pos.mp hp) hgate'
  rw [hcard] at hgraph
  exact ⟨hcard,henergy,hgood,hpopular,hscaled,hgate,hgraph,hpool⟩

#print axioms rep_eq_m
#print axioms mixed_nonzero_floor
#print axioms threshold_admits
#print axioms popular_rep_floor
#print axioms popular_fourth_budget
#print axioms local_mixed
#print axioms local_scaled_energy
#print axioms uniform_energy_gate
#print axioms source_mixed_family
end SpectrumSelectedMixedEnergy

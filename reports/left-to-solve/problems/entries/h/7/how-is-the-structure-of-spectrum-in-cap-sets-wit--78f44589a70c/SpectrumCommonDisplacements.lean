import SpectrumDisjointBlocks

/-! Bateman–Katz §6.8: group by actual height and overlap bin, take the
disjoint union of original ordered edges, and dyadically select their
displacement fibers. The source graph and its smaller edge family
remain distinct. -/
noncomputable section
open scoped Classical BigOperators
open Finset SpectrumDifferenceFibers SpectrumOverlapBand SpectrumRecoveredScale
open SpectrumOrbitBudget SpectrumDisjointBlocks
namespace SpectrumCommonDisplacements

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

theorem Piece.overlap_in_source_range {P : Finset G} {T : ℕ} (u : Piece P T) :
    u.overlapIndex∈range (bucketCount P) := by
  have hi := mem_range.mp u.overlap_mem
  have hm : bucketCount u.source≤bucketCount P := by
    unfold bucketCount
    exact Nat.add_le_add_right (Nat.log_mono_right (card_le_card u.source_sub)) _
  exact mem_range.mpr (by omega)

def overlapGroup {P : Finset G} {T : ℕ} (us : List (Piece P T)) (k : ℕ) :=
  us.filter (fun u => u.overlapIndex=k)

theorem overlap_group_total {P : Finset G} {T : ℕ} (us : List (Piece P T)) :
    ∑ k ∈ range (bucketCount P), totalVertices (overlapGroup us k)=totalVertices us := by
  induction us with
  | nil => simp [overlapGroup,totalVertices]
  | cons u us ih =>
    have he (k : ℕ) : totalVertices (overlapGroup (u::us) k) =
        (if k=u.overlapIndex then u.vertices.card else 0)+totalVertices (overlapGroup us k) := by
      by_cases h : k=u.overlapIndex
      · simp [overlapGroup,totalVertices,h]
      · have h' : u.overlapIndex≠k := Ne.symm h
        simp [overlapGroup,totalVertices,h,h']
    simp_rw [he]
    rw [sum_add_distrib,ih]
    have hh : ∑ k ∈ range (bucketCount P), (if k=u.overlapIndex then u.vertices.card else 0) =
        u.vertices.card := by simp [Piece.overlap_in_source_range u]
    rw [hh]
    rfl

theorem overlap_group_selection {P : Finset G} {T : ℕ} (us : List (Piece P T)) :
    ∃ k∈range (bucketCount P),
      totalVertices us≤bucketCount P*totalVertices (overlapGroup us k) := by
  obtain ⟨k,hk,hm⟩ := exists_max_image (range (bucketCount P))
    (fun k => totalVertices (overlapGroup us k))
    ⟨0,mem_range.mpr (by unfold bucketCount; omega)⟩
  refine ⟨k,hk,?_⟩
  rw [←overlap_group_total]
  calc
    _ ≤ ∑ _j ∈ range (bucketCount P), totalVertices (overlapGroup us k) := sum_le_sum hm
    _ = _ := by simp

def edgeUnion {P : Finset G} {T : ℕ} : List (Piece P T) → Finset (G × G)
  | [] => ∅
  | u::us => u.edges ∪ edgeUnion us

def totalEdges {P : Finset G} {T : ℕ} (us : List (Piece P T)) : ℕ :=
  (us.map fun u => u.edges.card).sum

def vertexSquares {P : Finset G} {T : ℕ} (us : List (Piece P T)) : ℕ :=
  (us.map fun u => u.vertices.card^2).sum

theorem edge_union_mem {P : Finset G} {T : ℕ} (us : List (Piece P T)) (p : G × G) :
    p∈edgeUnion us ↔ ∃ u∈us, p∈u.edges := by
  induction us with
  | nil => simp [edgeUnion]
  | cons u us ih =>
    rw [edgeUnion,mem_union,ih]
    constructor
    · rintro (h|⟨v,hv,hp⟩)
      · exact ⟨u,List.mem_cons_self, h⟩
      · exact ⟨v,List.mem_cons_of_mem _ hv,hp⟩
    · rintro ⟨v,hv,hp⟩
      rcases List.mem_cons.mp hv with rfl|hv
      · exact Or.inl hp
      · exact Or.inr ⟨v,hv,hp⟩

theorem edge_union_card {P : Finset G} {T : ℕ} (us : List (Piece P T))
    (h : us.Pairwise (fun u v => Disjoint u.vertices v.vertices)) :
    (edgeUnion us).card=totalEdges us := by
  induction us with
  | nil => simp [edgeUnion,totalEdges]
  | cons u us ih =>
    obtain ⟨hhead,htail⟩ := List.pairwise_cons.mp h
    have hd : Disjoint u.edges (edgeUnion us) := by
      rw [disjoint_left]
      intro p hp hrest
      obtain ⟨v,hv,hpv⟩ := (edge_union_mem us p).mp hrest
      exact (disjoint_left.mp (hhead v hv)) (mem_product.mp (u.edges_sub hp)).1
        (mem_product.mp (v.edges_sub hpv)).1
    rw [edgeUnion,card_union_of_disjoint hd,ih htail]
    try rfl

theorem edge_union_original {P : Finset G} {T : ℕ} (us : List (Piece P T)) :
    edgeUnion us⊆P ×ˢ P := by
  intro p hp
  obtain ⟨u,_,hu⟩ := (edge_union_mem us p).mp hp
  exact (u.original_edge hu).1

theorem edge_union_popular {P : Finset G} {T j k : ℕ} (us : List (Piece P T))
    (h : ∀ u∈us, u.height=j ∧ u.overlapIndex=k) :
    ∀ p∈edgeUnion us, (2^k)^2≤4*(2^j)*SpectrumDifferenceFibers.multiplicity P (p.1-p.2) := by
  intro p hp
  obtain ⟨u,hu,he⟩ := (edge_union_mem us p).mp hp
  have hh := h u hu
  simpa only [hh.1,hh.2] using (u.original_edge he).2

theorem edge_sum_density {P : Finset G} {T j k : ℕ} (us : List (Piece P T))
    (h : ∀ u∈us, u.height=j ∧ u.overlapIndex=k) :
    (2^k)^2*vertexSquares us≤8*(2^j)^2*totalEdges us := by
  induction us with
  | nil => simp [vertexSquares,totalEdges]
  | cons u us ih =>
    have hu := h u List.mem_cons_self
    have hbase : (2^k)^2*u.vertices.card^2≤8*(2^j)^2*u.edges.card := by
      simpa only [hu.1,hu.2] using u.density_bound
    have ht := ih (fun v hv => h v (List.mem_cons_of_mem _ hv))
    change (2^k)^2*(u.vertices.card^2+vertexSquares us)≤
      8*(2^j)^2*(u.edges.card+totalEdges us)
    rw [Nat.mul_add,Nat.mul_add]
    exact Nat.add_le_add hbase ht

/-- Both sums are over the same indexed family, including all
vertices, with no collision of block indices. -/
theorem vertex_cauchy {P : Finset G} {T : ℕ} (us : List (Piece P T)) :
    (totalVertices us)^2≤us.length*vertexSquares us := by
  have h := sum_mul_sq_le_sq_mul_sq (R := ℕ) (univ : Finset (Fin us.length)) 1
    (fun i => us[i].vertices.card)
  have hv : (List.ofFn (fun i : Fin us.length => us[i.val].vertices.card)).sum=totalVertices us := by
    unfold totalVertices
    conv_rhs => rw [←List.ofFn_getElem (xs:=us),List.map_ofFn]
    try rfl
  have hs : (List.ofFn (fun i : Fin us.length => us[i.val].vertices.card^2)).sum=vertexSquares us := by
    unfold vertexSquares
    conv_rhs => rw [←List.ofFn_getElem (xs:=us),List.map_ofFn]
    try rfl
  have hc : (∑ i : Fin us.length, us[i].vertices.card)^2≤
      us.length*(∑ i : Fin us.length, us[i].vertices.card^2) := by simpa using h
  rw [←hv,←hs,List.sum_ofFn,List.sum_ofFn]
  exact hc

theorem aggregate_density {P : Finset G} {T j k : ℕ} (us : List (Piece P T))
    (hd : us.Pairwise (fun u v => Disjoint u.vertices v.vertices))
    (h : ∀ u∈us, u.height=j ∧ u.overlapIndex=k) :
    (2^k)^2*(totalVertices us)^2≤8*(2^j)^2*us.length*(edgeUnion us).card := by
  calc
    _ ≤ (2^k)^2*(us.length*vertexSquares us) := Nat.mul_le_mul_left _ (vertex_cauchy us)
    _ = us.length*((2^k)^2*vertexSquares us) := by ring
    _ ≤ us.length*(8*(2^j)^2*totalEdges us) := Nat.mul_le_mul_left _ (edge_sum_density us h)
    _ = _ := by rw [edge_union_card us hd]; ring

def edgeFiber (H : Finset (G × G)) (d : G) :=
  PopularDifferenceEnergy.fiber H PopularDifferenceEnergy.diff d

def edgeBand (H : Finset (G × G)) (l : ℕ) : Finset G :=
  (H.image PopularDifferenceEnergy.diff).filter fun d => Nat.log 2 (edgeFiber H d).card=l

def bandMass (H : Finset (G × G)) (l : ℕ) :=
  ∑ d ∈ edgeBand H l, (edgeFiber H d).card

theorem edgeFiber_bound (P : Finset G) (H : Finset (G × G)) (hH : H⊆P ×ˢ P) (d : G) :
    (edgeFiber H d).card≤SpectrumDifferenceFibers.multiplicity P d := by
  rw [←ambient_fiber_count P]
  apply card_le_card
  intro p hp
  exact mem_filter.mpr ⟨hH (mem_filter.mp hp).1,(mem_filter.mp hp).2⟩

omit [Fintype G] in
theorem edgeFiber_positive (H : Finset (G × G)) (d : G)
    (hd : d∈H.image PopularDifferenceEnergy.diff) : 0<(edgeFiber H d).card := by
  obtain ⟨p,hp,he⟩ := mem_image.mp hd
  exact card_pos.mpr ⟨p,mem_filter.mpr ⟨hp,he⟩⟩

omit [Fintype G] in
theorem edge_band_bounds (H : Finset (G × G)) (l : ℕ) (d : G)
    (hd : d∈edgeBand H l) :
    2^l≤(edgeFiber H d).card ∧ (edgeFiber H d).card<2^(l+1) := by
  obtain ⟨hm,hl⟩ := mem_filter.mp hd
  exact (Nat.log_eq_iff (Or.inr ⟨(by decide : 1<2),Nat.ne_of_gt (edgeFiber_positive H d hm)⟩)).mp hl

theorem edge_mass_total (P : Finset G) (H : Finset (G × G)) (hH : H⊆P ×ˢ P) :
    ∑ l ∈ range (bucketCount P), bandMass H l=H.card := by
  have hlog (d : G) : Nat.log 2 (edgeFiber H d).card∈range (bucketCount P) :=
    mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right
      ((edgeFiber_bound P H hH d).trans (multiplicity_le_card P d))))
  unfold bandMass edgeBand
  rw [sum_fiberwise_of_maps_to (fun d _ => hlog d) (fun d => (edgeFiber H d).card)]
  exact (card_eq_sum_card_fiberwise (s := H) (t := H.image PopularDifferenceEnergy.diff)
    (f := PopularDifferenceEnergy.diff) (fun p hp => mem_image_of_mem _ hp)).symm

def selectedEdges (H : Finset (G × G)) (l : ℕ) :=
  H.filter fun p => PopularDifferenceEnergy.diff p∈edgeBand H l

omit [Fintype G] in
theorem selected_mass (H : Finset (G × G)) (l : ℕ) :
    (selectedEdges H l).card=bandMass H l := by
  unfold bandMass
  rw [card_eq_sum_card_fiberwise (s := selectedEdges H l) (t := edgeBand H l)
    (f := PopularDifferenceEnergy.diff) (fun p hp => (mem_filter.mp hp).2)]
  apply sum_congr rfl
  intro d hd
  congr 1
  ext p
  simp only [selectedEdges,edgeFiber,PopularDifferenceEnergy.fiber,mem_filter]
  constructor
  · intro hp
    exact ⟨hp.1.1,hp.2⟩
  · intro hp
    exact ⟨⟨hp.1,hp.2.symm ▸ hd⟩,hp.2⟩

/-- Choose a real dyadic family inside the union, with its exact
selected original edges. The full source multiplicity is only an
upper envelope for these retained fibers. -/
theorem common_family (P : Finset G) (H : Finset (G × G)) (hH : H⊆P ×ˢ P) :
    ∃ l∈range (bucketCount P),
      H.card≤bucketCount P*(selectedEdges H l).card ∧
      2^l*(edgeBand H l).card≤(selectedEdges H l).card ∧
      (selectedEdges H l).card≤2^(l+1)*(edgeBand H l).card ∧
      (selectedEdges H l)⊆H ∧
      ∀ d∈edgeBand H l, 2^l≤(edgeFiber H d).card ∧
        (edgeFiber H d).card≤SpectrumDifferenceFibers.multiplicity P d := by
  obtain ⟨l,hl,hm⟩ := exists_max_image (range (bucketCount P)) (bandMass H)
    ⟨0,mem_range.mpr (by unfold bucketCount; omega)⟩
  have hmass : H.card≤bucketCount P*bandMass H l := by
    rw [←edge_mass_total P H hH]
    calc
      _ ≤ ∑ _k ∈ range (bucketCount P), bandMass H l := sum_le_sum hm
      _ = _ := by simp
  refine ⟨l,hl,by rwa [selected_mass],?_,?_,filter_subset _ _,?_⟩
  · rw [selected_mass,bandMass]
    calc
      _ = ∑ _d ∈ edgeBand H l, 2^l := by simp [mul_comm]
      _ ≤ _ := sum_le_sum fun d hd => (edge_band_bounds H l d hd).1
  · rw [selected_mass,bandMass]
    calc
      _ ≤ ∑ _d ∈ edgeBand H l, 2^(l+1) := sum_le_sum fun d hd => (edge_band_bounds H l d hd).2.le
      _ = _ := by simp [mul_comm]
  · intro d hd
    exact ⟨(edge_band_bounds H l d hd).1,edgeFiber_bound P H hH d⟩

/-- A common family obeys the original fourth moment even when its
popularity lower bound is given as a division-free ratio. -/
theorem scaled_fourth_budget (P D : Finset G) (r q : ℕ)
    (h : ∀ d∈D, q^2≤4*r*m P d) :
    q^4*D.card≤16*r^2*E4 P := by
  change q^4*D.card≤16*r^2*(SpectrumFourierMoment.collisions P 2).card
  rw [energy_by_displacement]
  calc
    _ = ∑ _d ∈ D, (q^2)^2 := by rw [sum_const,nsmul_eq_mul]; change q^4*D.card=D.card*(q^2)^2; ring
    _ ≤ ∑ d ∈ D, (4*r*m P d)^2 := sum_le_sum fun d hd => Nat.pow_le_pow_left (h d hd) 2
    _ = ∑ d ∈ D, 16*r^2*(m P d)^2 := by apply sum_congr rfl; intro d _; ring
    _ = 16*r^2*(∑ d ∈ D, m P d^2) := by rw [mul_sum]
    _ ≤ _ := Nat.mul_le_mul_left _ (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _))

/-- Aggregate actual disjoint blocks selected from the robust source,
then recover a nonempty displacement class from their actual edges. -/
theorem robust_common_displacements (P : Finset G) {n ε C D : ℝ} {T : ℕ}
    (hT : 0<T) (he : 0<ε) (hC : 0≤C)
    (hsmall : ε*(penalty T:ℝ)≤1/2)
    (hN : dimensionThreshold ε C T≤n)
    (hp : 0<P.card) (hP : (P.card:ℝ)≤16*n^(3+3*ε))
    (hD : n^3/4≤D)
    (h4 : ∀ Q⊆P, 3*P.card≤5*Q.card →
      D^4/(4096*n^(5+5*ε))≤(E4 Q:ℝ))
    (h8 : (E8 P:ℝ)≤C*n^(15+30*ε)) :
    ∃ us R, Trace P T P us R ∧
    ∃ j∈range (bucketCount P), ∃ k∈range (bucketCount P), ∃ l∈range (bucketCount P),
      let vs := overlapGroup (heightGroup us j) k
      let U := edgeUnion vs
      let F := selectedEdges U l
      let S := edgeBand U l
      vs.Pairwise (fun u v => Disjoint u.vertices v.vertices) ∧
      P.card<5*(bucketCount P)^2*totalVertices vs ∧
      (2^k)^2*(totalVertices vs)^2≤8*(2^j)^2*vs.length*U.card ∧
      U.card≤bucketCount P*F.card ∧
      2^l*S.card≤F.card ∧ F.card≤2^(l+1)*S.card ∧
      S.Nonempty ∧ F⊆U ∧ U⊆P ×ˢ P ∧
      (2^k)^4*S.card≤16*(2^j)^2*E4 P ∧
      ∀ d∈S, 2^l≤(edgeFiber U d).card ∧
        (2^k)^2≤4*(2^j)*m P d := by
  obtain ⟨us,R,H,j,hj,hpair,hcover,_⟩ :=
    robust_common_height P hT he hC hsmall hN hp hP hD h4 h8
  let ws := heightGroup us j
  obtain ⟨k,hk,hm⟩ := overlap_group_selection ws
  let vs := overlapGroup ws k
  have hV : P.card<5*(bucketCount P)^2*totalVertices vs := by
    apply hcover.trans_le
    calc
      _ ≤ (5*bucketCount P)*(bucketCount P*totalVertices vs) :=
        Nat.mul_le_mul_left _ hm
      _ = _ := by ring
  have hPair : vs.Pairwise (fun u v => Disjoint u.vertices v.vertices) :=
    hpair.sublist List.filter_sublist
  have hkeys : ∀ u∈vs, u.height=j ∧ u.overlapIndex=k := by
    intro u hu
    have hk' := List.mem_filter.mp hu
    have hj' := List.mem_filter.mp hk'.1
    exact ⟨by simpa using hj'.2,by simpa using hk'.2⟩
  let U := edgeUnion vs
  have hU := edge_union_original vs
  have hpop := edge_union_popular vs hkeys
  have hden := aggregate_density vs hPair hkeys
  obtain ⟨l,hl,hMass,hLower,hUpper,hF,hdf⟩ := common_family P U hU
  have hS : (edgeBand U l).Nonempty := by
    apply card_pos.mp
    by_contra! hz
    have hz' : (edgeBand U l).card=0 := by omega
    rw [hz',mul_zero] at hUpper
    have hFzero : (selectedEdges U l).card=0 := by omega
    rw [hFzero,mul_zero] at hMass
    have hUzero : U.card=0 := by omega
    change (2^k)^2*(totalVertices vs)^2≤8*(2^j)^2*vs.length*U.card at hden
    rw [hUzero,mul_zero] at hden
    have hVpos : 0<totalVertices vs := by
      by_contra! hzero
      have hz : totalVertices vs=0 := by omega
      rw [hz,mul_zero] at hV
      omega
    exact (Nat.not_le_of_lt (Nat.mul_pos (Nat.pow_pos (Nat.pow_pos (by decide : 0<2))) (Nat.pow_pos hVpos))) hden
  have hpopD : ∀ d∈edgeBand U l, (2^k)^2≤4*(2^j)*m P d := by
    intro d hd
    obtain ⟨p,hp,he⟩ := mem_image.mp (mem_filter.mp hd).1
    have h := hpop p hp
    change p.1-p.2=d at he
    rwa [he] at h
  exact ⟨us,R,H,j,hj,k,hk,l,hl,hPair,hV,hden,hMass,hLower,hUpper,hS,hF,hU,
    scaled_fourth_budget P _ (2^j) (2^k) hpopD,
    fun d hd => ⟨(hdf d hd).1,hpopD d hd⟩⟩

#print axioms robust_common_displacements
#print axioms scaled_fourth_budget
#print axioms edge_union_card
#print axioms aggregate_density
#print axioms edge_mass_total
#print axioms common_family
end SpectrumCommonDisplacements

import SpectrumDenseSelectedBlocks

/-! The direct mixed-energy loss for the entire original spectrum is
not the small loss required in Bateman–Katz §6.10. Return to the actual
block graph: count common first endpoints, recover two endpoints in the
same original block, and charge the recovered differences against the
capacity of the block products rather than the full spectrum product. -/
noncomputable section
open scoped Classical BigOperators
open Finset SpectrumDifferenceFibers SpectrumCommonAnchors SpectrumOverlapBand
open SpectrumRecoveredScale SpectrumComity SpectrumHeightOrbit SpectrumOrbitBudget
open SpectrumTerminalScale SpectrumDenseBlock SpectrumDisjointBlocks SpectrumBlockScale
open SpectrumCommonDisplacements SpectrumQuantitativeTrace SpectrumTrimmedOrbit SpectrumTrimmedFamily
open SpectrumDenseSelectedBlocks
namespace SpectrumLocalComity
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

abbrev diff := (PopularDifferenceEnergy.diff : G × G → G)
def labels (H : Finset (G × G)) := H.image diff
def graphAnchor (P : Finset G) (H : Finset (G × G)) (d : G) :=
  P.filter fun a => (a,a-d)∈H
def row (P : Finset G) (H : Finset (G × G)) (a : G) :=
  P.filter fun b => (a,b)∈H
def graphCommon (P : Finset G) (H : Finset (G × G)) (d e : G) :=
  graphAnchor P H d ∩ graphAnchor P H e
def graphOffsets (P : Finset G) (H : Finset (G × G)) (a : G) :=
  (labels H).filter fun d => a∈graphAnchor P H d

omit [Fintype G] in
theorem anchor_card (P : Finset G) (H : Finset (G × G)) (hH : H⊆P ×ˢ P) (d : G) :
    (graphAnchor P H d).card=(edgeFiber H d).card := by
  symm
  apply card_bij (fun p _ => p.1)
  · intro p hp
    obtain ⟨hp,he⟩ := mem_filter.mp hp
    have ha := (mem_product.mp (hH hp)).1
    change p.1-p.2=d at he
    have he' : p.1-d=p.2 := by rw [←he,sub_sub_cancel]
    exact mem_filter.mpr ⟨ha,by rwa [he']⟩
  · intro a ha b hb h
    have he := (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm
    change a.1-a.2=b.1-b.2 at he
    rw [h] at he
    exact Prod.ext h (sub_right_inj.mp he)
  · intro a ha
    refine ⟨(a,a-d),mem_filter.mpr ⟨(mem_filter.mp ha).2,?_⟩,rfl⟩
    exact sub_sub_cancel _ _

omit [Fintype G] in
theorem row_offsets_card (P : Finset G) (H : Finset (G × G)) (hH : H⊆P ×ˢ P)
    (a : G) (ha : a∈P) :
    (graphOffsets P H a).card=(row P H a).card := by
  symm
  apply card_bij (fun b _ => a-b)
  · intro b hb
    have hp := (mem_filter.mp hb).2
    refine mem_filter.mpr ⟨mem_image.mpr ⟨(a,b),hp,rfl⟩,mem_filter.mpr ⟨ha,?_⟩⟩
    rwa [sub_sub_cancel]
  · intro b _ c _ h
    exact sub_right_inj.mp h
  · intro d hd
    have hh := (mem_filter.mp (mem_filter.mp hd).2).2
    exact ⟨a-d,mem_filter.mpr ⟨(mem_product.mp (hH hh)).2,hh⟩,sub_sub_cancel _ _⟩

omit [AddCommGroup G] [Fintype G] in
theorem row_total (P : Finset G) (H : Finset (G × G)) (hH : H⊆P ×ˢ P) :
    H.card=∑ a∈P,(row P H a).card := by
  rw [card_eq_sum_card_fiberwise (s:=H) (t:=P) (f:=Prod.fst)
    (fun p hp => (mem_product.mp (hH hp)).1)]
  apply sum_congr rfl
  intro a ha
  apply card_bij (fun p _ => p.2)
  · intro p hp
    obtain ⟨hp,he⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨(mem_product.mp (hH hp)).2,by rwa [←he]⟩
  · intro a' ha' b' hb' he
    exact Prod.ext ((mem_filter.mp ha').2.trans (mem_filter.mp hb').2.symm) he
  · intro b hb
    exact ⟨(a,b),mem_filter.mpr ⟨(mem_filter.mp hb).2,rfl⟩,rfl⟩

def overlap (P : Finset G) (H : Finset (G × G)) :=
  ∑ d∈labels H, ∑ e∈labels H,(graphCommon P H d e).card
def offMass (P : Finset G) (H : Finset (G × G)) :=
  ∑ d∈labels H, ∑ e∈(labels H).erase d,(graphCommon P H d e).card

omit [Fintype G] in
theorem common_indicator (P : Finset G) (H : Finset (G × G)) (d e : G) :
    (graphCommon P H d e).card=
      ∑ a∈P, (if a∈graphAnchor P H d ∧ a∈graphAnchor P H e then 1 else 0 : ℕ) := by
  rw [card_eq_sum_ones,←sum_filter]
  congr 1
  ext a
  simp [graphCommon,graphAnchor,and_assoc,and_left_comm]

omit [Fintype G] in
theorem offset_indicator (P : Finset G) (H : Finset (G × G)) (a : G) :
    (graphOffsets P H a).card=∑ d∈labels H, (if a∈graphAnchor P H d then 1 else 0 : ℕ) := by
  rw [card_eq_sum_ones,←sum_filter]
  rfl

omit [Fintype G] in
theorem overlap_exact (P : Finset G) (H : Finset (G × G)) (hH : H⊆P ×ˢ P) :
    overlap P H=∑ a∈P,(row P H a).card^2 := by
  unfold overlap
  simp_rw [common_indicator]
  calc
    _ = ∑ d∈labels H, ∑ a∈P, ∑ e∈labels H,
        (if a∈graphAnchor P H d ∧ a∈graphAnchor P H e then 1 else 0 : ℕ) := by
      apply sum_congr rfl
      intro d _
      exact sum_comm
    _ = ∑ a∈P, ∑ d∈labels H, ∑ e∈labels H,
        (if a∈graphAnchor P H d ∧ a∈graphAnchor P H e then 1 else 0 : ℕ) := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro a ha
      rw [←row_offsets_card P H hH a ha,offset_indicator,pow_two,sum_mul_sum]
      apply sum_congr rfl
      intro d _
      apply sum_congr rfl
      intro e _
      by_cases hd : a∈graphAnchor P H d <;> by_cases he : a∈graphAnchor P H e <;>
        simp [hd,he]

omit [Fintype G] in
theorem diagonal_exact (P : Finset G) (H : Finset (G × G)) (hH : H⊆P ×ˢ P) :
    ∑ d∈labels H,(graphCommon P H d d).card=H.card := by
  rw [card_eq_sum_card_fiberwise (s:=H) (t:=labels H) (f:=diff)
    (fun p hp => mem_image_of_mem _ hp)]
  apply sum_congr rfl
  intro d _
  simpa [graphCommon,edgeFiber,PopularDifferenceEnergy.fiber] using anchor_card P H hH d

theorem overlap_split (P : Finset G) (H : Finset (G × G)) (hH : H⊆P ×ˢ P) :
    offMass P H+H.card=overlap P H := by
  rw [←diagonal_exact P H hH]
  unfold offMass overlap
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro d hd
  exact sum_erase_add _ _ hd

theorem overlap_lower (P : Finset G) (H : Finset (G × G)) (hH : H⊆P ×ˢ P) :
    H.card^2≤P.card*(offMass P H+H.card) := by
  rw [overlap_split P H hH,overlap_exact P H hH,row_total P H hH]
  simpa using sum_mul_sq_le_sq_mul_sq (R:=ℕ) P 1 (fun a => (row P H a).card)

/-- When the graph is large enough, the diagonal costs at most half
of the shared-anchor lower bound. -/
theorem off_mass_floor (P : Finset G) (H : Finset (G × G))
    (hH : H⊆P ×ˢ P) (hbig : 2*P.card≤H.card) :
    H.card^2≤2*P.card*offMass P H := by
  have h := overlap_lower P H hH
  rw [Nat.mul_add] at h
  have hh : 2*(P.card*H.card)≤H.card^2 := by
    calc
      _ = (2*P.card)*H.card := by ring
      _ ≤ H.card*H.card := Nat.mul_le_mul_right _ hbig
      _ = _ := by ring
  have hgoal : H.card^2≤2*(P.card*offMass P H) := by omega
  simpa only [mul_assoc] using hgoal

def count (P : Finset G) (H : Finset (G × G)) (p : G × G) :=
  (graphCommon P H p.1 p.2).card
def distinctPairs (H : Finset (G × G)) :=
  (labels H ×ˢ labels H).filter fun p => p.1≠p.2
def positivePairs (P : Finset G) (H : Finset (G × G)) :=
  (distinctPairs H).filter fun p => 0<count P H p
def overlapClass (P : Finset G) (H : Finset (G × G)) (k : ℕ) :=
  (positivePairs P H).filter fun p => Nat.log 2 (count P H p)=k
def classMass (P : Finset G) (H : Finset (G × G)) (k : ℕ) :=
  ∑ p∈overlapClass P H k,count P H p

omit [Fintype G] in
theorem distinct_mass (P : Finset G) (H : Finset (G × G)) :
    offMass P H=∑ p∈distinctPairs H,count P H p := by
  rw [distinctPairs,sum_filter,sum_product]
  unfold offMass
  apply sum_congr rfl
  intro d _
  rw [←sum_filter]
  have h : (labels H).erase d=(labels H).filter (fun e => d≠e) := by
    ext e
    simp [ne_comm,and_comm]
  rw [h]
  rfl

omit [Fintype G] in
theorem positive_mass (P : Finset G) (H : Finset (G × G)) :
    ∑ p∈positivePairs P H,count P H p=offMass P H := by
  rw [distinct_mass]
  apply sum_subset (filter_subset _ _)
  intro p hp hnot
  have h : ¬0<count P H p := fun h => hnot (mem_filter.mpr ⟨hp,h⟩)
  omega

omit [Fintype G] in
theorem count_le (P : Finset G) (H : Finset (G × G)) (p : G × G) :
    count P H p≤P.card :=
  card_le_card (inter_subset_left.trans (filter_subset _ _))

theorem class_mass_total (P : Finset G) (H : Finset (G × G)) :
    ∑ k∈range (bucketCount P),classMass P H k=offMass P H := by
  rw [←positive_mass]
  unfold classMass overlapClass
  exact sum_fiberwise_of_maps_to
    (fun p _ => mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (count_le P H p))))
    (count P H)

omit [Fintype G] in
theorem class_bounds (P : Finset G) (H : Finset (G × G)) (k : ℕ) (p : G × G)
    (hp : p∈overlapClass P H k) :
    p∈labels H ×ˢ labels H ∧ p.1≠p.2 ∧ 2^k≤count P H p ∧ count P H p<2^(k+1) := by
  obtain ⟨hp,hlog⟩ := mem_filter.mp hp
  obtain ⟨hp,hpos⟩ := mem_filter.mp hp
  obtain ⟨hp,hne⟩ := mem_filter.mp hp
  have h := (Nat.log_eq_iff (Or.inr ⟨(by decide : 1<2),Nat.ne_of_gt hpos⟩)).1 hlog
  exact ⟨hp,hne,h.1,h.2⟩

theorem select_class (P : Finset G) (H : Finset (G × G)) :
    ∃ k∈range (bucketCount P),
      offMass P H≤bucketCount P*2^(k+1)*(overlapClass P H k).card := by
  obtain ⟨k,hk,hm⟩ := exists_max_image (range (bucketCount P)) (classMass P H)
    ⟨0,mem_range.mpr (by unfold bucketCount; omega)⟩
  have h : offMass P H≤bucketCount P*classMass P H k := by
    rw [←class_mass_total]
    calc
      _ ≤ ∑ _j∈range (bucketCount P),classMass P H k := sum_le_sum hm
      _ = _ := by simp
  refine ⟨k,hk,h.trans ?_⟩
  rw [mul_assoc]
  apply Nat.mul_le_mul_left
  unfold classMass
  calc
    _ ≤ ∑ _p∈overlapClass P H k,2^(k+1) :=
      sum_le_sum fun p hp => (class_bounds P H k p hp).2.2.2.le
    _ = _ := by simp [mul_comm]

/-- The recovered endpoint pair must lie in one of the original
block products, not just in the full spectrum product. -/
def pairUnion : List (Finset G) → Finset (G × G)
  | [] => ∅
  | B::bs => B ×ˢ B ∪ pairUnion bs

omit [AddCommGroup G] [Fintype G] in
theorem pair_union_mem (bs : List (Finset G)) (p : G × G) :
    p∈pairUnion bs ↔ ∃ B∈bs, p.1∈B ∧ p.2∈B := by
  induction bs with
  | nil => simp [pairUnion]
  | cons B bs ih =>
    rw [pairUnion,mem_union,mem_product,ih]
    constructor
    · rintro (h|⟨C,hC,hp⟩)
      · exact ⟨B,List.mem_cons_self,h⟩
      · exact ⟨C,List.mem_cons_of_mem _ hC,hp⟩
    · rintro ⟨C,hC,hp⟩
      rcases List.mem_cons.mp hC with rfl|hC
      · exact Or.inl hp
      · exact Or.inr ⟨C,hC,hp⟩

omit [AddCommGroup G] [Fintype G] in
theorem pair_capacity (bs : List (Finset G)) (s : ℕ)
    (h : ∀ B∈bs,B.card=s) :
    (pairUnion bs).card≤bs.length*s^2 := by
  induction bs with
  | nil => simp [pairUnion]
  | cons B bs ih =>
    have hm := ih (fun C hc => h C (List.mem_cons_of_mem _ hc))
    rw [pairUnion]
    calc
      _ ≤ (B ×ˢ B).card+(pairUnion bs).card := card_union_le _ _
      _ ≤ s^2+bs.length*s^2 := by
        rw [card_product,h B List.mem_cons_self,←pow_two]
        exact Nat.add_le_add_left hm _
      _ = _ := by simp [Nat.add_mul,add_comm]

omit [AddCommGroup G] [Fintype G] in
theorem same_block (bs : List (Finset G))
    (h : bs.Pairwise fun B C => Disjoint B C) {a b c : G}
    (hb : (a,b)∈pairUnion bs) (hc : (a,c)∈pairUnion bs) :
    (c,b)∈pairUnion bs := by
  induction bs with
  | nil => simp [pairUnion] at hb
  | cons B bs ih =>
    obtain ⟨hhead,htail⟩ := List.pairwise_cons.mp h
    rw [pairUnion,mem_union] at hb hc
    rw [pairUnion,mem_union]
    rcases hb with hb|hb <;> rcases hc with hc|hc
    · exact Or.inl (mem_product.mpr ⟨(mem_product.mp hc).2,(mem_product.mp hb).2⟩)
    · obtain ⟨C,hC,ha,_⟩ := (pair_union_mem bs (a,c)).mp hc
      exact False.elim ((disjoint_left.mp (hhead C hC)) (mem_product.mp hb).1 ha)
    · obtain ⟨C,hC,ha,_⟩ := (pair_union_mem bs (a,b)).mp hb
      exact False.elim ((disjoint_left.mp (hhead C hC)) (mem_product.mp hc).1 ha)
    · exact Or.inr (ih htail hb hc)

omit [Fintype G] in
theorem shared_local_fiber (P : Finset G) (H : Finset (G × G))
    (bs : List (Finset G)) (hd : bs.Pairwise fun B C => Disjoint B C)
    (hH : H⊆pairUnion bs) (d e : G) :
    (graphCommon P H d e).card≤(edgeFiber (pairUnion bs) (d-e)).card := by
  rw [←Fintype.card_coe (graphCommon P H d e),←Fintype.card_coe (edgeFiber (pairUnion bs) (d-e))]
  let f := fun a : ↥(graphCommon P H d e) =>
    (⟨((a:G)-e,(a:G)-d),mem_filter.mpr ⟨
      same_block bs hd
        (hH (mem_filter.mp (mem_inter.mp a.property).1).2)
        (hH (mem_filter.mp (mem_inter.mp a.property).2).2),by
          change ((a:G)-e)-((a:G)-d)=d-e
          abel⟩⟩ : ↥(edgeFiber (pairUnion bs) (d-e)))
  apply Fintype.card_le_of_injective f
  intro a b h
  apply Subtype.ext
  have he := congrArg (fun p : ↥(edgeFiber (pairUnion bs) (d-e)) => p.1.1) h
  change (a:G)-e=(b:G)-e at he
  exact sub_left_inj.mp he

omit [Fintype G] in
/-- Every recovered difference charges a fiber of the union of block
products. Counting distinct fibers prevents repeated pair labels from
creating extra capacity. -/
theorem local_image_capacity (P : Finset G) (H : Finset (G × G))
    (bs : List (Finset G)) (hd : bs.Pairwise fun B C => Disjoint B C)
    (hH : H⊆pairUnion bs) (k : ℕ) :
    2^k*((overlapClass P H k).image diff).card≤(pairUnion bs).card := by
  let S := (overlapClass P H k).image diff
  let W := pairUnion bs
  have hpop : ∀ d∈S, 2^k≤(edgeFiber W d).card := by
    intro d hd'
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hd'
    exact (class_bounds P H k p hp).2.2.1.trans (shared_local_fiber P H bs hd hH p.1 p.2)
  have hsub : S⊆W.image diff := by
    intro d hd'
    obtain ⟨p,hp⟩ := card_pos.mp (Nat.lt_of_lt_of_le (Nat.pow_pos (by decide : 0<2)) (hpop d hd'))
    exact mem_image.mpr ⟨p,(mem_filter.mp hp).1,(mem_filter.mp hp).2⟩
  calc
    _ = ∑ _d∈S,2^k := by simp [S,mul_comm]
    _ ≤ ∑ d∈S,(edgeFiber W d).card := sum_le_sum hpop
    _ ≤ ∑ d∈W.image diff,(edgeFiber W d).card :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
    _ = _ := (card_eq_sum_card_fiberwise (s:=W) (t:=W.image diff) (f:=diff)
      (fun p hp => mem_image_of_mem _ hp)).symm

/-- Reuse the prior eight-address lift on the actual graph labels;
the overlap class is a subset, not the full original band. -/
theorem recovered_image_bound (P : Finset G) (H : Finset (G × G)) (k t : ℕ)
    (hpop : ∀ d∈labels H,t≤m P d) :
    t^4*(overlapClass P H k).card^2≤
      ((overlapClass P H k).image diff).card*E8 P := by
  let S := overlapClass P H k
  let D := labels H
  have hsub : S⊆D ×ˢ D := fun p hp => (class_bounds P H k p hp).1
  have hD : ∀ d∈D,t≤(edgeFiber (P ×ˢ P) d).card := by
    intro d hd
    rw [edgeFiber,ambient_fiber_count]
    exact hpop d hd
  have hl := PopularDifferenceEnergy.lift_energy P D hD
  rw [PopularDifferenceEnergy.energy8_eq_sum,←sum_energy_match] at hl
  have hmon : (PopularDifferenceEnergy.collisions S diff).card≤PopularDifferenceEnergy.energy4 D := by
    apply card_le_card
    intro q hq
    obtain ⟨hmem,he⟩ := mem_filter.mp hq
    obtain ⟨h1,h2⟩ := mem_product.mp hmem
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hsub h1,hsub h2⟩,he⟩
  have hc := image_collision S
  calc
    _ ≤ t^4*((S.image diff).card*(PopularDifferenceEnergy.collisions S diff).card) :=
      Nat.mul_le_mul_left _ hc
    _ = (S.image diff).card*((PopularDifferenceEnergy.collisions S diff).card*t^4) := by ring
    _ ≤ (S.image diff).card*(PopularDifferenceEnergy.energy4 D*t^4) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hmon)
    _ ≤ _ := Nat.mul_le_mul_left _ hl

/-- The local capacity gives the actual class-height obstruction
behind the second comity step of Theorem 6.10. -/
theorem comity_capacity (P : Finset G) (H : Finset (G × G))
    (bs : List (Finset G)) (hd : bs.Pairwise fun B C => Disjoint B C)
    (hH : H⊆pairUnion bs) (t s : ℕ)
    (hpop : ∀ d∈labels H,t≤m P d) (hsize : ∀ B∈bs,B.card=s) :
    ∃ k∈range (bucketCount P),
      offMass P H≤bucketCount P*2^(k+1)*(overlapClass P H k).card ∧
      t^4*(offMass P H)^2≤
        4*(bucketCount P)^2*2^k*(bs.length*s^2)*E8 P := by
  obtain ⟨k,hk,hm⟩ := select_class P H
  let S := overlapClass P H k
  let q := (2:ℕ)^k
  let J := bucketCount P
  let V := bs.length*s^2
  have hq : 0<q := Nat.pow_pos (by decide)
  have hmass : offMass P H≤(2*J*q)*S.card := by
    simpa [q,J,S,pow_succ,mul_assoc,mul_comm,mul_left_comm] using hm
  have hcap : q*(S.image diff).card≤V :=
    (local_image_capacity P H bs hd hH k).trans (pair_capacity bs s hsize)
  have hE := recovered_image_bound P H k t hpop
  have hh : q*(t^4*(offMass P H)^2)≤q*(4*J^2*q*V*E8 P) := by
    calc
      _ ≤ q*(t^4*((2*J*q)*S.card)^2) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hmass 2))
      _ = (4*J^2*q^2)*(q*(t^4*S.card^2)) := by ring
      _ ≤ (4*J^2*q^2)*(q*((S.image diff).card*E8 P)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hE)
      _ = (4*J^2*q^2)*((q*(S.image diff).card)*E8 P) := by ring
      _ ≤ (4*J^2*q^2)*(V*E8 P) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hcap)
      _ = _ := by ring
  exact ⟨k,hk,hm,Nat.le_of_mul_le_mul_left hh hq⟩

/-- Express the obstruction directly in the graph mass. A positive
lower bound at the source scale for this ratio forces a substantial
local overlap height. -/
theorem large_graph_height (P : Finset G) (H : Finset (G × G))
    (bs : List (Finset G)) (hd : bs.Pairwise fun B C => Disjoint B C)
    (hH : H⊆pairUnion bs) (hHP : H⊆P ×ˢ P) (hbig : 2*P.card≤H.card)
    (t s : ℕ) (hpop : ∀ d∈labels H,t≤m P d) (hsize : ∀ B∈bs,B.card=s) :
    ∃ k∈range (bucketCount P),
      offMass P H≤bucketCount P*2^(k+1)*(overlapClass P H k).card ∧
      t^4*H.card^4≤16*(bucketCount P)^2*2^k*P.card^2*(bs.length*s^2)*E8 P := by
  obtain ⟨k,hk,hm,hcap⟩ := comity_capacity P H bs hd hH t s hpop hsize
  have hfloor := off_mass_floor P H hHP hbig
  refine ⟨k,hk,hm,?_⟩
  calc
    _ = t^4*(H.card^2)^2 := by ring
    _ ≤ t^4*(2*P.card*offMass P H)^2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hfloor 2)
    _ = (4*P.card^2)*(t^4*(offMass P H)^2) := by ring
    _ ≤ (4*P.card^2)*(4*(bucketCount P)^2*2^k*(bs.length*s^2)*E8 P) :=
      Nat.mul_le_mul_left _ hcap
    _ = _ := by ring

/-- Return to the actual common-height selected graph, before
per-block density pruning removes some fibers. Removing the zero
fiber changes no nonzero displacement witness. -/
theorem source_local_comity {P : Finset G} {T : ℕ} {n ε C U : ℝ}
    (hT : 24≤T) (hn : 1≤n) (he : 0<ε) (hC : 0≤C) (hU : 0≤U)
    (hp : 0<P.card) (hP : (P.card:ℝ)≤16*n^(3+3*ε))
    (hsmall : ε*(5*(charge T:ℝ)+66)≤1/2)
    (hN : diagonalThreshold T ε C U≤n)
    {us : List (TrimmedPiece P T n ε C U)} {R : Finset G}
    (trace : TrimTrace P T n ε C U P us R) :
    ∃ j∈range (bucketCount P), ∃ l∈range (bucketCount P), ∃ k∈range (bucketCount P),
      let ws := trimHeightGroup us j
      let W := trimEdgeUnion ws
      let F := selectedEdges W l
      let H := offEdges F
      let bs := ws.map fun u => u.vertices
      let s := targetSize n ε C T j
      2*P.card<F.card ∧ F.card≤2*H.card ∧
      P.card<5*bucketCount P*(ws.length*s) ∧
      (retainedConstant ε C T)^4*(P.card:ℝ)*(s:ℝ)<
        80*coefficient ε C U*factor P n ε T*(bucketCount P:ℝ)^2*(F.card:ℝ) ∧
      retainedConstant ε C T*n^(4-(charge T+6:ℝ)*ε)≤
        1024*(binConstant ε)^3*(2:ℝ)^j*(s:ℝ) ∧
      F.card≤2^(l+1)*(edgeBand W l).card ∧
      ((2:ℝ)^j*(retainedConstant ε C T)^4)^2*((edgeBand W l).card:ℝ)≤
        (4*coefficient ε C U*factor P n ε T)^2*(E4 P:ℝ) ∧
      bs.Pairwise (fun B C => Disjoint B C) ∧
      H⊆P ×ˢ P ∧ H⊆pairUnion bs ∧
      (pairUnion bs).card≤ws.length*s^2 ∧
      H.card^2≤P.card*(offMass P H+H.card) ∧
      offMass P H≤bucketCount P*2^(k+1)*(overlapClass P H k).card ∧
      (2^l)^4*(offMass P H)^2≤
        4*(bucketCount P)^2*2^k*(ws.length*s^2)*E8 P ∧
      ∀ d∈labels H, d≠0 ∧ 2^l≤m P d := by
  obtain ⟨j,hj,l,hl,hpair,hcover,hs,hcard,hW,hF,hMass,hLower,hUpper,hS,hfloor,
    hsize,hscaled,hbudget,hbudget',hpop⟩ :=
    common_height_family he (by linarith : 0<n) hC hU trace
  let ws := trimHeightGroup us j
  let W := trimEdgeUnion ws
  let F := selectedEdges W l
  let H := offEdges F
  let bs := ws.map fun u => u.vertices
  let s := targetSize n ε C T j
  have hmargin := diagonal_eventually P (by omega : 0<T) hn he hC hU hp hP hj
    hsize (diagonal_exponent_gate hT he hsmall) hN
  have hA := binConstant_pos he
  have hc : 0≤coefficient ε C U := by unfold coefficient; positivity
  have hf : 0≤factor P n ε T := by unfold factor; positivity
  have hbig := source_diagonal_margin hc hf hfloor hmargin
  have hFP : F⊆P ×ˢ P := hF.trans hW
  have hHF : H⊆F := filter_subset _ _
  have hHP := hHF.trans hFP
  have hnonzero := nonzero_mass P F hFP hbig.le
  have hbpair : bs.Pairwise (fun B C => Disjoint B C) := by
    change (ws.map fun u => u.vertices).Pairwise _
    exact List.pairwise_map.mpr hpair
  have hbs : ∀ B∈bs,B.card=s := by
    intro B hB
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hB
    have heq : u.parent.height=j := by simpa using (List.mem_filter.mp hu).2
    simpa only [heq] using u.size_eq
  have hHbs : H⊆pairUnion bs := by
    intro p hp'
    have hW' : p∈W := hF (hHF hp')
    obtain ⟨u,hu,he'⟩ := (union_mem ws p).mp hW'
    exact (pair_union_mem bs p).mpr ⟨u.vertices,List.mem_map.mpr ⟨u,hu,rfl⟩,
      mem_product.mp (u.edge_endpoints he')⟩
  have hpop' : ∀ d∈labels H,d≠0 ∧ 2^l≤m P d := by
    intro d hd'
    obtain ⟨p,hp',rfl⟩ := mem_image.mp hd'
    obtain ⟨hpF,hne⟩ := mem_filter.mp hp'
    have hband := (mem_filter.mp hpF).2
    have hfib := hpop _ hband
    exact ⟨sub_ne_zero.mpr hne,hfib.1.trans hfib.2.1⟩
  obtain ⟨k,hk,hm,hcap⟩ :=
    comity_capacity P H bs hbpair hHbs (2^l) s (fun d hd' => (hpop' d hd').2) hbs
  refine ⟨j,hj,l,hl,k,hk,hbig,hnonzero,hcover,hfloor,hsize,hUpper,hbudget',hbpair,hHP,hHbs,?_,
    overlap_lower P H hHP,hm,?_,hpop'⟩
  · simpa [bs] using pair_capacity bs s hbs
  · simpa [bs] using hcap

#print axioms row_total
#print axioms overlap_exact
#print axioms overlap_lower
#print axioms off_mass_floor
#print axioms select_class
#print axioms same_block
#print axioms shared_local_fiber
#print axioms local_image_capacity
#print axioms recovered_image_bound
#print axioms comity_capacity
#print axioms large_graph_height
#print axioms source_local_comity
end SpectrumLocalComity

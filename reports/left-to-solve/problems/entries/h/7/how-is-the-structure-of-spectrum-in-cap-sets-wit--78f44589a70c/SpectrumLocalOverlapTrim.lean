import SpectrumComityScale

/-! Keep the actual (block, ordered label pair, common anchor) witnesses.
Discard local intersections thin in either original fiber, choose one
dyadic local height, then retain the original blocks having a substantial
share of that mass. All counts use the same graph and original blocks. -/
noncomputable section
open scoped Classical BigOperators
open Finset SpectrumDifferenceFibers SpectrumCommonAnchors SpectrumOverlapBand
open SpectrumRecoveredScale SpectrumComity SpectrumHeightOrbit SpectrumOrbitBudget
open SpectrumTerminalScale SpectrumDenseBlock SpectrumDisjointBlocks SpectrumBlockScale
open SpectrumCommonDisplacements SpectrumQuantitativeTrace SpectrumTrimmedOrbit SpectrumTrimmedFamily
open SpectrumDenseSelectedBlocks SpectrumLocalComity SpectrumComityScale
namespace SpectrumLocalOverlapTrim
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

def anchorSize (P : Finset G) (H : Finset (G × G)) (B : Finset G) (d : G) :=
  (graphAnchor P H d∩B).card
def commonSize (P : Finset G) (H : Finset (G × G)) (B : Finset G) (p : G × G) :=
  (graphCommon P H p.1 p.2∩B).card

def substantial (P : Finset G) (H : Finset (G × G)) (R : ℕ) (B : Finset G) (p : G × G) : Prop :=
  0<commonSize P H B p ∧
  anchorSize P H B p.1≤R*commonSize P H B p ∧
  anchorSize P H B p.2≤R*commonSize P H B p

def goodWeight (P : Finset G) (H : Finset (G × G)) (R : ℕ) (B : Finset G) (p : G × G) :=
  if substantial P H R B p then commonSize P H B p else 0
def badWeight (P : Finset G) (H : Finset (G × G)) (R : ℕ) (B : Finset G) (p : G × G) :=
  if substantial P H R B p then 0 else commonSize P H B p

def goodMass (P : Finset G) (H S : Finset (G × G)) (R : ℕ) (B : Finset G) :=
  ∑ p∈S,goodWeight P H R B p
def badMass (P : Finset G) (H S : Finset (G × G)) (R : ℕ) (B : Finset G) :=
  ∑ p∈S,badWeight P H R B p

def localClass (P : Finset G) (H S : Finset (G × G)) (R k : ℕ) (B : Finset G) :=
  S.filter fun p => substantial P H R B p ∧ Nat.log 2 (commonSize P H B p)=k

def localClassMass (P : Finset G) (H S : Finset (G × G)) (R k : ℕ) (B : Finset G) :=
  ∑ p∈localClass P H S R k B,commonSize P H B p

def total (w : Finset G → ℕ) (bs : List (Finset G)) := (bs.map w).sum

section ListMass
variable {A : Type*}
theorem map_sum_le (xs : List A) (f g : A → ℕ) (h : ∀ a∈xs,f a≤g a) :
    (xs.map f).sum≤(xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons u us ih =>
    simp only [List.map_cons,List.sum_cons]
    exact Nat.add_le_add (h u List.mem_cons_self) (ih (fun a ha => h a (List.mem_cons_of_mem _ ha)))

theorem map_sum_mul (xs : List A) (f : A → ℕ) (r : ℕ) :
    (xs.map fun a => r*f a).sum=r*(xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons u us ih =>
    simp only [List.map_cons,List.sum_cons,ih,Nat.mul_add]

theorem map_sum_add (xs : List A) (f g : A → ℕ) :
    (xs.map fun a => f a+g a).sum=(xs.map f).sum+(xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons u us ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    omega

theorem swap_sums {D : Type*} (S : Finset D) (xs : List A) (w : A → D → ℕ) :
    (∑ p∈S,(xs.map fun B => w B p).sum)=(xs.map fun B => ∑ p∈S,w B p).sum := by
  induction xs with
  | nil => simp
  | cons B bs ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [sum_add_distrib,ih]

end ListMass

theorem anchor_in_blocks (P : Finset G) (H : Finset (G × G)) (bs : List (Finset G))
    (hH : H⊆pairUnion bs) (d : G) :
    graphAnchor P H d⊆vertexUnion bs := by
  intro a ha
  have hp := hH (mem_filter.mp ha).2
  obtain ⟨B,hB,ha',_⟩ := (pair_union_mem bs (a,a-d)).mp hp
  exact (vertex_union_mem bs a).mpr ⟨B,hB,ha'⟩

theorem anchor_split (P : Finset G) (H : Finset (G × G)) (bs : List (Finset G))
    (h : bs.Pairwise fun B C => Disjoint B C) (hH : H⊆pairUnion bs) (d : G) :
    (graphAnchor P H d).card=total (fun B => anchorSize P H B d) bs := by
  unfold total anchorSize
  rw [←intersection_split _ bs h,inter_eq_left.mpr (anchor_in_blocks P H bs hH d)]

theorem local_le_anchor (P : Finset G) (H : Finset (G × G)) (B : Finset G) (p : G × G) :
    commonSize P H B p≤anchorSize P H B p.1 ∧
    commonSize P H B p≤anchorSize P H B p.2 := by
  constructor <;> apply card_le_card <;> intro a ha
  · exact mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp ha).1).1,(mem_inter.mp ha).2⟩
  · exact mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp ha).1).2,(mem_inter.mp ha).2⟩

theorem local_le_global (P : Finset G) (H : Finset (G × G)) (B : Finset G) (p : G × G) :
    commonSize P H B p≤P.card :=
  (card_le_card inter_subset_left).trans (count_le P H p)

theorem bad_charge (P : Finset G) (H : Finset (G × G)) (R : ℕ) (B : Finset G) (p : G × G) :
    R*badWeight P H R B p≤anchorSize P H B p.1+anchorSize P H B p.2 := by
  by_cases h : substantial P H R B p
  · simp [badWeight,h]
  · simp only [badWeight,h,if_false]
    unfold substantial at h
    push Not at h
    by_cases hz : commonSize P H B p=0
    · simp [hz]
    · have h' := h (Nat.pos_of_ne_zero hz)
      by_cases hh : anchorSize P H B p.1≤R*commonSize P H B p
      · have hn := h' hh
        omega
      · omega

/-- The total of good and bad entries is the same original overlap. -/
theorem good_bad_split (P : Finset G) (H S : Finset (G × G)) (R : ℕ)
    (bs : List (Finset G)) :
    total (goodMass P H S R) bs+total (badMass P H S R) bs=
      total (blockMass P H S) bs := by
  unfold total
  rw [←map_sum_add]
  congr 1
  apply List.map_congr_left
  intro B _
  unfold goodMass badMass blockMass
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro p _
  by_cases h : substantial P H R B p <;> simp [goodWeight,badWeight,h,commonSize]

/-- A badly aligned local intersection is charged to an original
anchor fiber. Summing over the disjoint blocks costs at most 4t per
global ordered pair, rather than a factor for the number of blocks. -/
theorem total_bad_charge (P : Finset G) (H S : Finset (G × G)) (R t : ℕ)
    (bs : List (Finset G)) (hpair : bs.Pairwise fun B C => Disjoint B C)
    (hH : H⊆pairUnion bs)
    (hS : S⊆labels H ×ˢ labels H)
    (hAnchor : ∀ d∈labels H,(graphAnchor P H d).card≤2*t) :
    R*total (badMass P H S R) bs≤4*t*S.card := by
  unfold total badMass
  rw [←map_sum_mul]
  simp_rw [mul_sum]
  rw [←swap_sums]
  calc
    _ ≤ ∑ p∈S,(bs.map fun B => anchorSize P H B p.1+anchorSize P H B p.2).sum := by
      apply sum_le_sum
      intro p _
      exact map_sum_le bs _ _ fun B _ => bad_charge P H R B p
    _ ≤ ∑ _p∈S,4*t := by
      apply sum_le_sum
      intro p hp
      obtain ⟨hd,he⟩ := mem_product.mp (hS hp)
      rw [map_sum_add]
      have h1 := anchor_split P H bs hpair hH p.1
      have h2 := anchor_split P H bs hpair hH p.2
      change (graphAnchor P H p.1).card=(bs.map fun B => anchorSize P H B p.1).sum at h1
      change (graphAnchor P H p.2).card=(bs.map fun B => anchorSize P H B p.2).sum at h2
      rw [←h1,←h2]
      have h3 := hAnchor p.1 hd
      have h4 := hAnchor p.2 he
      omega
    _ = _ := by simp [mul_comm]

def trimRatio (t q : ℕ) := 8*t/q+1

theorem ratio_budget (t q : ℕ) (hq : 0<q) :
    8*t≤trimRatio t q*q := by
  have hm := Nat.mod_lt (8*t) hq
  have he := Nat.mod_add_div (8*t) q
  unfold trimRatio
  rw [Nat.add_mul,one_mul,Nat.mul_comm (8*t/q)]
  omega

/-- Substantial intersections in both fibers retain at least half
the exact original overlap mass. -/
theorem retain_half (P : Finset G) (H S : Finset (G × G)) (t q : ℕ)
    (hq : 0<q) (bs : List (Finset G))
    (hpair : bs.Pairwise fun B C => Disjoint B C)
    (hH : H⊆pairUnion bs) (hS : S⊆labels H ×ˢ labels H)
    (hAnchor : ∀ d∈labels H,(graphAnchor P H d).card≤2*t)
    (hCommon : ∀ p∈S,q≤count P H p) :
    (∑ p∈S,count P H p)≤2*total (goodMass P H S (trimRatio t q)) bs := by
  let R := trimRatio t q
  let M := ∑ p∈S,count P H p
  let B := total (badMass P H S R) bs
  let A := total (goodMass P H S R) bs
  have htotal : A+B=M := by
    rw [good_bad_split P H S R bs]
    exact (mass_split P H S bs hpair hH).symm
  have hbad : R*B≤4*t*S.card := total_bad_charge P H S R t bs hpair hH hS hAnchor
  have hr : 0<R := by simp [R,trimRatio]
  have hRq := ratio_budget t q hq
  have hM : q*S.card≤M := by
    calc
      _ = ∑ _p∈S,q := by simp [mul_comm]
      _ ≤ _ := sum_le_sum hCommon
  have hcharge : R*(2*B)≤R*M := by
    calc
      _ = 2*(R*B) := by ring
      _ ≤ 2*(4*t*S.card) := Nat.mul_le_mul_left _ hbad
      _ = (8*t)*S.card := by ring
      _ ≤ (R*q)*S.card := Nat.mul_le_mul_right _ hRq
      _ = R*(q*S.card) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hM
  have hh := Nat.le_of_mul_le_mul_left hcharge hr
  change M≤2*A
  omega

theorem local_class_total (P : Finset G) (H S : Finset (G × G)) (R : ℕ) (B : Finset G) :
    ∑ k∈range (bucketCount P),localClassMass P H S R k B=goodMass P H S R B := by
  let Q := S.filter fun p => substantial P H R B p
  have heq (k : ℕ) : localClass P H S R k B =
      Q.filter fun p => Nat.log 2 (commonSize P H B p)=k := by
    ext p
    simp [localClass,Q,and_assoc]
  simp_rw [localClassMass,heq]
  have hmap : ∀ p∈Q, Nat.log 2 (commonSize P H B p)∈range (bucketCount P) :=
    fun p _ => mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (local_le_global P H B p)))
  rw [sum_fiberwise_of_maps_to hmap (commonSize P H B)]
  unfold goodMass goodWeight Q
  rw [sum_filter]

theorem common_height_select (P : Finset G) (H S : Finset (G × G)) (R : ℕ)
    (bs : List (Finset G)) :
    ∃ k∈range (bucketCount P),
      total (goodMass P H S R) bs≤bucketCount P*total (localClassMass P H S R k) bs := by
  obtain ⟨k,hk,hm⟩ := exists_max_image (range (bucketCount P))
    (fun k => total (localClassMass P H S R k) bs)
    ⟨0,mem_range.mpr (by unfold bucketCount; omega)⟩
  refine ⟨k,hk,?_⟩
  have hsum : (∑ j∈range (bucketCount P),total (localClassMass P H S R j) bs)=
      total (goodMass P H S R) bs := by
    unfold total
    rw [swap_sums]
    simp_rw [local_class_total]
  rw [←hsum]
  calc
    _ ≤ ∑ _j∈range (bucketCount P),total (localClassMass P H S R k) bs := sum_le_sum hm
    _ = _ := by simp

theorem local_class_bounds (P : Finset G) (H S : Finset (G × G)) (R k : ℕ)
    (B : Finset G) (p : G × G) (hp : p∈localClass P H S R k B) :
    p∈S ∧ 2^k≤commonSize P H B p ∧ commonSize P H B p<2^(k+1) ∧
      anchorSize P H B p.1≤R*commonSize P H B p ∧
      anchorSize P H B p.2≤R*commonSize P H B p := by
  obtain ⟨hp,hgood,hlog⟩ := mem_filter.mp hp
  have h := (Nat.log_eq_iff (Or.inr ⟨(by decide : 1<2),Nat.ne_of_gt hgood.1⟩)).1 hlog
  exact ⟨hp,h.1,h.2,hgood.2.1,hgood.2.2⟩

def selectedBlocks (P : Finset G) (H S : Finset (G × G)) (R k : ℕ)
    (bs : List (Finset G)) :=
  heavy (localClassMass P H S R k) bs.length
    (total (localClassMass P H S R k) bs) bs

/-- Original block selection after local binning retains half of the
selected local height mass. Each block has a uniform individual mass
floor, not just a large aggregate. -/
theorem selected_blocks (P : Finset G) (H S : Finset (G × G)) (R k : ℕ)
    (bs : List (Finset G)) (hpair : bs.Pairwise fun B C => Disjoint B C)
    (hpos : 0<total (localClassMass P H S R k) bs) :
    let vs := selectedBlocks P H S R k bs
    vs.Pairwise (fun B C => Disjoint B C) ∧
    total (localClassMass P H S R k) bs≤2*total (localClassMass P H S R k) vs ∧
    ∀ B∈vs, B∈bs ∧ total (localClassMass P H S R k) bs≤
      2*bs.length*localClassMass P H S R k B := by
  have hk : 0<bs.length := by
    by_contra! hz
    have hnil : bs=[] := List.length_eq_zero_iff.mp (by omega)
    simp [hnil,total] at hpos
  have hh := heavy_half (localClassMass P H S R k) bs hk
  refine ⟨hpair.sublist List.filter_sublist,hh,?_⟩
  intro B hB
  have h := List.mem_filter.mp hB
  exact ⟨h.1,by simpa using h.2⟩

/-- The complete local trim: at most four times the bin count is lost,
with exact local memberships and a uniform threshold in both fibers. -/
theorem local_trim_family (P : Finset G) (H S : Finset (G × G)) (t q : ℕ)
    (hq : 0<q) (bs : List (Finset G))
    (hpair : bs.Pairwise fun B C => Disjoint B C)
    (hH : H⊆pairUnion bs) (hS : S⊆labels H ×ˢ labels H)
    (hAnchor : ∀ d∈labels H,(graphAnchor P H d).card≤2*t)
    (hCommon : ∀ p∈S,q≤count P H p) (hn : S.Nonempty) :
    ∃ k∈range (bucketCount P),
      let R := trimRatio t q
      let vs := selectedBlocks P H S R k bs
      0<total (localClassMass P H S R k) bs ∧
      vs.Pairwise (fun B C => Disjoint B C) ∧
      (∑ p∈S,count P H p)≤4*bucketCount P*total (localClassMass P H S R k) vs ∧
      ∀ B∈vs, B∈bs ∧ total (localClassMass P H S R k) bs≤
        2*bs.length*localClassMass P H S R k B ∧
        ∀ p∈localClass P H S R k B, p∈S ∧
          2^k≤commonSize P H B p ∧ commonSize P H B p<2^(k+1) ∧
          anchorSize P H B p.1≤R*commonSize P H B p ∧
          anchorSize P H B p.2≤R*commonSize P H B p := by
  let R := trimRatio t q
  have hhalf := retain_half P H S t q hq bs hpair hH hS hAnchor hCommon
  change (∑ p∈S,count P H p)≤2*total (goodMass P H S R) bs at hhalf
  obtain ⟨k,hk,hm⟩ := common_height_select P H S R bs
  have hpos0 : 0<∑ p∈S,count P H p := by
    have hsum : q*S.card≤∑ p∈S,count P H p := by
      calc
        _ = ∑ _p∈S,q := by simp [mul_comm]
        _ ≤ _ := sum_le_sum hCommon
    exact (Nat.mul_pos hq (card_pos.mpr hn)).trans_le hsum
  have hpos : 0<total (localClassMass P H S R k) bs := by
    by_contra! hz
    have hz' : total (localClassMass P H S R k) bs=0 := by omega
    rw [hz',mul_zero] at hm
    omega
  obtain ⟨hp,hselected,hlocal⟩ := selected_blocks P H S R k bs hpair hpos
  refine ⟨k,hk,hpos,hp,?_,?_⟩
  · calc
      _ ≤ 2*total (goodMass P H S R) bs := hhalf
      _ ≤ 2*(bucketCount P*total (localClassMass P H S R k) bs) := Nat.mul_le_mul_left _ hm
      _ ≤ 2*(bucketCount P*(2*total (localClassMass P H S R k) (selectedBlocks P H S R k bs))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hselected)
      _ = _ := by ring
  · intro B hB
    exact ⟨(hlocal B hB).1,(hlocal B hB).2,fun p hp => local_class_bounds P H S R k B p hp⟩

/-- Reapply the density trim to the exact source class chosen by the
second-comity theorem. All local heights are actual fiber sizes. -/
theorem source_local_trim {P : Finset G} {T : ℕ} {n ε C U : ℝ}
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
      let vs := selectedBlocks P H S R b bs
      (R:ℝ)≤16384*(lossZ T n ε C U)^23+1 ∧
      0<total (localClassMass P H S R b) bs ∧
      vs.Pairwise (fun B C => Disjoint B C) ∧
      H.card^2≤16*(bucketCount P)^2*P.card*total (localClassMass P H S R b) vs ∧
      1≤lossZ T n ε C U ∧ (P.card:ℝ)*targetSize n ε C T j≤
        2*lossZ T n ε C U*(H.card:ℝ) ∧
      (bucketCount P:ℝ)≤lossZ T n ε C U ∧
      bs.length*targetSize n ε C T j≤P.card ∧
      n≤524288*(lossZ T n ε C U)^29*n^(3*ε)*(2:ℝ)^b ∧
      n*((labels H).card:ℝ)≤(lossZ T n ε C U)^3*(targetSize n ε C T j:ℝ)^2 ∧
      (∀ B∈vs,(targetSize n ε C T j:ℝ)^3≤256*(lossZ T n ε C U)^2*
        (bucketCount P:ℝ)^2*(2:ℝ)^b*((localClass P H S R b B).card:ℝ)) ∧
      ∀ B∈vs, B∈bs ∧ total (localClassMass P H S R b) bs≤
        2*bs.length*localClassMass P H S R b B ∧
        ∀ p∈localClass P H S R b B, p∈S ∧
          2^b≤commonSize P H B p ∧ commonSize P H B p<2^(b+1) ∧
          anchorSize P H B p.1≤R*commonSize P H B p ∧
          anchorSize P H B p.2≤R*commonSize P H B p := by
  obtain ⟨j,hj,l,hl,k,hk,hlarge,hKp,ht,hq,htq,hm,hsplit,hoff,hZ,hFfloor,hJZ,hsZ,hpoolZ⟩ :=
    source_height_and_split hT hn he hC hU hp hP hPlo hsmall hN hNheight h4 h8 trace
  let ws := trimHeightGroup us j
  let W := trimEdgeUnion ws
  let F := selectedEdges W l
  let H := offEdges F
  let bs := ws.map fun u => u.vertices
  let S := overlapClass P H k
  let R := trimRatio (2^l) (2^k)
  have hpair : ws.Pairwise (fun u v => Disjoint u.vertices v.vertices) :=
    (trim_trace_disjoint trace).sublist List.filter_sublist
  have hbpair : bs.Pairwise (fun B C => Disjoint B C) := by
    change (ws.map fun u => u.vertices).Pairwise _
    exact List.pairwise_map.mpr hpair
  have hFW : F⊆W := filter_subset _ _
  have hHF : H⊆F := filter_subset _ _
  have hHW := hHF.trans hFW
  have hHP : H⊆P ×ˢ P := hHW.trans (union_original ws)
  have hHbs : H⊆pairUnion bs := by
    intro p hp'
    obtain ⟨u,hu,he'⟩ := (union_mem ws p).mp (hHW hp')
    exact (pair_union_mem bs p).mpr ⟨u.vertices,List.mem_map.mpr ⟨u,hu,rfl⟩,
      mem_product.mp (u.edge_endpoints he')⟩
  have hS : S⊆labels H ×ˢ labels H := fun p hp' => (class_bounds P H k p hp').1
  have hCommon : ∀ p∈S,2^k≤count P H p :=
    fun p hp' => (class_bounds P H k p hp').2.2.1
  have hAnchor : ∀ d∈labels H,(graphAnchor P H d).card≤2*(2^l) := by
    intro d hd'
    obtain ⟨p,hp',heq⟩ := mem_image.mp hd'
    have hpF := hHF hp'
    have hband : d∈edgeBand W l := heq ▸ (mem_filter.mp hpF).2
    have hsub : edgeFiber H d⊆edgeFiber W d := by
      intro z hz
      exact mem_filter.mpr ⟨hHW (mem_filter.mp hz).1,(mem_filter.mp hz).2⟩
    rw [anchor_card P H hHP]
    exact (card_le_card hsub).trans (by simpa [pow_succ,mul_comm] using (edge_band_bounds W l d hband).2.le)
  have hSpos : S.Nonempty := by
    apply card_pos.mp
    by_contra! hz
    have hz' : S.card=0 := by omega
    change offMass P H≤bucketCount P*2^(k+1)*S.card at hm
    rw [hz',mul_zero] at hm
    have hzero : offMass P H=0 := by omega
    change H.card^2≤2*P.card*offMass P H at hoff
    rw [hzero,mul_zero] at hoff
    change 2*P.card≤H.card at hlarge
    have hh : 0<H.card := by omega
    exact (Nat.not_le_of_lt (Nat.pow_pos hh)) hoff
  obtain ⟨b,hb,hpos,hpair',hmass,hlocal⟩ :=
    local_trim_family P H S (2^l) (2^k) (Nat.pow_pos (by decide)) bs hbpair hHbs hS hAnchor hCommon hSpos
  let vs := selectedBlocks P H S R b bs
  have hclass : offMass P H≤2*bucketCount P*classMass P H k := by
    -- The chosen global class was selected by mass; use the explicit
    -- upper bound on cardinality and the lower size of every fiber.
    have hmass0 : (2^k)*S.card≤classMass P H k := by
      unfold classMass
      calc
        _ = ∑ _p∈S,2^k := by simp [mul_comm]
        _ ≤ _ := sum_le_sum hCommon
    -- The available global bound is expressed with the upper bin size,
    -- so use a factor two. The final coefficient is adjusted below.
    calc
      _ ≤ bucketCount P*2^(k+1)*S.card := hm
      _ = (2*bucketCount P)*((2^k)*S.card) := by rw [pow_succ]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ hmass0
  have htqNat : ((8*(2:ℕ)^l/(2:ℕ)^k:ℕ):ℝ)*(2:ℝ)^k≤8*(2:ℝ)^l := by
    exact_mod_cast Nat.div_mul_le_self (8*(2:ℕ)^l) ((2:ℕ)^k)
  have hRsize : (R:ℝ)≤16384*(lossZ T n ε C U)^23+1 := by
    have hdiv : ((8*(2:ℕ)^l/(2:ℕ)^k:ℕ):ℝ)≤16384*(lossZ T n ε C U)^23 := by
      apply le_of_mul_le_mul_right _ (by positivity : 0<(2:ℝ)^k)
      exact htqNat.trans (calc
        _ ≤ 8*(2048*(lossZ T n ε C U)^23*(2:ℝ)^k) := mul_le_mul_of_nonneg_left htq (by norm_num)
        _ = _ := by ring)
    unfold R trimRatio
    push_cast
    linarith only [hdiv]
  have hK : bs.length*targetSize n ε C T j≤P.card := by
    simpa only [bs,List.length_map] using hKp
  have hglobal : classMass P H k≤4*bucketCount P*total (localClassMass P H S R b) vs := hmass
  have hlocalMax (B : Finset G) : localClassMass P H S R b B≤S.card*2^(b+1) := by
    unfold localClassMass
    calc
      _ ≤ ∑ _p∈localClass P H S R b B,2^(b+1) :=
        sum_le_sum fun p hp=> (local_class_bounds P H S R b B p hp).2.2.1.le
      _ = (localClass P H S R b B).card*2^(b+1) := by simp [mul_comm]
      _ ≤ _ := Nat.mul_le_mul_right _ (card_le_card (filter_subset _ _))
  have htotal : total (localClassMass P H S R b) vs≤bs.length*(S.card*2^(b+1)) := by
    unfold total
    calc
      _ ≤ (vs.map fun _=>S.card*2^(b+1)).sum := map_sum_le vs _ _ fun B _=>hlocalMax B
      _ = vs.length*(S.card*2^(b+1)) := by simp
      _ ≤ _ := Nat.mul_le_mul_right _
        (show vs.length≤bs.length from List.length_filter_le ..)
  have hlower : 2^k*S.card≤classMass P H k := by
    unfold classMass
    calc
      _ = ∑ _p∈S,2^k := by simp [mul_comm]
      _ ≤ _ := sum_le_sum hCommon
  have hsizeK : 2^k≤8*bucketCount P*bs.length*2^b := by
    apply Nat.le_of_mul_le_mul_right _ (card_pos.mpr hSpos)
    calc
      _ ≤ classMass P H k := hlower
      _ ≤ 4*bucketCount P*total (localClassMass P H S R b) vs := hglobal
      _ ≤ 4*bucketCount P*(bs.length*(S.card*2^(b+1))) := Nat.mul_le_mul_left _ htotal
      _ = _ := by rw [pow_succ]; ring
  let Z := lossZ T n ε C U
  let s := targetSize n ε C T j
  have hsizeKr : (2:ℝ)^k≤8*(bucketCount P:ℝ)*(bs.length:ℝ)*(2:ℝ)^b := by exact_mod_cast hsizeK
  have hKr : (bs.length:ℝ)*(s:ℝ)≤P.card := by exact_mod_cast hK
  have hnp : 0<n := by linarith
  have hpow : n^(3+3*ε)=n^3*n^(3*ε) := by rw [Real.rpow_add hnp]; norm_num
  have hbFloor : n≤524288*Z^29*n^(3*ε)*(2:ℝ)^b := by
    apply le_of_mul_le_mul_left _ (by positivity : 0<n^3)
    calc
      n^3*n=n^4 := by ring
      _ ≤ Z*(2:ℝ)^j*s := hsZ
      _ ≤ Z*(4096*Z^27*(2:ℝ)^k)*s := by gcongr
      _ ≤ Z*(4096*Z^27*(8*(bucketCount P:ℝ)*(bs.length:ℝ)*(2:ℝ)^b))*s := by gcongr
      _ = 32768*Z^28*(bucketCount P:ℝ)*((bs.length:ℝ)*s)*(2:ℝ)^b := by ring
      _ ≤ 32768*Z^28*Z*(P.card:ℝ)*(2:ℝ)^b := by gcongr
      _ ≤ 32768*Z^28*Z*(16*n^(3+3*ε))*(2:ℝ)^b := by gcongr
      _ = _ := by rw [hpow]; ring
  have hlabels : labels H⊆edgeBand W l := by
    intro d hd'
    obtain ⟨p,hp',heq⟩ := mem_image.mp hd'
    exact heq ▸ (mem_filter.mp (hHF hp')).2
  have hlabelsR : ((labels H).card:ℝ)≤(edgeBand W l).card := by exact_mod_cast card_le_card hlabels
  have hlabelBudget : n*((labels H).card:ℝ)≤Z^3*(s:ℝ)^2 := by
    apply le_of_mul_le_mul_left _ (by positivity : 0<n^7)
    calc
      n^7*(n*((labels H).card:ℝ))=n^8*((labels H).card:ℝ) := by ring
      _ ≤ (Z*(2:ℝ)^j*s)^2*((labels H).card:ℝ) := by
        have hx : (n^4)^2≤(Z*(2:ℝ)^j*s)^2 := by gcongr
        rw [show (n^4)^2=n^8 by ring] at hx
        gcongr
      _ = Z^2*(s:ℝ)^2*(((2:ℝ)^j)^2*((labels H).card:ℝ)) := by ring
      _ ≤ Z^2*(s:ℝ)^2*(Z*n^7) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact (mul_le_mul_of_nonneg_left hlabelsR (by positivity)).trans hpoolZ
      _ = _ := by ring
  have hmassall : H.card^2≤16*(bucketCount P)^2*P.card*total (localClassMass P H S R b) vs := by
    calc
      _ ≤ 2*P.card*offMass P H := hoff
      _ ≤ 2*P.card*(2*bucketCount P*classMass P H k) := Nat.mul_le_mul_left _ hclass
      _ ≤ 2*P.card*(2*bucketCount P*(4*bucketCount P*total (localClassMass P H S R b) vs)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hglobal)
      _ = _ := by ring
  have hmassLe : total (localClassMass P H S R b) vs≤total (localClassMass P H S R b) bs := by
    unfold total
    apply List.Sublist.sum_le_sum
    · apply List.Sublist.map
      exact List.filter_sublist
    · intro x hx
      exact Nat.zero_le x
  have hlocalFloor : ∀ B∈vs,(s:ℝ)^3≤256*Z^2*(bucketCount P:ℝ)^2*(2:ℝ)^b*((localClass P H S R b B).card:ℝ) := by
    intro B hB
    let M := total (localClassMass P H S R b) bs
    let J := bucketCount P
    let m := localClassMass P H S R b B
    have hpR : 0<(P.card:ℝ) := by exact_mod_cast hp
    have hmR : (M:ℝ)≤2*(bs.length:ℝ)*(m:ℝ) := by exact_mod_cast (hlocal B hB).2.1
    have hmassR : (H.card:ℝ)^2≤16*(J:ℝ)^2*(P.card:ℝ)*(M:ℝ) := by
      exact_mod_cast hmassall.trans (Nat.mul_le_mul_left _ hmassLe)
    have hfloorR : (P.card:ℝ)*s≤2*Z*(H.card:ℝ) := hFfloor
    have hpow : (P.card:ℝ)^2*(s:ℝ)^2≤64*Z^2*(J:ℝ)^2*(P.card:ℝ)*(M:ℝ) := calc
      _ = ((P.card:ℝ)*s)^2 := by ring
      _ ≤ (2*Z*(H.card:ℝ))^2 := by gcongr
      _ = 4*Z^2*(H.card:ℝ)^2 := by ring
      _ ≤ 4*Z^2*(16*(J:ℝ)^2*(P.card:ℝ)*(M:ℝ)) := by gcongr
      _ = _ := by ring
    have h3 : (s:ℝ)^3≤128*Z^2*(J:ℝ)^2*(m:ℝ) := by
      apply le_of_mul_le_mul_left _ (by positivity : 0<(P.card:ℝ)^2)
      calc
        _ = ((P.card:ℝ)^2*(s:ℝ)^2)*s := by ring
        _ ≤ (64*Z^2*(J:ℝ)^2*(P.card:ℝ)*(M:ℝ))*s := by gcongr
        _ ≤ (64*Z^2*(J:ℝ)^2*(P.card:ℝ)*(2*(bs.length:ℝ)*(m:ℝ)))*s := by gcongr
        _ = 128*Z^2*(J:ℝ)^2*(P.card:ℝ)*((bs.length:ℝ)*s)*(m:ℝ) := by ring
        _ ≤ 128*Z^2*(J:ℝ)^2*(P.card:ℝ)*(P.card:ℝ)*(m:ℝ) := by gcongr
        _ = _ := by ring
    have hcap : m≤(localClass P H S R b B).card*2^(b+1) := by
      unfold m localClassMass
      calc
        _ ≤ ∑ _p∈localClass P H S R b B,2^(b+1) :=
          sum_le_sum fun p hp=> (local_class_bounds P H S R b B p hp).2.2.1.le
        _ = _ := by simp [mul_comm]
    have hcapR : (m:ℝ)≤((localClass P H S R b B).card:ℝ)*2*(2:ℝ)^b := by
      have hh : (m:ℝ)≤((localClass P H S R b B).card:ℝ)*(2:ℝ)^(b+1) := by exact_mod_cast hcap
      simpa [pow_succ,mul_assoc,mul_comm,mul_left_comm] using hh
    calc
      _ ≤ 128*Z^2*(J:ℝ)^2*m := h3
      _ ≤ 128*Z^2*(J:ℝ)^2*(((localClass P H S R b B).card:ℝ)*2*(2:ℝ)^b) := by gcongr
      _ = _ := by ring
  refine ⟨j,hj,l,hl,k,hk,b,hb,hRsize,hpos,hpair',hmassall,hZ,hFfloor,hJZ,hK,hbFloor,hlabelBudget,hlocalFloor,hlocal⟩
#print axioms anchor_split
#print axioms local_le_anchor
#print axioms total_bad_charge
#print axioms retain_half
#print axioms common_height_select
#print axioms local_class_bounds
#print axioms selected_blocks
#print axioms local_trim_family
#print axioms source_local_trim
end SpectrumLocalOverlapTrim

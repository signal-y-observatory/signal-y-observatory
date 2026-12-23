import SpectrumLocalOverlapTrim
import MixedEnergyGraph

/-! Recover a fixed anchor inside one original block. No completion of
the block graph is assumed: the offsets and common anchors are actual
memberships in the retained graph. -/
noncomputable section
open scoped Classical BigOperators
open Finset SpectrumLocalComity SpectrumLocalOverlapTrim
namespace SpectrumFixedAnchor
set_option maxHeartbeats 350000
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

def localGraph (H : Finset (G × G)) (B : Finset G) := H ∩ (B ×ˢ B)

theorem unique_block (bs : List (Finset G))
    (hd : bs.Pairwise fun B C => Disjoint B C)
    {B C : Finset G} (hB : B∈bs) (hC : C∈bs) {a : G}
    (ha : a∈B) (hc : a∈C) : B=C := by
  induction bs with
  | nil => simp at hB
  | cons D ds ih =>
    obtain ⟨hh,ht⟩ := List.pairwise_cons.mp hd
    rcases List.mem_cons.mp hB with hBD|hBt
    · rcases List.mem_cons.mp hC with hCD|hCt
      · exact hBD.trans hCD.symm
      · exact False.elim (disjoint_left.mp (hh C hCt) (hBD ▸ ha) hc)
    · rcases List.mem_cons.mp hC with hCD|hCt
      · exact False.elim (disjoint_left.mp (hh B hBt) (hCD ▸ hc) ha)
      · exact ih ht hBt hCt

theorem end_in_block (H : Finset (G × G)) (bs : List (Finset G))
    (hd : bs.Pairwise fun B C => Disjoint B C)
    (hH : H⊆pairUnion bs) {B : Finset G} (hB : B∈bs)
    {a b : G} (ha : a∈B) (hab : (a,b)∈H) : b∈B := by
  obtain ⟨C,hC,hac,hbc⟩ := (pair_union_mem bs (a,b)).mp (hH hab)
  rwa [unique_block bs hd hC hB hac ha] at hbc

theorem local_anchor_exact (P : Finset G) (H : Finset (G × G))
    (bs : List (Finset G)) (hd : bs.Pairwise fun B C => Disjoint B C)
    (hH : H⊆pairUnion bs) {B : Finset G} (hB : B∈bs) (hP : B⊆P) (d : G) :
    graphAnchor P H d ∩ B = graphAnchor B (localGraph H B) d := by
  ext a
  constructor
  · intro ha
    obtain ⟨he,hb⟩ := mem_inter.mp ha
    have hab := (mem_filter.mp he).2
    exact mem_filter.mpr ⟨hb,mem_inter.mpr ⟨hab,mem_product.mpr
      ⟨hb,end_in_block H bs hd hH hB hb hab⟩⟩⟩
  · intro ha
    obtain ⟨hb,he⟩ := mem_filter.mp ha
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨hP hb,(mem_inter.mp he).1⟩,hb⟩

theorem local_common_exact (P : Finset G) (H : Finset (G × G))
    (bs : List (Finset G)) (hd : bs.Pairwise fun B C => Disjoint B C)
    (hH : H⊆pairUnion bs) {B : Finset G} (hB : B∈bs) (hP : B⊆P) (p : G × G) :
    graphCommon P H p.1 p.2 ∩ B =
      graphCommon B (localGraph H B) p.1 p.2 := by
  unfold graphCommon
  rw [←local_anchor_exact P H bs hd hH hB hP p.1,
      ←local_anchor_exact P H bs hd hH hB hP p.2]
  ext a
  simp only [mem_inter]
  tauto

theorem overlap_cap (B : Finset G) (K : Finset (G × G)) (hK : K⊆B ×ˢ B) :
    overlap B K≤B.card^3 := by
  rw [overlap_exact B K hK]
  calc
    _ ≤ ∑ _a∈B,B.card^2 := by
      apply sum_le_sum
      intro a ha
      exact Nat.pow_le_pow_left (card_le_card (filter_subset _ _)) _
    _ = _ := by simp [nsmul_eq_mul] <;> ring

theorem positive_label (B : Finset G) (K : Finset (G × G)) (d : G)
    (h : 0<(graphAnchor B K d).card) : d∈labels K := by
  obtain ⟨a,ha⟩ := card_pos.mp h
  exact mem_image.mpr ⟨(a,a-d),(mem_filter.mp ha).2,by
    change a-(a-d)=d
    abel⟩

theorem class_capacity (P : Finset G) (H S : Finset (G × G))
    (bs : List (Finset G)) (hd : bs.Pairwise fun B C => Disjoint B C)
    (hH : H⊆pairUnion bs) {B : Finset G} (hB : B∈bs) (hP : B⊆P)
    (R k : ℕ) : localClassMass P H S R k B≤B.card^3 := by
  let K := localGraph H B
  have hK : K⊆B ×ˢ B := inter_subset_right
  have he : ∀ p : G × G, commonSize P H B p=(graphCommon B K p.1 p.2).card := fun p =>
    congrArg Finset.card (local_common_exact P H bs hd hH hB hP p)
  have hsub : localClass P H S R k B⊆labels K ×ˢ labels K := by
    intro p hp
    have hpos := ((mem_filter.mp hp).2.1).1
    rw [he] at hpos
    apply mem_product.mpr
    constructor
    · apply positive_label B K
      exact hpos.trans_le (card_le_card inter_subset_left)
    · apply positive_label B K
      exact hpos.trans_le (card_le_card inter_subset_right)
  unfold localClassMass
  calc
    _ = ∑ p∈localClass P H S R k B,(graphCommon B K p.1 p.2).card := sum_congr rfl (fun p _ => he p)
    _ ≤ ∑ p∈labels K ×ˢ labels K,(graphCommon B K p.1 p.2).card :=
      sum_le_sum_of_subset hsub
    _ = overlap B K := by rw [sum_product] <;> rfl
    _ ≤ _ := overlap_cap B K hK

theorem family_capacity (P : Finset G) (H S : Finset (G × G))
    (bs vs : List (Finset G)) (hd : bs.Pairwise fun B C => Disjoint B C)
    (hH : H⊆pairUnion bs) (R k s : ℕ)
    (hvs : ∀ B∈vs,B∈bs ∧ B⊆P ∧ B.card=s) :
    total (localClassMass P H S R k) vs≤vs.length*s^3 := by
  unfold total
  calc
    _ ≤ (vs.map fun _ => s^3).sum := map_sum_le vs _ _ (fun B hB => by
      obtain ⟨hm,hp,hs⟩ := hvs B hB
      rw [←hs]
      exact class_capacity P H S bs hd hH hm hp R k)
    _ = _ := by simp

/-! Fixed-label and fixed-anchor averaging, in the actual local graph. -/
def localRow (Q : Finset (G × G)) (d : G) := (Q.filter fun p => p.1=d).image Prod.snd

theorem row_mass (Q : Finset (G × G)) (d : G) :
    (localRow Q d).card=(Q.filter fun p => p.1=d).card := by
  unfold localRow
  apply card_image_of_injOn
  intro p hp q hq he
  exact Prod.ext ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm) he

theorem fixed_label (B : Finset G) (K Q : Finset (G × G)) (v : ℕ)
    (hK : K⊆B ×ˢ B) (hv : 0<v) (hQ : Q.Nonempty)
    (hlo : ∀ p∈Q,v≤(graphCommon B K p.1 p.2).card) :
    ∃ d∈Q.image Prod.fst, Q.card*v≤(localRow Q d).card*B.card^2 := by
  let D := Q.image Prod.fst
  have hd : D.Nonempty := hQ.image _
  have hsum : Q.card=∑ d∈D,(localRow Q d).card := by
    simp_rw [row_mass]
    exact card_eq_sum_card_fiberwise (fun p hp => mem_image_of_mem _ hp)
  have hD : ∀ d∈D,v≤(graphAnchor B K d).card := by
    intro d hd'
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hd'
    exact (hlo p hp).trans (card_le_card inter_subset_left)
  have hcount : D.card*v≤B.card^2 := by
    calc
      _ = ∑ _d∈D,v := by simp [mul_comm]
      _ ≤ ∑ d∈D,(graphAnchor B K d).card := sum_le_sum hD
      _ = ∑ d∈D,(SpectrumCommonDisplacements.edgeFiber K d).card := by
        apply sum_congr rfl
        intro d _
        exact anchor_card B K hK d
      _ ≤ ∑ d∈labels K,(SpectrumCommonDisplacements.edgeFiber K d).card := by
        apply sum_le_sum_of_subset
        intro d hd'
        exact positive_label B K d (hv.trans_le (hD d hd'))
      _ = K.card := by
        symm
        exact card_eq_sum_card_fiberwise (fun p hp => mem_image_of_mem _ hp)
      _ ≤ B.card^2 := by simpa [pow_two] using card_le_card hK
  obtain ⟨d,hd',hmax⟩ := exists_max_image D (fun d => (localRow Q d).card) hd
  refine ⟨d,hd',?_⟩
  have hsum' : Q.card≤D.card*(localRow Q d).card := by
    rw [hsum]
    simpa [mul_comm] using (sum_le_sum (fun e he => hmax e he) :
      (∑ e∈D,(localRow Q e).card)≤∑ _e∈D,(localRow Q d).card)
  calc
    _ ≤ (D.card*(localRow Q d).card)*v := Nat.mul_le_mul_right _ hsum'
    _ = (localRow Q d).card*(D.card*v) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hcount

def atAnchor (B : Finset G) (K : Finset (G × G)) (Y : Finset G) (a : G) :=
  Y.filter fun e => a∈graphAnchor B K e

theorem fixed_anchor (B : Finset G) (K : Finset (G × G)) (Q : Finset (G × G))
    (d : G) (v R : ℕ) (hv : 0<v) (hd : d∈Q.image Prod.fst)
    (hlo : ∀ p∈Q,v≤(graphCommon B K p.1 p.2).card)
    (hhi : ∀ p∈Q,(graphCommon B K p.1 p.2).card<2*v)
    (hsub : ∀ p∈Q,(graphAnchor B K p.1).card≤R*(graphCommon B K p.1 p.2).card) :
    ∃ a∈graphAnchor B K d, (localRow Q d).card≤2*R*(atAnchor B K (localRow Q d) a).card := by
  let A := graphAnchor B K d
  let Y := localRow Q d
  obtain ⟨p,hp,he⟩ := mem_image.mp hd
  have hpc := hlo p hp
  rw [he] at hpc
  have hpos : 0<A.card := hv.trans_le (hpc.trans (card_le_card inter_subset_left))
  have hbound : A.card≤2*R*v := by
    have hh := hsub p hp
    rw [he] at hh
    have hh' := hhi p hp
    rw [he] at hh'
    exact hh.trans (by simpa [mul_assoc,mul_comm,mul_left_comm] using Nat.mul_le_mul_left R hh'.le)
  have hY : ∀ e∈Y,(d,e)∈Q := by
    intro e he'
    obtain ⟨p',hp',rfl⟩ := mem_image.mp he'
    have hf := (mem_filter.mp hp').2
    rw [←hf]
    exact (mem_filter.mp hp').1
  have hmass : Y.card*v≤∑ a∈A,(atAnchor B K Y a).card := by
    calc
      _ = ∑ _e∈Y,v := by simp [mul_comm]
      _ ≤ ∑ e∈Y,(graphCommon B K d e).card := by
        apply sum_le_sum
        intro e eh
        exact hlo (d,e) (hY e eh)
      _ = ∑ e∈Y,∑ a∈A, (if a∈graphAnchor B K e then 1 else 0 : ℕ) := by
        apply sum_congr rfl
        intro e _
        unfold graphCommon
        rw [card_eq_sum_ones,←sum_filter]
        congr 1
      _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro a _
        rw [atAnchor,card_eq_sum_ones,sum_filter]
  obtain ⟨a,ha,hmax⟩ := exists_max_image A (fun a => (atAnchor B K Y a).card) (card_pos.mp hpos)
  refine ⟨a,ha,?_⟩
  have hb : (∑ a∈A,(atAnchor B K Y a).card)≤A.card*(atAnchor B K Y a).card := by
    simpa [mul_comm] using (sum_le_sum (fun b hb => hmax b hb) :
      (∑ b∈A,(atAnchor B K Y b).card)≤∑ _b∈A,(atAnchor B K Y a).card)
  have h := hmass.trans (hb.trans (Nat.mul_le_mul_right _ hbound))
  have h' : Y.card*v≤(2*R*(atAnchor B K Y a).card)*v := by
    simpa [mul_assoc,mul_comm,mul_left_comm] using h
  exact Nat.le_of_mul_le_mul_right h' hv

def pairSum (p : G × G) := p.1+p.2

theorem energy_from_pairs (B A Z : Finset G) (W : Finset (G × G))
    (hW : W⊆B ×ˢ A) (hZ : ∀ p∈W,pairSum p∈Z) :
    W.card^2≤Z.card*MixedEnergyGraph.energy B A := by
  let f := fun z => (W.filter fun p => pairSum p=z).card
  have hc : W.card=∑ z∈Z,f z := card_eq_sum_card_fiberwise hZ
  let V := (W ×ˢ W).filter fun p => pairSum p.1=pairSum p.2
  have hV : V⊆MixedEnergyGraph.tuples B A := by
    intro p hp
    obtain ⟨hm,he⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hW (mem_product.mp hm).1,hW (mem_product.mp hm).2⟩,he⟩
  have hs : V.card=∑ z∈Z,(f z)^2 := by
    rw [card_eq_sum_card_fiberwise (s:=V) (t:=Z) (f:=fun p => pairSum p.1)
      (fun p hp => hZ _ (mem_product.mp (mem_filter.mp hp).1).1)]
    apply sum_congr rfl
    intro z hz
    have he : V.filter (fun p => pairSum p.1=z) =
        (W.filter fun p => pairSum p=z) ×ˢ (W.filter fun p => pairSum p=z) := by
      ext p
      simp only [V,mem_filter,mem_product]
      constructor
      · rintro ⟨⟨⟨hp,hq⟩,he⟩,hf⟩
        exact ⟨⟨hp,hf⟩,⟨hq,he.symm.trans hf⟩⟩
      · rintro ⟨⟨hp,he⟩,⟨hq,hf⟩⟩
        exact ⟨⟨⟨hp,hq⟩,he.trans hf.symm⟩,he⟩
    rw [he,card_product,pow_two] <;> rfl
  calc
    _ ≤ Z.card*(∑ z∈Z,(f z)^2) := by
      rw [hc]
      simpa using sum_mul_sq_le_sq_mul_sq (R:=ℕ) Z 1 f
    _ = Z.card*V.card := by rw [hs]
    _ ≤ _ := Nat.mul_le_mul_left _ (card_le_card hV)

def anchorPairs (B : Finset G) (K : Finset (G × G))
    (d a : G) (Y : Finset G) :=
  ((Y ×ˢ graphAnchor B K d).filter fun p => p.2∈graphAnchor B K p.1).image
    (fun p => (a-p.1,p.2))

theorem anchor_energy (B : Finset G) (K : Finset (G × G))
    (hK : K⊆B ×ˢ B) (d a : G) (Y : Finset G) (v : ℕ)
    (hY : ∀ e∈Y,a∈graphAnchor B K e)
    (hlo : ∀ e∈Y,v≤(graphCommon B K d e).card) :
    (Y.card*v)^2≤B.card*MixedEnergyGraph.energy B (graphAnchor B K d) := by
  let A := graphAnchor B K d
  let W := anchorPairs B K d a Y
  let Z := B.image fun c => a+c
  have hZcard : Z.card=B.card := card_image_of_injective _ (fun x y h => add_left_cancel h)
  have hW : W⊆B ×ˢ A := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    obtain ⟨hy,hA⟩ := mem_product.mp (mem_filter.mp hq).1
    have ha := (mem_filter.mp (hY q.1 hy)).2
    exact mem_product.mpr ⟨(mem_product.mp (hK ha)).2,hA⟩
  have hZ : ∀ p∈W,pairSum p∈Z := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    have he := (mem_filter.mp (mem_filter.mp hq).2).2
    exact mem_image.mpr ⟨q.2-q.1,(mem_product.mp (hK he)).2,by change a+(q.2-q.1)=(a-q.1)+q.2; simp [sub_eq_add_neg,add_assoc,add_comm,add_left_comm]⟩
  have hcard : Y.card*v≤W.card := by
    unfold W anchorPairs
    have hi : Function.Injective (fun p : G × G => (a-p.1,p.2)) := by
      intro x y h
      have hfirst : a-x.1=a-y.1 := congrArg Prod.fst h
      have hsecond := congrArg (fun z : G × G => z.2) h
      exact Prod.ext (sub_right_inj.mp hfirst) hsecond
    rw [card_image_of_injective _ hi]
    rw [card_eq_sum_card_fiberwise (t:=Y) (f:=Prod.fst)
      (fun p hp => (mem_product.mp (mem_filter.mp hp).1).1)]
    calc
      _ = ∑ _e∈Y,v := by simp [mul_comm]
      _ ≤ _ := by
        apply sum_le_sum
        intro e he
        have hh : ((Y ×ˢ A).filter (fun p => p.2∈graphAnchor B K p.1)).filter
            (fun p => p.1=e) = (graphCommon B K d e).image (fun c => (e,c)) := by
          ext p
          simp only [mem_filter,mem_product,mem_image,graphCommon,mem_inter,A]
          constructor
          · rintro ⟨⟨⟨_,ha⟩,hb⟩,hc⟩
            exact ⟨p.2,⟨ha,by simpa [hc] using hb⟩,Prod.ext hc.symm rfl⟩
          · rintro ⟨c,⟨ha,hb⟩,rfl⟩
            exact ⟨⟨⟨he,ha⟩,hb⟩,rfl⟩
        have hi' : Function.Injective (fun c : G => (e,c)) := by
          intro x y h
          exact congrArg Prod.snd h
        rw [hh,card_image_of_injective _ hi']
        exact hlo e he
  have hh := energy_from_pairs B A Z W hW hZ
  rw [hZcard] at hh
  exact (Nat.pow_le_pow_left hcard 2).trans hh

theorem local_block_witness (P : Finset G) (H S : Finset (G × G))
    (bs : List (Finset G)) (hd : bs.Pairwise fun B C => Disjoint B C)
    (hH : H⊆pairUnion bs) {B : Finset G} (hB : B∈bs) (hP : B⊆P)
    (R k : ℕ) (hpos : 0<localClassMass P H S R k B) :
    let K := localGraph H B
    let Q := localClass P H S R k B
    let v := 2^k
    ∃ d∈Q.image Prod.fst, ∃ a∈graphAnchor B K d, ∃ Y : Finset G,
      Y=atAnchor B K (localRow Q d) a ∧
      localClassMass P H S R k B≤4*R*B.card^2*Y.card ∧
      (Y.card*v)^2≤B.card*MixedEnergyGraph.energy B (graphAnchor B K d) ∧
      ∀ e∈Y,(d,e)∈Q ∧ a-e∈B ∧ (a,a-e)∈H := by
  let K := localGraph H B
  let Q := localClass P H S R k B
  let v : ℕ := 2^k
  have hK : K⊆B ×ˢ B := inter_subset_right
  have hv : 0<v := Nat.pow_pos (by decide)
  have he : ∀ p : G × G, commonSize P H B p=(graphCommon B K p.1 p.2).card := fun p =>
    congrArg Finset.card (local_common_exact P H bs hd hH hB hP p)
  have hlo : ∀ p∈Q,v≤(graphCommon B K p.1 p.2).card := by
    intro p hp
    rw [←he]
    exact (local_class_bounds P H S R k B p hp).2.1
  have hhi : ∀ p∈Q,(graphCommon B K p.1 p.2).card<2*v := by
    intro p hp
    rw [←he]
    simpa [v,pow_succ,mul_comm] using (local_class_bounds P H S R k B p hp).2.2.1
  have hsub : ∀ p∈Q,(graphAnchor B K p.1).card≤R*(graphCommon B K p.1 p.2).card := by
    intro p hp
    rw [←he,←local_anchor_exact P H bs hd hH hB hP p.1]
    exact (local_class_bounds P H S R k B p hp).2.2.2.1
  have hQ : Q.Nonempty := by
    by_contra hh
    have hz : Q=∅ := not_nonempty_iff_eq_empty.mp hh
    change 0<∑ p∈Q,commonSize P H B p at hpos
    simp [hz] at hpos
  obtain ⟨d,hd',hrow⟩ := fixed_label B K Q v hK hv hQ hlo
  obtain ⟨a,ha,hy⟩ := fixed_anchor B K Q d v R hv hd' hlo hhi hsub
  let Y := atAnchor B K (localRow Q d) a
  have hY : ∀ e∈Y,a∈graphAnchor B K e := fun e he' => (mem_filter.mp he').2
  have hYQ : ∀ e∈Y,(d,e)∈Q := by
    intro e he'
    obtain ⟨p,hp,rfl⟩ := mem_image.mp (mem_filter.mp he').1
    have hf := (mem_filter.mp hp).2
    rw [←hf]
    exact (mem_filter.mp hp).1
  have hm : localClassMass P H S R k B≤2*v*Q.card := by
    unfold localClassMass
    change (∑ p∈Q,commonSize P H B p)≤_
    calc
      _ ≤ ∑ _p∈Q,2*v := sum_le_sum (fun p hp => by rw [he]; exact (hhi p hp).le)
      _ = _ := by simp [mul_comm]
  have hmass : localClassMass P H S R k B≤4*R*B.card^2*Y.card := by
    calc
      _ ≤ 2*(Q.card*v) := by simpa [mul_assoc,mul_comm,mul_left_comm] using hm
      _ ≤ 2*((localRow Q d).card*B.card^2) := Nat.mul_le_mul_left _ hrow
      _ ≤ 2*((2*R*Y.card)*B.card^2) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hy)
      _ = _ := by ring
  refine ⟨d,hd',a,ha,Y,rfl,hmass,anchor_energy B K hK d a Y v hY
    (fun e he' => hlo (d,e) (hYQ e he')),?_⟩
  intro e he'
  have hh := (mem_filter.mp (hY e he')).2
  exact ⟨hYQ e he',(mem_product.mp (hK hh)).2,(mem_inter.mp hh).1⟩

theorem selected_family_witness (P : Finset G) (H S : Finset (G × G))
    (bs : List (Finset G)) (hd : bs.Pairwise fun B C => Disjoint B C)
    (hH : H⊆pairUnion bs) (R k s L : ℕ)
    (hbs : ∀ B∈bs,B⊆P ∧ B.card=s)
    (hpos : 0<total (localClassMass P H S R k) bs)
    (hcover : H.card^2≤L*total (localClassMass P H S R k)
      (selectedBlocks P H S R k bs)) :
    let vs := selectedBlocks P H S R k bs
    H.card^2≤L*vs.length*s^3 ∧
    ∀ B∈vs, ∃ d a : G, ∃ Y : Finset G,
      a∈graphAnchor B (localGraph H B) d ∧
      total (localClassMass P H S R k) bs≤8*bs.length*R*s^2*Y.card ∧
      (Y.card*2^k)^2≤s*MixedEnergyGraph.energy B (graphAnchor B (localGraph H B) d) ∧
      ∀ e∈Y,(d,e)∈localClass P H S R k B ∧ a-e∈B ∧ (a,a-e)∈H := by
  let vs := selectedBlocks P H S R k bs
  obtain ⟨_,_,hm⟩ := selected_blocks P H S R k bs hd hpos
  have hcap : total (localClassMass P H S R k) vs≤vs.length*s^3 :=
    family_capacity P H S bs vs hd hH R k s (fun B hB =>
      ⟨(hm B hB).1,hbs B (hm B hB).1⟩)
  refine ⟨?_,?_⟩
  · exact hcover.trans (by simpa [mul_assoc] using Nat.mul_le_mul_left L hcap)
  · intro B hB
    obtain ⟨hmem,hfloor⟩ := hm B hB
    obtain ⟨hP,hs⟩ := hbs B hmem
    have hp : 0<localClassMass P H S R k B := by
      by_contra! hn
      have hz : localClassMass P H S R k B=0 := by omega
      rw [hz,mul_zero] at hfloor
      omega
    obtain ⟨d,_,a,ha,Y,_,hmass,he,hw⟩ := local_block_witness P H S bs hd hH hmem hP R k hp
    rw [hs] at hmass he
    refine ⟨d,a,Y,ha,?_,he,hw⟩
    calc
      _ ≤ 2*bs.length*localClassMass P H S R k B := hfloor
      _ ≤ 2*bs.length*(4*R*s^2*Y.card) := Nat.mul_le_mul_left _ hmass
      _ = _ := by ring

section Source
open SpectrumDifferenceFibers SpectrumCommonAnchors SpectrumOverlapBand
open SpectrumRecoveredScale SpectrumComity SpectrumHeightOrbit SpectrumOrbitBudget
open SpectrumTerminalScale SpectrumDisjointBlocks SpectrumBlockScale
open SpectrumCommonDisplacements SpectrumQuantitativeTrace SpectrumTrimmedOrbit SpectrumTrimmedFamily
open SpectrumDenseSelectedBlocks SpectrumComityScale

theorem source_fixed_anchor {P : Finset G} {T : ℕ} {n ε C U : ℝ}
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
      (R:ℝ)≤16384*(lossZ T n ε C U)^23+1 ∧
      vs.Pairwise (fun B C => Disjoint B C) ∧
      H.card^2≤16*(bucketCount P)^2*P.card*vs.length*s^3 ∧
      ∀ B∈vs, ∃ d a : G, ∃ Y : Finset G,
        a∈graphAnchor B (localGraph H B) d ∧
        total (localClassMass P H S R b) bs≤8*bs.length*R*s^2*Y.card ∧
        (Y.card*2^b)^2≤s*MixedEnergyGraph.energy B (graphAnchor B (localGraph H B) d) ∧
        ∀ e∈Y,(d,e)∈localClass P H S R b B ∧ a-e∈B ∧ (a,a-e)∈H := by
  obtain ⟨j,hj,l,hl,k,hk,b,hb,hR,hpos,hpair',hcover,hZ,hFfloor,hJZ,hK,_hbFloor,_hlabelBudget,_hlocalFloor,hlocal⟩ :=
    source_local_trim hT hn he hC hU hp hP hPlo hsmall hN hNheight h4 h8 trace
  let ws := trimHeightGroup us j
  let W := trimEdgeUnion ws
  let F := selectedEdges W l
  let H := offEdges F
  let bs := ws.map fun u => u.vertices
  let S := overlapClass P H k
  let R := trimRatio (2^l) (2^k)
  let s := targetSize n ε C T j
  have hd : bs.Pairwise (fun B C => Disjoint B C) := by
    change (ws.map fun u => u.vertices).Pairwise _
    exact List.pairwise_map.mpr ((trim_trace_disjoint trace).sublist List.filter_sublist)
  have hHW : H⊆W := (filter_subset _ _).trans (filter_subset _ _)
  have hH : H⊆pairUnion bs := by
    intro p hp'
    obtain ⟨u,hu,hp''⟩ := (union_mem ws p).mp (hHW hp')
    exact (pair_union_mem bs p).mpr ⟨u.vertices,List.mem_map.mpr ⟨u,hu,rfl⟩,
      mem_product.mp (u.edge_endpoints hp'')⟩
  have hbs : ∀ B∈bs,B⊆P ∧ B.card=s := by
    intro B hB
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hB
    have hh : u.parent.height=j := by
      simpa using (List.mem_filter.mp hu).2
    exact ⟨u.vertices_source.trans u.parent.source_sub,by rw [u.size_eq,hh]⟩
  obtain ⟨hcount,hw⟩ := selected_family_witness P H S bs hd hH R b s
    (16*(bucketCount P)^2*P.card) hbs hpos hcover
  exact ⟨j,hj,l,hl,k,hk,b,hb,hR,hpair',hcount,hw⟩
end Source

#print axioms unique_block
#print axioms end_in_block
#print axioms local_anchor_exact
#print axioms local_common_exact
#print axioms overlap_cap
#print axioms class_capacity
#print axioms family_capacity
#print axioms fixed_label
#print axioms fixed_anchor
#print axioms energy_from_pairs
#print axioms anchor_energy
#print axioms local_block_witness
#print axioms selected_family_witness
#print axioms source_fixed_anchor
end SpectrumFixedAnchor

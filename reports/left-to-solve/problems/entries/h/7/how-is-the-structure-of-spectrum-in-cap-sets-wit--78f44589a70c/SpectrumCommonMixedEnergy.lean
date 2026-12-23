import SpectrumCommonLabels

/-! Select dense survivors of the common-pool restriction. Every
retained block is an original block, and each recovered row keeps its
actual anchor and endpoint witnesses. -/
noncomputable section
open scoped Classical BigOperators
open Finset Module SpectrumRankBudget SpectrumRankLocalCover SpectrumComityScale
open SpectrumLocalComity SpectrumLocalOverlapTrim SpectrumFixedAnchor
open SpectrumDifferenceFibers SpectrumCommonAnchors SpectrumOverlapBand
open SpectrumRecoveredScale SpectrumComity SpectrumHeightOrbit SpectrumOrbitBudget
open SpectrumTerminalScale SpectrumDisjointBlocks SpectrumBlockScale SpectrumCommonDisplacements
open SpectrumQuantitativeTrace SpectrumTrimmedOrbit SpectrumTrimmedFamily
open SpectrumDenseSelectedBlocks SpectrumRestrictedGraph SpectrumColumnExtraction RestrictedGraphPaths
open SpectrumLocalSpan SpectrumCommonLabels
namespace SpectrumCommonMixedEnergy
set_option maxHeartbeats 1800000

section Mass
variable {I : Type*} [DecidableEq I]

def heavyBlocks (J : Finset I) (w : I → ℕ) (M : ℕ) : Finset I :=
  J.filter fun i=>M≤4*J.card*w i

/-- After half the pair mass survives, keep only blocks carrying their
own share. The discarded blocks cost at most another quarter. -/
theorem heavy_mass (J₀ : Finset I) (w : I → ℕ) (M : ℕ)
    (hI : J₀.Nonempty) (hM : 0<M) (h : M≤2*(∑ i∈J₀,w i)) :
    let J := heavyBlocks J₀ w M
    J.Nonempty ∧ J⊆J₀ ∧ M≤4*(∑ i∈J,w i) ∧
    ∀ i∈J,M≤4*J₀.card*w i := by
  let J := heavyBlocks J₀ w M
  let K := J₀.filter fun i=>¬M≤4*J₀.card*w i
  have hsplit : (∑ i∈J,w i)+(∑ i∈K,w i)=∑ i∈J₀,w i := by
    unfold J K heavyBlocks
    exact sum_filter_add_sum_filter_not J₀ _ _
  have hK : 4*J₀.card*(∑ i∈K,w i)≤J₀.card*M := calc
    _ = ∑ i∈K,4*J₀.card*w i := by rw [mul_sum]
    _ ≤ ∑ _i∈K,M := sum_le_sum fun i hi=>by have := (mem_filter.mp hi).2; omega
    _ = K.card*M := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (card_le_card (filter_subset _ _))
  have hh : 4*(∑ i∈K,w i)≤M := by
    apply Nat.le_of_mul_le_mul_left _ (card_pos.mpr hI)
    simpa [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using hK
  have hJ : M≤4*(∑ i∈J,w i) := by omega
  have hJne : J.Nonempty := by
    by_contra hne
    have hz : J=∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    rw [hz,sum_empty,mul_zero] at hJ
    omega
  exact ⟨hJne,filter_subset _ _,hJ,fun i hi=>(mem_filter.mp hi).2⟩
end Mass

section Geometry
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

def goodAnchors (B : Finset G) (H : Finset (G × G)) (d : G) (Y : Finset G) (R : ℕ) : Finset G :=
  (graphAnchor B H d).filter fun a=>Y.card≤4*R*(atAnchor B H Y a).card

/-- Many actual anchors carry a large slice of the same recovered row.
The bound uses the upper local fiber size, not a uniformity assumption. -/
theorem many_anchors (B : Finset G) (H : Finset (G × G)) (d : G)
    (Y : Finset G) {v R : ℕ}
    (hv : 0<v) (hR : 0<R) (hY : Y.Nonempty)
    (hlo : ∀ e∈Y,v≤(graphCommon B H d e).card)
    (hhi : (graphAnchor B H d).card≤2*R*v) :
    v≤2*(goodAnchors B H d Y R).card := by
  let A := graphAnchor B H d
  let w := fun a=> (atAnchor B H Y a).card
  let J := goodAnchors B H d Y R
  let K := A.filter fun a=>¬Y.card≤4*R*w a
  have hmass : Y.card*v≤∑ a∈A,w a := by
    calc
      _ = ∑ _e∈Y,v := by simp [mul_comm]
      _ ≤ ∑ e∈Y,(graphCommon B H d e).card := sum_le_sum hlo
      _ = ∑ e∈Y,∑ a∈A,(if a∈graphAnchor B H e then 1 else 0 : ℕ) := by
        apply sum_congr rfl
        intro e _
        unfold graphCommon
        rw [card_eq_sum_ones,←sum_filter]
        congr 1
      _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro a _
        change _=(atAnchor B H Y a).card
        rw [atAnchor,card_eq_sum_ones,sum_filter]
  have hsplit : (∑ a∈J,w a)+(∑ a∈K,w a)=∑ a∈A,w a := by
    unfold J K goodAnchors A
    exact sum_filter_add_sum_filter_not _ _ _
  have hJ : (∑ a∈J,w a)≤J.card*Y.card := calc
    _ ≤ ∑ _a∈J,Y.card := sum_le_sum fun a _=>card_le_card (filter_subset _ _)
    _ = _ := by simp
  have hK : 4*R*(∑ a∈K,w a)≤A.card*Y.card := calc
    _ = ∑ a∈K,4*R*w a := by rw [mul_sum]
    _ ≤ ∑ _a∈K,Y.card := sum_le_sum fun a ha=>by have := (mem_filter.mp ha).2; omega
    _ = K.card*Y.card := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (card_le_card (filter_subset _ _))
  have ht : 4*R*(Y.card*v)≤4*R*(J.card*Y.card)+2*R*v*Y.card := calc
    _ ≤ 4*R*(∑ a∈A,w a) := Nat.mul_le_mul_left _ hmass
    _ = 4*R*(∑ a∈J,w a)+4*R*(∑ a∈K,w a) := by rw [←hsplit,mul_add]
    _ ≤ 4*R*(J.card*Y.card)+A.card*Y.card := Nat.add_le_add (Nat.mul_le_mul_left _ hJ) hK
    _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_right _ hhi) _
  have hcancel : (2*R*Y.card)*v≤(2*R*Y.card)*(2*J.card) := by
    have he1 : 4*R*(Y.card*v)=2*((2*R*Y.card)*v) := by ring
    have he2 : 4*R*(J.card*Y.card)=(2*R*Y.card)*(2*J.card) := by ring
    have he3 : 2*R*v*Y.card=(2*R*Y.card)*v := by ring
    rw [he1,he2,he3] at ht
    omega
  exact Nat.le_of_mul_le_mul_left hcancel (Nat.mul_pos (Nat.mul_pos (by decide) hR) (card_pos.mpr hY))

/-- Reflection of the first summand and exchange of the second
endpoints recovers a quadruple of the unreflected pair of sets. -/
theorem reflected_energy_le (Y A : Finset G) (a : G) :
    MixedEnergyGraph.energy (Y.image fun e=>a-e) A≤MixedEnergyGraph.energy Y A := by
  unfold MixedEnergyGraph.energy
  let f : ((G × G) × (G × G)) → ((G × G) × (G × G)) :=
    fun p=>((a-p.1.1,p.2.2),(a-p.2.1,p.1.2))
  apply card_le_card_of_injOn f
  · intro p hp
    obtain ⟨hm,he⟩ := mem_filter.mp hp
    obtain ⟨h1,h2⟩ := mem_product.mp hm
    obtain ⟨hy1,hA1⟩ := mem_product.mp h1
    obtain ⟨hy2,hA2⟩ := mem_product.mp h2
    obtain ⟨e1,he1,heq1⟩ := mem_image.mp hy1
    obtain ⟨e2,he2,heq2⟩ := mem_image.mp hy2
    have hh1 : a-p.1.1=e1 := by rw [←heq1]; abel
    have hh2 : a-p.2.1=e2 := by rw [←heq2]; abel
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr ⟨by change a-p.1.1∈Y; rwa [hh1],hA2⟩,
      mem_product.mpr ⟨by change a-p.2.1∈Y; rwa [hh2],hA1⟩⟩,?_⟩
    change (a-p.1.1)+p.2.2=(a-p.2.1)+p.1.2
    calc
      _ = a+p.2.2+p.1.2-(p.1.1+p.1.2) := by abel
      _ = a+p.2.2+p.1.2-(p.2.1+p.2.2) := by rw [he]
      _ = _ := by abel
  · intro p hp q hq h
    have h1 := congrArg (fun x=>a-x.1.1) h
    have h2 := congrArg (fun x=>a-x.2.1) h
    have h3 := congrArg (fun x=>x.2.2) h
    have h4 := congrArg (fun x=>x.1.2) h
    change a-(a-p.1.1)=a-(a-q.1.1) at h1
    change a-(a-p.2.1)=a-(a-q.2.1) at h2
    change p.1.2=q.1.2 at h3
    change p.2.2=q.2.2 at h4
    have he (x : G) : a-(a-x)=x := by abel
    rw [he,he] at h1 h2
    exact Prod.ext (Prod.ext h1 h3) (Prod.ext h2 h4)

/-- Each actual local intersection gives a witnessed pair (a-e,x)
whose sum is in a+B; reflect the recovered labels back after counting. -/
theorem label_mixed_energy (B : Finset G) (K : Finset (G × G))
    (hK : K⊆B ×ˢ B) (d a : G) (Y D : Finset G) (v : ℕ)
    (hYD : Y⊆D)
    (hlo : ∀ e∈Y,v≤(graphCommon B K d e).card) :
    (Y.card*v)^2≤B.card*MixedEnergyGraph.energy D (graphAnchor B K d) := by
  let A := graphAnchor B K d
  let X := Y.image fun e=>a-e
  let W := anchorPairs B K d a Y
  let Z := B.image fun c=>a+c
  have hZcard : Z.card=B.card := card_image_of_injective _ (fun x y h => add_left_cancel h)
  have hW : W⊆X ×ˢ A := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    obtain ⟨hy,hA⟩ := mem_product.mp (mem_filter.mp hq).1
    exact mem_product.mpr ⟨mem_image_of_mem _ hy,hA⟩
  have hZ : ∀ p∈W,pairSum p∈Z := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    have he := (mem_filter.mp (mem_filter.mp hq).2).2
    exact mem_image.mpr ⟨q.2-q.1,(mem_product.mp (hK he)).2,by change a+(q.2-q.1)=(a-q.1)+q.2; abel⟩
  have hcard : Y.card*v≤W.card := by
    unfold W anchorPairs
    have hi : Function.Injective (fun p : G × G => (a-p.1,p.2)) := by
      intro x y h
      have hfirst : a-x.1=a-y.1 := congrArg (fun z : G × G=>z.1) h
      have hsecond := congrArg (fun z : G × G=>z.2) h
      change x.2=y.2 at hsecond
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
        rw [hh,card_image_of_injective _ (fun x y h=>congrArg Prod.snd h)]
        exact hlo e he
  have hh := energy_from_pairs X A Z W hW hZ
  rw [hZcard] at hh
  have hm : MixedEnergyGraph.energy Y A≤MixedEnergyGraph.energy D A := by
    unfold MixedEnergyGraph.energy
    apply card_le_card
    intro p hp
    obtain ⟨hm,he⟩ := mem_filter.mp hp
    obtain ⟨h1,h2⟩ := mem_product.mp hm
    exact mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_product.mpr ⟨hYD (mem_product.mp h1).1,(mem_product.mp h1).2⟩,
       mem_product.mpr ⟨hYD (mem_product.mp h2).1,(mem_product.mp h2).2⟩⟩,he⟩
  calc
    _ ≤ W.card^2 := Nat.pow_le_pow_left hcard 2
    _ ≤ B.card*MixedEnergyGraph.energy X A := hh
    _ ≤ B.card*MixedEnergyGraph.energy Y A := Nat.mul_le_mul_left _ (reflected_energy_le Y A a)
    _ ≤ _ := Nat.mul_le_mul_left _ hm

end Geometry

section Geometry
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- Recover a whole set of original anchors, all in the same actual
local fiber. Each has a large slice of the surviving common labels. -/
theorem filtered_rows (B : Finset G) (K Q : Finset (G × G)) (D : Finset G) (v R : ℕ)
    (hK : K⊆B ×ˢ B) (hv : 0<v) (hR : 0<R) (hQ : Q.Nonempty) (hQD : Q⊆D ×ˢ D)
    (hlo : ∀ p∈Q,v≤(graphCommon B K p.1 p.2).card)
    (hhi : ∀ p∈Q,(graphCommon B K p.1 p.2).card<2*v)
    (hsub : ∀ p∈Q,(graphAnchor B K p.1).card≤R*(graphCommon B K p.1 p.2).card) :
    ∃ d∈Q.image Prod.fst, ∃ C : Finset G,
      let A := graphAnchor B K d
      C⊆A ∧ A⊆B ∧ v≤A.card ∧ A.card≤2*R*v ∧ v≤2*C.card ∧
      ∀ a∈C, ∃ Y : Finset G,
        Y=atAnchor B K (localRow Q d) a ∧ Y⊆D ∧
        Q.card*v≤4*R*B.card^2*Y.card ∧
        (Y.card*v)^2≤B.card*MixedEnergyGraph.energy Y A ∧
        (Y.card*v)^2≤B.card*MixedEnergyGraph.energy D A ∧
        (Y.card*v)^2≤B.card*MixedEnergyGraph.energy B A ∧
        ∀ e∈Y,(d,e)∈Q ∧ a-e∈B ∧ (a,a-e)∈K := by
  obtain ⟨d,hd',hrow⟩ := fixed_label B K Q v hK hv hQ hlo
  let A := graphAnchor B K d
  let Y₀ := localRow Q d
  let C := goodAnchors B K d Y₀ R
  have hYQ (e : G) (he : e∈Y₀) : (d,e)∈Q := by
    change e∈(Q.filter fun p=>p.1=d).image Prod.snd at he
    obtain ⟨p,hp,heq⟩ := mem_image.mp he
    have hpq : p∈Q := (mem_filter.mp hp).1
    have hp1 : p.1=d := (mem_filter.mp hp).2
    have he' : (d,e)=p := Prod.ext hp1.symm heq.symm
    rwa [he']
  have hYne : Y₀.Nonempty := by
    obtain ⟨p,hp,hr⟩ := mem_image.mp hd'
    change ((Q.filter fun q=>q.1=d).image Prod.snd).Nonempty
    exact ⟨p.2,mem_image.mpr ⟨p,mem_filter.mpr ⟨hp,hr⟩,rfl⟩⟩
  obtain ⟨p,hp,hpd⟩ := mem_image.mp hd'
  have hAlo : v≤A.card := by
    have hh := hlo p hp
    rw [hpd] at hh
    exact hh.trans (card_le_card inter_subset_left)
  have hAhi : A.card≤2*R*v := by
    have h1 := hsub p hp
    have h2 := hhi p hp
    rw [hpd] at h1 h2
    exact h1.trans (by simpa [mul_assoc,mul_comm,mul_left_comm] using Nat.mul_le_mul_left R h2.le)
  have hC : v≤2*C.card := many_anchors B K d Y₀ hv hR hYne (fun e he=>hlo _ (hYQ e he)) hAhi
  have hCA : C⊆A := by unfold C goodAnchors A; exact filter_subset _ _
  have hAB : A⊆B := by unfold A graphAnchor; exact filter_subset _ _
  refine ⟨d,hd',C,hCA,hAB,hAlo,hAhi,hC,?_⟩
  intro a hCa
  let Y := atAnchor B K Y₀ a
  have haRow : Y₀.card≤4*R*Y.card := by
    change a∈(graphAnchor B K d).filter (fun a=>Y₀.card≤4*R*(atAnchor B K Y₀ a).card) at hCa
    exact (mem_filter.mp hCa).2
  have hYsub : Y⊆Y₀ := filter_subset _ _
  have hYD : Y⊆D := fun e he=>(mem_product.mp (hQD (hYQ e (hYsub he)))).2
  have hYe (e : G) (he : e∈Y) : (d,e)∈Q := hYQ e (hYsub he)
  have hYa (e : G) (he : e∈Y) : a∈graphAnchor B K e := by
    change e∈Y₀.filter (fun e=>a∈graphAnchor B K e) at he
    exact (mem_filter.mp he).2
  have hrow' : Q.card*v≤4*R*B.card^2*Y.card := calc
    _ ≤ Y₀.card*B.card^2 := hrow
    _ ≤ (4*R*Y.card)*B.card^2 := Nat.mul_le_mul_right _ haRow
    _ = _ := by ring
  have hYY (e : G) (he : e∈Y) : v≤(graphCommon B K d e).card := hlo (d,e) (hYe e he)
  have hEY := label_mixed_energy B K hK d a Y Y v (le_refl Y) hYY
  have hED := label_mixed_energy B K hK d a Y D v hYD hYY
  have hEB := anchor_energy B K hK d a Y v hYa hYY
  refine ⟨Y,rfl,hYD,hrow',hEY,hED,hEB,?_⟩
  intro e he
  have hp := (mem_filter.mp (hYa e he)).2
  exact ⟨hYe e he,(mem_product.mp (hK hp)).2,hp⟩

theorem filtered_local_witness (P : Finset G) (H S : Finset (G × G))
    (bs : List (Finset G)) (hd : bs.Pairwise fun B C=>Disjoint B C)
    (hH : H⊆pairUnion bs) {B : Finset G} (hB : B∈bs) (hBP : B⊆P)
    (R b : ℕ) (D : Finset G)
    (hR : 0<R) (hQ : (retainPairs (localClass P H S R b B) D).Nonempty) :
    let K := localGraph H B
    let Q := retainPairs (localClass P H S R b B) D
    let v := 2^b
    ∃ d∈Q.image Prod.fst, ∃ C : Finset G,
      let A := graphAnchor B K d
      C⊆A ∧ A⊆B ∧ v≤A.card ∧ A.card≤2*R*v ∧ v≤2*C.card ∧
      ∀ a∈C, ∃ Y : Finset G,
        Y=atAnchor B K (localRow Q d) a ∧ Y⊆D ∧
        Q.card*v≤4*R*B.card^2*Y.card ∧
        (Y.card*v)^2≤B.card*MixedEnergyGraph.energy Y A ∧
        (Y.card*v)^2≤B.card*MixedEnergyGraph.energy D A ∧
        (Y.card*v)^2≤B.card*MixedEnergyGraph.energy B A ∧
        ∀ e∈Y,(d,e)∈Q ∧ a-e∈B ∧ (a,a-e)∈H := by
  let K := localGraph H B
  let Q := retainPairs (localClass P H S R b B) D
  let v : ℕ := 2^b
  have hK : K⊆B ×ˢ B := inter_subset_right
  have hv : 0<v := Nat.pow_pos (by decide)
  have hQsub : Q⊆localClass P H S R b B := filter_subset _ _
  have hc (p : G × G) : commonSize P H B p=(graphCommon B K p.1 p.2).card :=
    congrArg Finset.card (local_common_exact P H bs hd hH hB hBP p)
  have ha (d : G) : anchorSize P H B d=(graphAnchor B K d).card :=
    congrArg Finset.card (local_anchor_exact P H bs hd hH hB hBP d)
  have hlo (p : G × G) (hp : p∈Q) : v≤(graphCommon B K p.1 p.2).card := by
    rw [←hc]; exact (local_class_bounds P H S R b B p (hQsub hp)).2.1
  have hhi (p : G × G) (hp : p∈Q) : (graphCommon B K p.1 p.2).card<2*v := by
    rw [←hc]
    simpa [v,pow_succ,mul_comm] using (local_class_bounds P H S R b B p (hQsub hp)).2.2.1
  have hsub (p : G × G) (hp : p∈Q) : (graphAnchor B K p.1).card≤R*(graphCommon B K p.1 p.2).card := by
    rw [←ha,←hc]
    exact (local_class_bounds P H S R b B p (hQsub hp)).2.2.2.1
  have hQD : Q⊆D ×ˢ D := fun p hp=>mem_product.mpr (mem_filter.mp hp).2
  obtain ⟨d,hd',C,hCA,hAB,hAlo,hAhi,hC,hY⟩ := filtered_rows B K Q D v R hK hv hR hQ hQD hlo hhi hsub
  refine ⟨d,hd',C,hCA,hAB,hAlo,hAhi,hC,?_⟩
  intro a ha
  obtain ⟨Y,hYeq,hYD,hrow,hEY,hED,hEB,hend⟩ := hY a ha
  exact ⟨Y,hYeq,hYD,hrow,hEY,hED,hEB,fun e he=>⟨(hend e he).1,(hend e he).2.1,(mem_inter.mp (hend e he).2.2).1⟩⟩

end Geometry

section Source
variable {G 𝔽 : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
  [Field 𝔽] [Module 𝔽 G] [Module.Finite 𝔽 G]

theorem source_common_mixed_energy {Delta P : Finset G} {T : ℕ} {n ε C U : ℝ}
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
         ∃ d∈(Q' B).image Prod.fst, ∃ C : Finset G,
         let A := graphAnchor B (localGraph H B) d
         C⊆A ∧ A⊆B ∧ 2^b≤A.card ∧ A.card≤2*R*2^b ∧ 2^b≤2*C.card ∧
         ∀ a∈C, ∃ Y : Finset G,
           Y=atAnchor B (localGraph H B) (localRow (Q' B) d) a ∧ Y⊆D ∧
           (s:ℝ)≤4096*(R:ℝ)*Z^2*(bucketCount P:ℝ)^2*(Y.card:ℝ) ∧
           (Y.card*2^b)^2≤s*MixedEnergyGraph.energy Y A ∧
           (Y.card*2^b)^2≤s*MixedEnergyGraph.energy D A ∧
           (Y.card*2^b)^2≤s*MixedEnergyGraph.energy B A ∧
           ∀ e∈Y,(d,e)∈Q' B ∧ a-e∈B ∧ (a,a-e)∈H) ∧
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
  obtain ⟨hNs,hNsRank,hNr,hNrRank,hW,j,hj,l,hl,k,hk,b,hb,hR,hL,hLmax,hZ,hJZ,hFfloor,hK,hbFloor,hvs,hpair,hcount,hlabel,hclass,hcommon,hlocal⟩ :=
    source_common_label_pool (𝔽:=𝔽) hT hn he hC hU hp hP hPlo hsmall hN hNheight h4 h8 hPD
      hsteps hθ hθmax he6 heθ hmθ hδ hδθ hNrank hNspan hsparse trace
  refine ⟨hNs,hNsRank,hNr,hNrRank,hW,j,hj,l,hl,k,hk,b,hb,hR,hL,hLmax,hZ,hJZ,hFfloor,hK,hbFloor,hvs,hpair,hcount,hlabel,hclass,hcommon,?_,hlocal⟩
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
  let Q' := fun B=>retainPairs (Q B) D
  let tot := pairMass I Q
  let J := heavyBlocks I (fun B=>(Q' B).card) tot
  let bins := bucketCount P
  let v : ℕ := 2^b
  obtain ⟨hI,hDne,hDv,ht,hdOcc,hmass,hscale⟩ := hcommon
  have hbpair : bs.Pairwise (fun B C=>Disjoint B C) := by
    change (ws.map fun u=>u.vertices).Pairwise _
    exact List.pairwise_map.mpr ((trim_trace_disjoint trace).sublist List.filter_sublist)
  have hHW : H⊆W := (filter_subset _ _).trans (filter_subset _ _)
  have hH : H⊆pairUnion bs := by
    intro p hp'
    obtain ⟨u,hu,hp''⟩ := (union_mem ws p).mp (hHW hp')
    exact (pair_union_mem bs p).mpr ⟨u.vertices,List.mem_map.mpr ⟨u,hu,rfl⟩,
      mem_product.mp (u.edge_endpoints hp'')⟩
  have hdata : ∀ B∈I,B∈bs ∧ B⊆P ∧ B.card=s ∧ B.Nonempty := by
    intro B hB
    have hB' : B∈vs := List.mem_toFinset.mp hB
    obtain ⟨d,a,Y,x,T',K',X,D,hAB,hBP,hs,ha,_⟩ := hlocal B hB'
    have hb : B∈bs := (List.mem_filter.mp hB').1
    exact ⟨hb,hBP,hs,⟨a,hAB ha⟩⟩
  have hI' : I.Nonempty := hI
  obtain ⟨B0,hB0⟩ := hI'
  have hsp : 0<s := by rw [←(hdata B0 hB0).2.2.1]; exact card_pos.mpr (hdata B0 hB0).2.2.2
  have hsr : 0<(s:ℝ) := by exact_mod_cast hsp
  have hIp : 0<(I.card:ℝ) := by exact_mod_cast card_pos.mpr hI
  have hQpos : 0<(Q B0).card := by
    by_contra! hz
    have hh : (Q B0).card=0 := by omega
    have h := hclass B0 (List.mem_toFinset.mp hB0)
    change (s:ℝ)^3≤256*Z^2*(bins:ℝ)^2*(2:ℝ)^b*((Q B0).card:ℝ) at h
    rw [hh,Nat.cast_zero,mul_zero] at h
    exact (not_le_of_gt (pow_pos hsr 3)) h
  have htot : 0<tot := by
    unfold tot pairMass
    exact hQpos.trans_le (single_le_sum (f:=fun B=>(Q B).card) (fun B hB=>Nat.zero_le _) hB0)
  obtain ⟨hJ,hJI,hJmass,hJfloor⟩ := heavy_mass I (fun B=>(Q' B).card) tot hI htot hmass
  have htotFloor : (I.card:ℝ)*(s:ℝ)^3≤256*Z^2*(bins:ℝ)^2*(v:ℝ)*(tot:ℝ) := calc
    _ = ∑ _B∈I,(s:ℝ)^3 := by simp [mul_comm]
    _ ≤ ∑ B∈I,256*Z^2*(bins:ℝ)^2*(v:ℝ)*((Q B).card:ℝ) :=
      sum_le_sum fun B hB=>by
        have hh := hclass B (List.mem_toFinset.mp hB)
        simpa [bins,v] using hh
    _ = _ := by unfold tot pairMass; push_cast; rw [mul_sum]
  have hlocalFloor : ∀ B∈J,(s:ℝ)^3≤1024*Z^2*(bins:ℝ)^2*(v:ℝ)*((Q' B).card:ℝ) := by
    intro B hB
    have hf : (tot:ℝ)≤4*(I.card:ℝ)*((Q' B).card:ℝ) := by exact_mod_cast hJfloor B hB
    apply le_of_mul_le_mul_left _ hIp
    calc
      _ ≤ 256*Z^2*(bins:ℝ)^2*(v:ℝ)*(tot:ℝ) := htotFloor
      _ ≤ 256*Z^2*(bins:ℝ)^2*(v:ℝ)*(4*(I.card:ℝ)*((Q' B).card:ℝ)) := by gcongr
      _ = _ := by ring
  have hcap : ∀ B∈I,v*(Q' B).card≤s^3 := by
    intro B hB
    obtain ⟨hB',hBP,hs,_⟩ := hdata B hB
    have hh := class_capacity P H S bs hbpair hH hB' hBP R b
    rw [hs] at hh
    unfold localClassMass at hh
    calc
      _ = ∑ _p∈Q' B,v := by simp [mul_comm]
      _ ≤ ∑ p∈Q' B,commonSize P H B p := sum_le_sum fun p hp=> (local_class_bounds P H S R b B p (mem_filter.mp hp).1).2.1
      _ ≤ ∑ p∈localClass P H S R b B,commonSize P H B p :=
        sum_le_sum_of_subset (filter_subset _ _)
      _ ≤ _ := hh
  have hJcount : (I.card:ℝ)≤1024*Z^2*(bins:ℝ)^2*(J.card:ℝ) := by
    have hJmass' : (tot:ℝ)≤4*(pairMass J Q':ℝ) := by exact_mod_cast hJmass
    have hsum : (v:ℝ)*(pairMass J Q':ℝ)≤(J.card:ℝ)*(s:ℝ)^3 := by
      unfold pairMass
      push_cast
      rw [mul_sum]
      calc
        _ ≤ ∑ _B∈J,(s:ℝ)^3 := sum_le_sum fun B hB=>by exact_mod_cast hcap B (hJI hB)
        _ = _ := by simp [mul_comm]
    apply le_of_mul_le_mul_right _ (by positivity : 0<(s:ℝ)^3)
    calc
      _ ≤ 256*Z^2*(bins:ℝ)^2*(v:ℝ)*(tot:ℝ) := htotFloor
      _ ≤ 256*Z^2*(bins:ℝ)^2*(v:ℝ)*(4*(pairMass J Q':ℝ)) := by gcongr
      _ = 1024*Z^2*(bins:ℝ)^2*((v:ℝ)*(pairMass J Q':ℝ)) := by ring
      _ ≤ 1024*Z^2*(bins:ℝ)^2*((J.card:ℝ)*(s:ℝ)^3) := by gcongr
      _ = _ := by ring
  refine ⟨hJ,hJI,hJmass,hJcount,?_⟩
  intro B hB
  obtain ⟨hB',hBP,hs,_⟩ := hdata B (hJI hB)
  have hQne : (Q' B).Nonempty := by
    apply card_pos.mp
    by_contra! hz
    have hh : (Q' B).card=0 := by omega
    have he := hlocalFloor B hB
    rw [hh,Nat.cast_zero,mul_zero] at he
    exact (not_le_of_gt (pow_pos hsr 3)) he
  have hRpos : 0<R := by unfold R trimRatio; exact Nat.succ_pos _
  obtain ⟨d,hd',C,hCA,hAB,hAlo,hAhi,hC,hY⟩ :=
    filtered_local_witness P H S bs hbpair hH hB' hBP R b D hRpos hQne
  refine ⟨hBP,hs,d,hd',C,hCA,hAB,hAlo,hAhi,hC,?_⟩
  intro a ha
  obtain ⟨Y,hYeq,hYD,hrow,hEY,hED,hEB,hend⟩ := hY a ha
  have hrow' : ((Q' B).card:ℝ)*(v:ℝ)≤4*(R:ℝ)*(s:ℝ)^2*(Y.card:ℝ) := by
    rw [←hs]; exact_mod_cast hrow
  have hYlower : (s:ℝ)≤4096*(R:ℝ)*Z^2*(bins:ℝ)^2*(Y.card:ℝ) := by
    apply le_of_mul_le_mul_left _ (by positivity : 0<(s:ℝ)^2)
    calc
      _ = (s:ℝ)^3 := by ring
      _ ≤1024*Z^2*(bins:ℝ)^2*(v:ℝ)*((Q' B).card:ℝ) := hlocalFloor B hB
      _ =1024*Z^2*(bins:ℝ)^2*(((Q' B).card:ℝ)*(v:ℝ)) := by ring
      _ ≤1024*Z^2*(bins:ℝ)^2*(4*(R:ℝ)*(s:ℝ)^2*(Y.card:ℝ)) := by gcongr
      _ = _ := by ring
  rw [hs] at hEY hED hEB
  exact ⟨Y,hYeq,hYD,hYlower,hEY,hED,hEB,hend⟩

#print axioms heavy_mass
#print axioms many_anchors
#print axioms reflected_energy_le
#print axioms label_mixed_energy
#print axioms filtered_local_witness
#print axioms source_common_mixed_energy
end Source
end SpectrumCommonMixedEnergy

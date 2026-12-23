import SpectrumCommonSecondLevel

/-! Open the entire original block before choosing a label at each
anchor. A single label fiber is not an adequate anchor population.
The following counts every admitted (anchor, ordered label pair) once. -/
noncomputable section
open scoped Classical BigOperators
open Finset Module SpectrumLocalComity SpectrumLocalOverlapTrim
open SpectrumFixedAnchor SpectrumCommonLabels SpectrumCommonMixedEnergy
open SpectrumFirstLevelPool SpectrumSecondLevelPool SpectrumCommonSecondLevel SpectrumCommonDisplacements
namespace SpectrumAllAnchors
set_option maxHeartbeats 1500000
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

def pairsAt (B : Finset G) (K Q : Finset (G × G)) (a : G) :=
  Q.filter fun p=>a∈graphAnchor B K p.1 ∧ a∈graphAnchor B K p.2

def activeAnchors (B : Finset G) (K Q : Finset (G × G)) (v : ℕ) :=
  B.filter fun a=> Q.card*v≤2*B.card*(pairsAt B K Q a).card

theorem pair_total (B : Finset G) (K Q : Finset (G × G)) :
    (∑ a∈B,(pairsAt B K Q a).card)=
      ∑ p∈Q,(graphCommon B K p.1 p.2).card := by
  unfold pairsAt
  simp only [card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro p hp
  have h : B.filter (fun a=>a∈graphAnchor B K p.1 ∧ a∈graphAnchor B K p.2)=
      graphCommon B K p.1 p.2 := by
    ext a
    simp only [mem_filter,graphCommon,mem_inter]
    constructor
    · exact fun h=>h.2
    · intro h
      exact ⟨(mem_filter.mp h.1).1,h⟩
  rw [←card_filter,h]

/-- Both label endpoints are recovered inside B by subtraction from a.
This bounds a pair fiber without counting outside the original graph. -/
theorem pair_capacity (B : Finset G) (K Q : Finset (G × G))
    (hK : K⊆B ×ˢ B) (a : G) : (pairsAt B K Q a).card≤B.card^2 := by
  have hinj : Set.InjOn (fun p : G × G=>(a-p.1,a-p.2)) (pairsAt B K Q a) := by
    intro p hp q hq he
    exact Prod.ext (sub_right_inj.mp (congrArg Prod.fst he))
      (sub_right_inj.mp (congrArg Prod.snd he))
  have hsub : (pairsAt B K Q a).image (fun p : G × G=>(a-p.1,a-p.2))⊆B ×ˢ B := by
    intro q hq
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
    have hp' := (mem_filter.mp hp).2
    exact mem_product.mpr ⟨(mem_product.mp (hK (mem_filter.mp hp'.1).2)).2,
      (mem_product.mp (hK (mem_filter.mp hp'.2).2)).2⟩
  rw [←card_image_of_injOn hinj]
  simpa [pow_two] using card_le_card hsub

/-- The active anchor population is bounded from the entire block's
pair mass, rather than the size of one fixed graph fiber. -/
theorem active_count (B : Finset G) (K Q : Finset (G × G)) {v : ℕ}
    (hB : B.Nonempty) (hK : K⊆B ×ˢ B) (hlo : ∀ p∈Q,v≤(graphCommon B K p.1 p.2).card) :
    Q.card*v≤2*(activeAnchors B K Q v).card*B.card^2 := by
  let C := activeAnchors B K Q v
  let bad := B.filter fun a=>¬Q.card*v≤2*B.card*(pairsAt B K Q a).card
  let w := fun a=>(pairsAt B K Q a).card
  have hmass : Q.card*v≤∑ a∈B,w a := by
    unfold w
    rw [pair_total]
    simpa using sum_le_sum (s:=Q) hlo
  have hsplit : (∑ a∈C,w a)+(∑ a∈bad,w a)=∑ a∈B,w a := by
    unfold C bad activeAnchors w
    exact sum_filter_add_sum_filter_not B _ _
  have hbad : 2*B.card*(∑ a∈bad,w a)≤B.card*(Q.card*v) := calc
    _ = ∑ a∈bad,2*B.card*w a := by rw [mul_sum]
    _ ≤ ∑ _a∈bad,Q.card*v := sum_le_sum fun a ha=>by
      have h := (mem_filter.mp ha).2
      exact (lt_of_not_ge h).le
    _ = bad.card*(Q.card*v) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (card_le_card (filter_subset _ _))
  have hbad' : 2*(∑ a∈bad,w a)≤Q.card*v := by
    apply Nat.le_of_mul_le_mul_left (c:=B.card) _ (card_pos.mpr hB)
    simpa [mul_comm,mul_assoc,mul_left_comm] using hbad
  have hkeep : Q.card*v≤2*(∑ a∈C,w a) := by omega
  calc
    _ ≤2*(∑ a∈C,w a) := hkeep
    _ ≤2*(∑ _a∈C,B.card^2) := Nat.mul_le_mul_left _ (sum_le_sum fun a _=>pair_capacity B K Q hK a)
    _ = _ := by simp [C,mul_assoc]

/-- At each anchor choose a row from its own pair fiber. Every row
label retains its original ordered pair and its reflected endpoint. -/
theorem choose_row (B : Finset G) (K Q : Finset (G × G)) (a : G)
    (hK : K⊆B ×ˢ B) (hQ : (pairsAt B K Q a).Nonempty) :
    ∃ d∈(pairsAt B K Q a).image Prod.fst,
      let Y := localRow (pairsAt B K Q a) d
      (pairsAt B K Q a).card≤B.card*Y.card ∧
      ∀ e∈Y,(d,e)∈Q ∧ a∈graphAnchor B K d ∧ a∈graphAnchor B K e := by
  let F := pairsAt B K Q a
  let D := F.image Prod.fst
  have hD := hQ.image (Prod.fst : G × G → G)
  have hinj : Function.Injective (fun e : G=>a-e) := fun _ _ h=>sub_right_inj.mp h
  have hDsub : D.image (fun e=>a-e)⊆B := by
    intro x hx
    obtain ⟨e,he,rfl⟩ := mem_image.mp hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp he
    exact (mem_product.mp (hK (mem_filter.mp (mem_filter.mp hp).2.1).2)).2
  have hDcard : D.card≤B.card := by
    rw [←card_image_of_injective D hinj]
    exact card_le_card hDsub
  obtain ⟨d,hd,hmax⟩ := exists_max_image D (fun d=>(localRow F d).card) hD
  have hsum : F.card=∑ d∈D,(localRow F d).card := by
    simp_rw [row_mass]
    exact card_eq_sum_card_fiberwise (fun p hp=>mem_image_of_mem _ hp)
  have hcount : F.card≤B.card*(localRow F d).card := calc
    _ = ∑ e∈D,(localRow F e).card := hsum
    _ ≤ ∑ _e∈D,(localRow F d).card := sum_le_sum fun e he=>hmax e he
    _ = D.card*(localRow F d).card := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hDcard
  refine ⟨d,hd,hcount,?_⟩
  intro e he
  obtain ⟨p,hp,hpe⟩ := mem_image.mp he
  obtain ⟨hF,hpd⟩ := mem_filter.mp hp
  obtain ⟨hQ',hA⟩ := mem_filter.mp hF
  have hh : p=(d,e) := Prod.ext hpd hpe
  subst p
  exact ⟨hQ',hA.1,hA.2⟩

/-- Whole-block recovery: the two floors are for actual distinct
anchors and their actual rows, with a separately chosen d for each. -/
theorem all_rows (B D : Finset G) (K Q : Finset (G × G)) {v R : ℕ}
    (hB : B.Nonempty) (hQ : Q.Nonempty) (hv : 0<v)
    (hK : K⊆B ×ˢ B) (hQD : Q⊆D ×ˢ D)
    (hlo : ∀ p∈Q,v≤(graphCommon B K p.1 p.2).card)
    (hhi : ∀ p∈Q,(graphCommon B K p.1 p.2).card<2*v)
    (hsub : ∀ p∈Q,(graphAnchor B K p.1).card≤R*(graphCommon B K p.1 p.2).card) :
    let C := activeAnchors B K Q v
    C⊆B ∧ C.Nonempty ∧ Q.card*v≤2*C.card*B.card^2 ∧
    ∀ a∈C,∃ d∈(pairsAt B K Q a).image Prod.fst,
      let A := graphAnchor B K d
      let Y := localRow (pairsAt B K Q a) d
      a∈A ∧ A⊆B ∧ v≤A.card ∧ A.card≤2*R*v ∧ Y⊆D ∧
      Q.card*v≤2*B.card^2*Y.card ∧
      (Y.card*v)^2≤B.card*MixedEnergyGraph.energy Y A ∧
      ∀ e∈Y,(d,e)∈Q ∧ a-e∈B ∧ (a,a-e)∈K := by
  let C := activeAnchors B K Q v
  have hmass := active_count B K Q hB hK hlo
  have hpos : 0<Q.card*v := Nat.mul_pos (card_pos.mpr hQ) hv
  have hC : C.Nonempty := by
    apply card_pos.mp
    by_contra! hz
    have hz' : C.card=0 := by omega
    change Q.card*v≤2*C.card*B.card^2 at hmass
    rw [hz',mul_zero,zero_mul] at hmass
    omega
  refine ⟨filter_subset _ _,hC,hmass,?_⟩
  intro a ha
  have hf := (mem_filter.mp ha).2
  have hF : (pairsAt B K Q a).Nonempty := by
    apply card_pos.mp
    by_contra! hz
    have hz' : (pairsAt B K Q a).card=0 := by omega
    rw [hz',mul_zero] at hf
    omega
  obtain ⟨d,hd,hrow,hend⟩ := choose_row B K Q a hK hF
  let A := graphAnchor B K d
  let Y := localRow (pairsAt B K Q a) d
  obtain ⟨p,hp,hpd⟩ := mem_image.mp hd
  have hpQ := (mem_filter.mp hp).1
  have hpA := (mem_filter.mp hp).2.1
  have haA : a∈A := by simpa [A,hpd] using hpA
  have hAlo : v≤A.card := by
    have h := (hlo p hpQ).trans (card_le_card inter_subset_left)
    simpa [A,hpd] using h
  have hAhi : A.card≤2*R*v := by
    have h := (hsub p hpQ).trans (Nat.mul_le_mul_left R (hhi p hpQ).le)
    simpa [A,hpd,mul_assoc,mul_comm,mul_left_comm] using h
  have hYD : Y⊆D := fun e he=>(mem_product.mp (hQD (hend e he).1)).2
  have hfloor : Q.card*v≤2*B.card^2*Y.card := calc
    _ ≤2*B.card*(pairsAt B K Q a).card := hf
    _ ≤2*B.card*(B.card*Y.card) := Nat.mul_le_mul_left _ hrow
    _ = _ := by ring
  have hEY := label_mixed_energy B K hK d a Y Y v (le_refl Y) (fun e he=>hlo _ (hend e he).1)
  refine ⟨d,hd,haA,filter_subset _ _,hAlo,hAhi,hYD,hfloor,hEY,?_⟩
  intro e he
  have hh := (mem_filter.mp (hend e he).2.2).2
  exact ⟨(hend e he).1,(mem_product.mp (hK hh)).2,hh⟩

/-- A new label may be chosen at each anchor; the multiplicity cap
still concerns that same second-coordinate graph fiber. -/
theorem varying_incidence_cap (P B C : Finset G) (H S : Finset (G × G))
    (R b : ℕ) (d : G → G) (Y : G → Finset G)
    (hBP : B⊆P) (hCB : C⊆B)
    (hend : ∀ a∈C,∀ e∈Y a,(d a,e)∈localClass P H S R b B ∧ (a,a-e)∈H) :
    ∀ e : G,(C.filter fun a=>e∈Y a).card≤2*R*2^b := by
  intro e
  by_cases he : (C.filter fun a=>e∈Y a).Nonempty
  · obtain ⟨a,ha⟩ := he
    have hc := local_class_bounds P H S R b B (d a,e)
      (hend a (mem_filter.mp ha).1 e (mem_filter.mp ha).2).1
    have hsub : C.filter (fun a=>e∈Y a)⊆graphAnchor P H e∩B := by
      intro x hx
      obtain ⟨hxC,hxe⟩ := mem_filter.mp hx
      exact mem_inter.mpr ⟨mem_filter.mpr ⟨hBP (hCB hxC),(hend x hxC e hxe).2⟩,hCB hxC⟩
    calc
      _ ≤anchorSize P H B e := card_le_card hsub
      _ ≤R*commonSize P H B (d a,e) := hc.2.2.2.2
      _ ≤2*R*2^b := by
        have h := Nat.mul_le_mul_left R hc.2.2.1.le
        simpa [pow_succ,mul_assoc,mul_comm,mul_left_comm] using h
  · simp [Finset.not_nonempty_iff_eq_empty.mp he]

/-- The heavy block relation gives the missing pair count floor.
The filter uses the original total, so it can be replayed directly. -/
theorem heavy_pair_floor (I : Finset (Finset G)) (Q Q' : Finset G → Finset (G × G))
    {s bins v : ℕ} {Z : ℝ}
    (hI : I.Nonempty)
    (hclass : ∀ B∈I,(s:ℝ)^3≤256*Z^2*(bins:ℝ)^2*(v:ℝ)*((Q B).card:ℝ))
    {B : Finset G} (hB : B∈heavyBlocks I (fun B=>(Q' B).card) (pairMass I Q)) :
    (s:ℝ)^3≤1024*Z^2*(bins:ℝ)^2*(v:ℝ)*((Q' B).card:ℝ) := by
  have hIp : 0<(I.card:ℝ) := by exact_mod_cast card_pos.mpr hI
  have htotFloor : (I.card:ℝ)*(s:ℝ)^3≤256*Z^2*(bins:ℝ)^2*(v:ℝ)*(pairMass I Q:ℝ) := calc
    _ = ∑ _B∈I,(s:ℝ)^3 := by simp [mul_comm]
    _ ≤ ∑ B∈I,256*Z^2*(bins:ℝ)^2*(v:ℝ)*((Q B).card:ℝ) := sum_le_sum hclass
    _ = _ := by unfold pairMass; push_cast; rw [mul_sum]
  have hf : (pairMass I Q:ℝ)≤4*(I.card:ℝ)*((Q' B).card:ℝ) := by
    exact_mod_cast (mem_filter.mp hB).2
  apply le_of_mul_le_mul_left _ hIp
  calc
    _ ≤256*Z^2*(bins:ℝ)^2*(v:ℝ)*(pairMass I Q:ℝ) := htotFloor
    _ ≤256*Z^2*(bins:ℝ)^2*(v:ℝ)*(4*(I.card:ℝ)*((Q' B).card:ℝ)) := by gcongr
    _ = _ := by ring

theorem size_floor {s q v c bins : ℕ} {Z : ℝ} (hs : 0<s)
    (hscale : (s:ℝ)^3≤1024*Z^2*(bins:ℝ)^2*(v:ℝ)*(q:ℝ))
    (hc : q*v≤2*c*s^2) :
    (s:ℝ)≤2048*Z^2*(bins:ℝ)^2*(c:ℝ) := by
  have hc' : (q:ℝ)*v≤2*(c:ℝ)*(s:ℝ)^2 := by exact_mod_cast hc
  apply le_of_mul_le_mul_left _ (show 0<(s:ℝ)^2 by positivity)
  calc
    _ = (s:ℝ)^3 := by ring
    _ ≤1024*Z^2*(bins:ℝ)^2*(v:ℝ)*(q:ℝ) := hscale
    _ =1024*Z^2*(bins:ℝ)^2*((q:ℝ)*v) := by ring
    _ ≤1024*Z^2*(bins:ℝ)^2*(2*(c:ℝ)*(s:ℝ)^2) := by gcongr
    _ = _ := by ring

def wholeWitness (P B D : Finset G) (H S : Finset (G × G))
    (s bins R b L : ℕ) (Z : ℝ) : Prop :=
    let Q := retainPairs (localClass P H S R b B) D
    let K := localGraph H B
    let C := activeAnchors B K Q (2^b)
    C⊆B ∧ C.Nonempty ∧ (s:ℝ)≤2048*Z^2*(bins:ℝ)^2*(C.card:ℝ) ∧
    ∀ a∈C,∃ d∈(pairsAt B K Q a).image Prod.fst,
      let A := graphAnchor B K d
      let Y := localRow (pairsAt B K Q a) d
      a∈A ∧ A⊆B ∧ 2^b≤A.card ∧ A.card≤2*R*2^b ∧ Y⊆D ∧
      (s:ℝ)≤2048*Z^2*(bins:ℝ)^2*(Y.card:ℝ) ∧
      (Y.card*2^b)^2≤s*MixedEnergyGraph.energy Y A ∧
      (MixedEnergyGraph.energy Y A)^2≤4*A.card^2*Y.card*
        MixedEnergyGraph.energy Y (MixedEnergyGraph.popular B (MixedEnergyGraph.threshold B (64*L))) ∧
      Y.card^3*(2^b)^2≤16*R^2*s^2*
        MixedEnergyGraph.energy Y (MixedEnergyGraph.popular B (MixedEnergyGraph.threshold B (64*L))) ∧
      ∀ e∈Y,(d,e)∈Q ∧ a-e∈B ∧ (a,a-e)∈H

/-- Whole-block row recovery in the original local class, with the
same quantitative energy transfer into the original first-level pool. -/
theorem all_local_rows (P B D : Finset G) (H S : Finset (G × G))
    (bs : List (Finset G)) (hdis : bs.Pairwise fun B C=>Disjoint B C)
    (hH : H⊆pairUnion bs) (hB : B∈bs) (hBP : B⊆P)
    {s bins R b L : ℕ} {Z : ℝ} (hs : B.card=s) (hsp : 0<s)
    (hR : 0<R) (hZ : 1≤Z) (hL : L=SpectrumRestrictedGraph.graphLoss R bins Z)
    (hLpos : 0<L)
    (hfloor : (s:ℝ)^3≤1024*Z^2*(bins:ℝ)^2*(2:ℝ)^b*
      ((retainPairs (localClass P H S R b B) D).card:ℝ)) :
    wholeWitness P B D H S s bins R b L Z := by
  let Q := retainPairs (localClass P H S R b B) D
  let K := localGraph H B
  let v : ℕ := 2^b
  have hv : 0<v := Nat.pow_pos (by decide)
  have hBne : B.Nonempty := card_pos.mp (hs.symm ▸ hsp)
  have hQ : Q.Nonempty := by
    apply card_pos.mp
    by_contra! hz
    have hz' : Q.card=0 := by omega
    change (s:ℝ)^3≤1024*Z^2*(bins:ℝ)^2*(2:ℝ)^b*(Q.card:ℝ) at hfloor
    rw [hz',Nat.cast_zero,mul_zero] at hfloor
    exact (not_le_of_gt (pow_pos (by exact_mod_cast hsp : 0<(s:ℝ)) 3)) hfloor
  have hK : K⊆B ×ˢ B := inter_subset_right
  have hQD : Q⊆D ×ˢ D := fun p hp=>mem_product.mpr (mem_filter.mp hp).2
  have hQsub : Q⊆localClass P H S R b B := filter_subset _ _
  have hc (p : G × G) : commonSize P H B p=(graphCommon B K p.1 p.2).card :=
    congrArg Finset.card (local_common_exact P H bs hdis hH hB hBP p)
  have ha (d : G) : anchorSize P H B d=(graphAnchor B K d).card :=
    congrArg Finset.card (local_anchor_exact P H bs hdis hH hB hBP d)
  have hlo (p : G × G) (hp : p∈Q) : v≤(graphCommon B K p.1 p.2).card := by
    rw [←hc]; exact (local_class_bounds P H S R b B p (hQsub hp)).2.1
  have hhi (p : G × G) (hp : p∈Q) : (graphCommon B K p.1 p.2).card<2*v := by
    rw [←hc]
    simpa [v,pow_succ,mul_comm] using (local_class_bounds P H S R b B p (hQsub hp)).2.2.1
  have hsub (p : G × G) (hp : p∈Q) : (graphAnchor B K p.1).card≤R*(graphCommon B K p.1 p.2).card := by
    rw [←ha,←hc]
    exact (local_class_bounds P H S R b B p (hQsub hp)).2.2.2.1
  obtain ⟨hCB,hC,hcount,hrows⟩ := all_rows B D K Q hBne hQ hv hK hQD hlo hhi hsub
  rw [hs] at hcount
  have hf' : (s:ℝ)^3≤1024*Z^2*(bins:ℝ)^2*(v:ℝ)*(Q.card:ℝ) := by
    simpa [v] using hfloor
  refine ⟨hCB,hC,size_floor hsp hf' hcount,?_⟩
  intro a hCa
  obtain ⟨d,hd,haA,hAB,hAlo,hAhi,hYD,hrow,hEY,hend⟩ := hrows a hCa
  let A := graphAnchor B K d
  let Y := localRow (pairsAt B K Q a) d
  rw [hs] at hrow hEY
  have hyr : (s:ℝ)≤2048*Z^2*(bins:ℝ)^2*(Y.card:ℝ) := by
    apply size_floor hsp hf'
    simpa [mul_assoc,mul_comm,mul_left_comm] using hrow
  have hRr : (1:ℝ)≤R := by exact_mod_cast hR
  have hy : (s:ℝ)≤4096*(R:ℝ)*Z^2*(bins:ℝ)^2*(Y.card:ℝ) := calc
    _ ≤2048*Z^2*(bins:ℝ)^2*(Y.card:ℝ) := hyr
    _ ≤ _ := by gcongr <;> linarith
  have hL' : 0<SpectrumRestrictedGraph.graphLoss R bins Z := hL ▸ hLpos
  have htrans := recovered_row B A Y a hs hsp hL' (by linarith : 0≤Z) hy hAhi hEY
    (fun e he=>(hend e he).2.1)
  rw [←hL] at htrans
  have hypos : 0<Y.card := by
    by_contra! hz
    have hz' : Y.card=0 := by omega
    rw [hz',Nat.cast_zero,mul_zero] at hyr
    exact (not_le_of_gt (by exact_mod_cast hsp : 0<(s:ℝ))) hyr
  have hnorm := recovered_floor hv hypos hAhi hEY htrans.2.2
  exact ⟨d,hd,haA,hAB,hAlo,hAhi,hYD,hyr,hEY,htrans.2.2,hnorm,
    fun e he=>⟨(hend e he).1,(hend e he).2.1,(mem_inter.mp (hend e he).2.2).1⟩⟩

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

theorem source_all_anchors {Delta P : Finset G} {T : ℕ} {n ε C U : ℝ}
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
       (∀ B∈J,wholeWitness P B D H S s (bucketCount P) R b L Z) ∧
       (∀ d∈D,t*2^b≤rep P d) ∧
       ∃ u,0<u ∧ (popular D u).card*u^2*(t*2^b)^4≤E8 P ∧
         ∃ uB : Finset G → ℕ, (∃ B∈J,uB B=u) ∧
         ∀ B∈J,u≤uB B ∧
           SecondLevelBlockTransfer.second D (popular B (threshold B (64*L))) (uB B)⊆popular D u ∧
           blockAt P B D H (Q' B) R b s L (bucketCount P) steps M n θ Z (uB B)) ∧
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
    source_common_second_level (𝔽:=𝔽) hT hn he hC hU hp hP hPlo hsmall hN hNheight h4 h8 hPD
      hsteps hθ hθmax he6 heθ hmθ hδ hδθ hNrank hNnew hNspan hsparse trace
  refine ⟨hNs,hNsRank,hNr,hNrRank,hW,j,hj,l,hl,k,hk,b,hb,hR,hL,hLmax,hZ,hJZ,hFfloor,hK,hbFloor,hvs,hpair,hcount,hlabel,hclass,hcommon,?_,hlocal⟩
  let ws := trimHeightGroup us j
  let W := trimEdgeUnion ws
  let H := offEdges (selectedEdges W l)
  let bs := ws.map fun u=>u.vertices
  let S := overlapClass P H k
  let R := trimRatio (2^l) (2^k)
  let s := targetSize n ε C T j
  let Z := lossZ T n ε C U
  let L := graphLoss R (bucketCount P) Z
  let vs := selectedBlocks P H S R b bs
  let I := vs.toFinset
  let Q := fun B=>localClass P H S R b B
  let V := labels H
  let t := commonThreshold I Q V (2*R*s)
  let D := commonPool I Q V t
  let Q' := fun B=>retainPairs (Q B) D
  let J := heavyBlocks I (fun B=>(Q' B).card) (pairMass I Q)
  obtain ⟨hI,hD,hDV,ht,hocc,hMass,hfloor⟩ := hcommon
  have hbpair : bs.Pairwise (fun B C=>Disjoint B C) := by
    change (ws.map fun u=>u.vertices).Pairwise _
    exact List.pairwise_map.mpr ((trim_trace_disjoint trace).sublist List.filter_sublist)
  have hHW : H⊆W := (filter_subset _ _).trans (filter_subset _ _)
  have hH : H⊆pairUnion bs := by
    intro p hp'
    obtain ⟨u,hu,hp''⟩ := (union_mem ws p).mp (hHW hp')
    exact (pair_union_mem bs p).mpr ⟨u.vertices,List.mem_map.mpr ⟨u,hu,rfl⟩,
      mem_product.mp (u.edge_endpoints hp'')⟩
  obtain ⟨hJ,hJI,hJM,hJcount,hfirst,huAll⟩ := hheavy
  refine ⟨hJ,hJI,hJM,hJcount,?_,hfirst,huAll⟩
  obtain ⟨u,hu,hUniverse,uB,huB,hallB⟩ := huAll
  intro B hB
  obtain ⟨hle,hK2,hAt⟩ := hallB B hB
  obtain ⟨hBP,hs,hPool,d,hd,C',hCA,hAB,hAlo,hAhi,hC',hY,hsecond⟩ := hAt
  have hBvs : B∈vs := List.mem_toFinset.mp (hJI hB)
  have hBbs : B∈bs := (List.mem_filter.mp hBvs).1
  have hsp : 0<s := by
    have h := card_le_card hAB
    have hv : 0<(2:ℕ)^b := Nat.pow_pos (by decide)
    omega
  have hRpos : 0<R := by unfold R trimRatio; exact Nat.succ_pos _
  have hclass' : ∀ B∈I,(s:ℝ)^3≤256*Z^2*(bucketCount P:ℝ)^2*((2^b:ℕ):ℝ)*((Q B).card:ℝ) := by
    intro B hB
    simpa [Q] using hclass B (List.mem_toFinset.mp hB)
  have hlocalFloor := heavy_pair_floor I Q Q' hI hclass' hB
  exact all_local_rows P B D H S bs hbpair hH hBbs hBP hs hsp hRpos hZ rfl hL
    (by simpa [Q',Q] using hlocalFloor)

#print axioms source_all_anchors
end Source

#print axioms all_local_rows
#print axioms size_floor
#print axioms heavy_pair_floor
#print axioms varying_incidence_cap
#print axioms pair_total
#print axioms pair_capacity
#print axioms active_count
#print axioms choose_row
#print axioms all_rows
end SpectrumAllAnchors

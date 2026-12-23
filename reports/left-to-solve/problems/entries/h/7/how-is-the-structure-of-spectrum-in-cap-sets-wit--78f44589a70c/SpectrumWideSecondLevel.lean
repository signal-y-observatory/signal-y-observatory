import SpectrumAllAnchors

/-! Re-run the second-level selection on the full original anchor
population. The old fixed-label threshold is retained as history,
not reused as the new source threshold. -/
noncomputable section
open scoped Classical BigOperators
open Finset Module MixedEnergyGraph SpectrumLocalComity SpectrumLocalOverlapTrim
open SpectrumFixedAnchor SpectrumCommonLabels SpectrumCommonMixedEnergy
open SpectrumFirstLevelPool SpectrumSecondLevelPool SpectrumCommonSecondLevel SpectrumAllAnchors
namespace SpectrumWideSecondLevel
set_option maxHeartbeats 1500000
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

def selectedAt (B C D K : Finset G) (Y : G → Finset G)
    (p E R b s u : ℕ) : Prop :=
    let l := deletion p E K.card
    ∃ J⊆C, ∃ pieces : G → Finset G,
      J.Nonempty ∧ (∀ a∈J,pieces a⊆Y a ∧ (Y a\pieces a).card≤l ∧
        ∀ e∈pieces a,a-e∈B) ∧
      (J : Set G).PairwiseDisjoint pieces ∧ J.biUnion pieces⊆D ∧
      C.card*(l+1)≤J.card*s*(2*R*2^b) ∧
      let mass := ∑ a∈J,energy (pieces a) K
      let K2 := SecondLevelBlockTransfer.second D K u
      u=mass/(2*K.card^2)+1 ∧ 0<mass ∧ J.card*E≤2*mass ∧
      C.card*(l+1)*E≤2*mass*(s*(2*R*2^b)) ∧
      0<u ∧ 2*(K.card^2*(u-1))≤mass ∧
      mass≤2*(∑ q∈good D K u,∑ a∈J,rep (pieces a) (MixedEnergyGraph.diff q)) ∧
      K2⊆popular D u ∧
      mass^2≤(2*J.card*K.card)^2*(s*energy B K2) ∧
      E^2≤16*K.card^2*s*energy B K2 ∧
      K2.Nonempty ∧ 0<K.card ∧
      E≤4*K.card*SecondLevelExtraction.incidence B K2 ∧
      E≤4*K.card*s*K2.card ∧
      C.card*(l+1)*E≤4*K.card^2*u*(s*(2*R*2^b))

theorem transfer_at (B C D K : Finset G) (Y : G → Finset G)
    {p E R b s : ℕ} (hC : C.Nonempty) (hp : 0<p) (hE : 0<E)
    (hs : B.card=s) (hsub : ∀ a∈C,Y a⊆D)
    (hrel : ∀ a∈C,∀ e∈Y a,a-e∈B)
    (hsize : ∀ a∈C,p≤(Y a).card) (henergy : ∀ a∈C,E≤energy (Y a) K)
    (hcap : ∀ e∈D,(C.filter fun a=>e∈Y a).card≤2*R*2^b) :
    ∃ u : ℕ,0<u ∧ selectedAt B C D K Y p E R b s u := by
  obtain ⟨J,hJC,pieces,hJ,hP,hd,hU,hcount,hm,hlocal,hbound,ht,htbound,hkeep,hK2,htransfer,hNorm⟩ :=
    select_and_transfer C B D K Y hC hp hE hs hsub hrel hsize henergy hcap
  let mass := ∑ a∈J,energy (pieces a) K
  let u := mass/(2*K.card^2)+1
  let K2 := SecondLevelBlockTransfer.second D K u
  have hKpos : 0<K.card := by
    by_contra! hzero
    have hz : K.card=0 := by omega
    rw [hz,zero_pow (by decide : 2≠0),mul_zero,zero_mul,zero_mul] at hNorm
    exact (not_le_of_gt (Nat.pow_pos hE)) hNorm
  have hK2ne : K2.Nonempty := by
    by_contra! hzero
    have hz : K2=∅ := hzero
    have hzeroE : energy B K2=0 := by simp [hz,energy,tuples]
    change E^2≤16*K.card^2*s*energy B K2 at hNorm
    rw [hzeroE,mul_zero] at hNorm
    exact (not_le_of_gt (Nat.pow_pos hE)) hNorm
  have hPsub : ∀ a∈J,pieces a⊆D := by
    intro a ha e he
    exact hU (mem_biUnion.mpr ⟨a,ha,he⟩)
  have hPrel : ∀ a∈J,∀ e∈pieces a,a-e∈B := fun a ha=>(hP a ha).2.2
  have hinc := SecondLevelBlockTransfer.transfer_incidence J B D K pieces hPsub hd hPrel u
  change mass≤J.card*K.card*SecondLevelExtraction.incidence B K2+K.card^2*(u-1) at hinc
  have hinc' : mass≤2*(J.card*K.card*SecondLevelExtraction.incidence B K2) := by
    change 2*(K.card^2*(u-1))≤mass at htbound
    omega
  have hEinc : E≤4*K.card*SecondLevelExtraction.incidence B K2 := by
    apply Nat.le_of_mul_le_mul_left (c:=J.card) _ (card_pos.mpr hJ)
    calc
      _ ≤2*mass := hlocal
      _ ≤2*(2*(J.card*K.card*SecondLevelExtraction.incidence B K2)) := Nat.mul_le_mul_left _ hinc'
      _ = _ := by ring
  have hincupper : SecondLevelExtraction.incidence B K2≤K2.card*s := calc
    _ ≤ ∑ _q∈K2,B.card := sum_le_sum fun q _=>rep_le B q
    _ = _ := by simp [hs]
  have hEsize : E≤4*K.card*s*K2.card := by
    calc
      _ ≤4*K.card*SecondLevelExtraction.incidence B K2 := hEinc
      _ ≤4*K.card*(K2.card*s) := Nat.mul_le_mul_left _ hincupper
      _ = _ := by ring
  have hdivpos : 0<2*K.card^2 := Nat.mul_pos (by decide) (Nat.pow_pos hKpos)
  have hmassUpper : mass≤2*K.card^2*u := by
    have hm' := Nat.mod_add_div mass (2*K.card^2)
    have hl := Nat.mod_lt mass hdivpos
    unfold u
    rw [Nat.mul_add,Nat.mul_one]
    omega
  have hthreshold : C.card*(deletion p E K.card+1)*E≤4*K.card^2*u*(s*(2*R*2^b)) := calc
    _ ≤2*mass*(s*(2*R*2^b)) := hbound
    _ ≤2*(2*K.card^2*u)*(s*(2*R*2^b)) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hmassUpper)
    _ = _ := by ring
  exact ⟨u,ht,J,hJC,pieces,hJ,hP,hd,hU,hcount,
    rfl,hm,hlocal,hbound,ht,htbound,hkeep,hK2,htransfer,hNorm,hK2ne,hKpos,hEinc,hEsize,hthreshold⟩

def deletionLoss (W R H : ℝ) : ℝ := 2*W+64*R^2*W^3*H^2

/-- The minimum row energy is still on the original scale. -/
theorem energy_floor {s p v R E : ℕ} {W : ℝ}
    (hs : 0<s) (hW : 0≤W)
    (hp : (s:ℝ)≤W*p)
    (he : p^3*v^2≤16*R^2*s^2*E) :
    (s:ℝ)*(v:ℝ)^2≤16*(R:ℝ)^2*W^3*(E:ℝ) := by
  have hs' : 0<(s:ℝ) := by exact_mod_cast hs
  have he' : (p:ℝ)^3*(v:ℝ)^2≤16*(R:ℝ)^2*(s:ℝ)^2*(E:ℝ) := by exact_mod_cast he
  apply le_of_mul_le_mul_left _ (pow_pos hs' 2)
  calc
    _ = (s:ℝ)^3*(v:ℝ)^2 := by ring
    _ ≤ (W*(p:ℝ))^3*(v:ℝ)^2 := by gcongr
    _ = W^3*((p:ℝ)^3*(v:ℝ)^2) := by ring
    _ ≤ W^3*(16*(R:ℝ)^2*(s:ℝ)^2*(E:ℝ)) := by gcongr
    _ = _ := by ring

theorem deletion_scale {s p E k v R : ℕ} {W H : ℝ}
    (hp : 0<p) (hk : 0<k) (hv : 0<v) (hW : 0≤W) (hH : 0≤H)
    (hrow : (s:ℝ)≤W*p)
    (hE : (s:ℝ)*(v:ℝ)^2≤16*(R:ℝ)^2*W^3*(E:ℝ))
    (hK : (k:ℝ)≤H*(v:ℝ)) :
    (s:ℝ)≤deletionLoss W R H*((deletion p E k:ℝ)+1) := by
  let l := deletion p E k
  have hv' : 0<(v:ℝ) := by exact_mod_cast hv
  have hL1 : 2*W≤deletionLoss W R H := by
    unfold deletionLoss
    linarith only [show 0≤64*(R:ℝ)^2*W^3*H^2 by positivity]
  have hL2 : 64*(R:ℝ)^2*W^3*H^2≤deletionLoss W R H := by
    unfold deletionLoss
    linarith only [hW]
  by_cases h : (p-1)/2≤E/(4*k^2)
  · have hl : l=(p-1)/2 := min_eq_left h
    have hh : p≤2*(l+1) := by
      rw [hl]
      have hm := Nat.mod_add_div (p-1) 2
      have hlt := Nat.mod_lt (p-1) (by decide : 0<2)
      omega
    have hh' : (p:ℝ)≤2*((l:ℝ)+1) := by exact_mod_cast hh
    calc
      _ ≤W*(p:ℝ) := hrow
      _ ≤W*(2*((l:ℝ)+1)) := by gcongr
      _ =2*W*((l:ℝ)+1) := by ring
      _ ≤ _ := by gcongr
  · have hl : l=E/(4*k^2) := min_eq_right (le_of_not_ge h)
    have hpos : 0<4*k^2 := Nat.mul_pos (by decide) (Nat.pow_pos hk)
    have hh : E≤4*k^2*(l+1) := by
      rw [hl,mul_add,mul_one]
      have hm := Nat.mod_add_div E (4*k^2)
      have hlt := Nat.mod_lt E hpos
      omega
    have hh' : (E:ℝ)≤4*(k:ℝ)^2*((l:ℝ)+1) := by exact_mod_cast hh
    apply le_of_mul_le_mul_right _ (pow_pos hv' 2)
    calc
      _ ≤16*(R:ℝ)^2*W^3*(E:ℝ) := hE
      _ ≤16*(R:ℝ)^2*W^3*(4*(k:ℝ)^2*((l:ℝ)+1)) := by gcongr
      _ ≤16*(R:ℝ)^2*W^3*(4*(H*(v:ℝ))^2*((l:ℝ)+1)) := by gcongr
      _ =(64*(R:ℝ)^2*W^3*H^2)*((l:ℝ)+1)*(v:ℝ)^2 := by ring
      _ ≤ _ := by gcongr

/-- Close the local threshold estimate with explicit, dimension-free
algebra. The factor H bounds the ratio of first-pool size to height. -/
theorem threshold_scale {s p E k v R c u : ℕ} {W H : ℝ}
    (hs : 0<s) (hp : 0<p) (hk : 0<k) (hv : 0<v)
    (hW : 0≤W) (hH : 0≤H)
    (hC : (s:ℝ)≤W*c) (hrow : (s:ℝ)≤W*p)
    (he : p^3*v^2≤16*R^2*s^2*E) (hK : (k:ℝ)≤H*(v:ℝ))
    (ht : c*(deletion p E k+1)*E≤4*k^2*u*(s*(2*R*v))) :
    (s:ℝ)^2*v≤128*(R:ℝ)^3*W^4*deletionLoss W R H*(k:ℝ)^2*u := by
  have hv' : 0<(v:ℝ) := by exact_mod_cast hv
  have hs' : 0<(s:ℝ) := by exact_mod_cast hs
  have hE := energy_floor hs hW hrow he
  have hl := deletion_scale hp hk hv hW hH hrow hE hK
  have ht' : (c:ℝ)*((deletion p E k:ℝ)+1)*(E:ℝ)≤
      4*(k:ℝ)^2*(u:ℝ)*((s:ℝ)*(2*(R:ℝ)*(v:ℝ))) := by exact_mod_cast ht
  have hL : 0≤deletionLoss W R H := by unfold deletionLoss; positivity
  apply le_of_mul_le_mul_left _ (mul_pos hs' hv')
  calc
    _ = ((s:ℝ)*s)*((s:ℝ)*(v:ℝ)^2) := by ring
    _ ≤ (W*(c:ℝ))*(deletionLoss W R H*((deletion p E k:ℝ)+1))*
        (16*(R:ℝ)^2*W^3*(E:ℝ)) := by gcongr
    _ =16*(R:ℝ)^2*W^4*deletionLoss W R H*
        ((c:ℝ)*((deletion p E k:ℝ)+1)*(E:ℝ)) := by ring
    _ ≤16*(R:ℝ)^2*W^4*deletionLoss W R H*
        (4*(k:ℝ)^2*(u:ℝ)*((s:ℝ)*(2*(R:ℝ)*(v:ℝ)))) := by gcongr
    _ = _ := by ring

def wholeSelected (P B D : Finset G) (H S : Finset (G × G))
    (s bins R b L : ℕ) (Z : ℝ) (u : ℕ) : Prop :=
  let Q := retainPairs (localClass P H S R b B) D
  let K := localGraph H B
  let C := activeAnchors B K Q (2^b)
  let K1 := popular B (threshold B (64*L))
  let W := 2048*Z^2*(bins:ℝ)^2
  let v := (2:ℕ)^b
  C⊆B ∧ C.Nonempty ∧ (s:ℝ)≤W*(C.card:ℝ) ∧
  ∃ d : G → G,
    let A := fun a=>graphAnchor B K (d a)
    let Y := fun a=>localRow (pairsAt B K Q a) (d a)
    (∀ a∈C,d a∈(pairsAt B K Q a).image Prod.fst ∧
      a∈A a ∧ A a⊆B ∧ v≤(A a).card ∧ (A a).card≤2*R*v ∧ Y a⊆D ∧
      (s:ℝ)≤W*((Y a).card:ℝ) ∧
      ((Y a).card*v)^2≤s*energy (Y a) (A a) ∧
      (energy (Y a) (A a))^2≤4*(A a).card^2*(Y a).card*energy (Y a) K1 ∧
      (Y a).card^3*v^2≤16*R^2*s^2*energy (Y a) K1 ∧
      ∀ e∈Y a,(d a,e)∈Q ∧ a-e∈B ∧ (a,a-e)∈H) ∧
    ∃ p E : ℕ, 0<p ∧ 0<E ∧
      (s:ℝ)≤W*(p:ℝ) ∧ p^3*v^2≤16*R^2*s^2*E ∧
      (∀ a∈C,p≤(Y a).card ∧ E≤energy (Y a) K1) ∧
      selectedAt B C D K1 Y p E R b s u ∧
      (s:ℝ)^2*v≤128*(R:ℝ)^3*W^4*
        deletionLoss W R ((K1.card:ℝ)/(v:ℝ))*(K1.card:ℝ)^2*u

/-- The independently selected label is carried as part of each actual
row witness all the way through the second-level selection. -/
theorem select_whole [Fintype G] (P B D : Finset G) (H S : Finset (G × G))
    (s bins R b L : ℕ) (Z : ℝ)
    (hs : B.card=s) (hsp : 0<s) (hBP : B⊆P)
    (h : wholeWitness P B D H S s bins R b L Z) :
    ∃ u : ℕ,0<u ∧ wholeSelected P B D H S s bins R b L Z u := by
  let Q := retainPairs (localClass P H S R b B) D
  let K := localGraph H B
  let C := activeAnchors B K Q (2^b)
  let K1 := popular B (threshold B (64*L))
  let W := 2048*Z^2*(bins:ℝ)^2
  let v := (2:ℕ)^b
  have hv : 0<v := Nat.pow_pos (by decide)
  obtain ⟨hCB,hC,hsize,hrows⟩ := h
  have hall : ∀ a : G,∃ d,a∈C →
      d∈(pairsAt B K Q a).image Prod.fst ∧
      let A := graphAnchor B K d
      let Y := localRow (pairsAt B K Q a) d
      a∈A ∧ A⊆B ∧ v≤A.card ∧ A.card≤2*R*v ∧ Y⊆D ∧
      (s:ℝ)≤W*(Y.card:ℝ) ∧ (Y.card*v)^2≤s*energy Y A ∧
      (energy Y A)^2≤4*A.card^2*Y.card*energy Y K1 ∧
      Y.card^3*v^2≤16*R^2*s^2*energy Y K1 ∧
      ∀ e∈Y,(d,e)∈Q ∧ a-e∈B ∧ (a,a-e)∈H := by
    intro a
    by_cases ha : a∈C
    · obtain ⟨d,hd,hdata⟩ := hrows a ha
      exact ⟨d,fun _=>⟨hd,hdata⟩⟩
    · exact ⟨0,fun h=>(ha h).elim⟩
  choose d hd using hall
  let Y := fun a=>localRow (pairsAt B K Q a) (d a)
  have hdata (a : G) (ha : a∈C) :
      Y a⊆D ∧ (s:ℝ)≤W*((Y a).card:ℝ) ∧
      (Y a).card^3*v^2≤16*R^2*s^2*energy (Y a) K1 ∧
      ∀ e∈Y a,(d a,e)∈Q ∧ a-e∈B ∧ (a,a-e)∈H := by
    obtain ⟨_,_,_,_,_,hYD,hsize,_,_,hfloor,hend⟩ := hd a ha
    exact ⟨hYD,hsize,hfloor,hend⟩
  obtain ⟨a,ha,hpmin⟩ := exists_min_image C (fun a=>(Y a).card) hC
  obtain ⟨e,he,hEmin⟩ := exists_min_image C (fun a=>energy (Y a) K1) hC
  let p := (Y a).card
  let E := energy (Y e) K1
  have hpScale : (s:ℝ)≤W*(p:ℝ) := (hdata a ha).2.1
  have hp : 0<p := by
    by_contra! h
    have hz : p=0 := by omega
    rw [hz,Nat.cast_zero,mul_zero] at hpScale
    exact (not_le_of_gt (by exact_mod_cast hsp : 0<(s:ℝ))) hpScale
  have hEfloor : p^3*v^2≤16*R^2*s^2*E := by
    calc
      _ ≤ (Y e).card^3*v^2 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (hpmin e he) _)
      _ ≤ _ := (hdata e he).2.2.1
  have hE : 0<E := by
    by_contra! hz
    have hz' : E=0 := by omega
    rw [hz',mul_zero] at hEfloor
    exact (not_le_of_gt (Nat.mul_pos (Nat.pow_pos hp) (Nat.pow_pos hv))) hEfloor
  have hcap := varying_incidence_cap P B C H S R b d Y hBP hCB
    (fun a ha e he=>⟨(mem_filter.mp ((hdata a ha).2.2.2 e he).1).1,
      ((hdata a ha).2.2.2 e he).2.2⟩)
  obtain ⟨u,hu,hselected⟩ := transfer_at B C D K1 Y hC hp hE hs
    (fun a ha=>(hdata a ha).1) (fun a ha e he=>((hdata a ha).2.2.2 e he).2.1)
    hpmin hEmin (fun e _=>hcap e)
  have hselected' := hselected
  obtain ⟨J,hJC,pieces,hJ,hP,hdis,hU,hcount,huEq,hm,hlocal,hbound,ht,htbound,hkeep,hK2,
    htransfer,hNorm,hK2ne,hKpos,hEinc,hEsize,hthreshold⟩ := hselected
  have hv' : 0<(v:ℝ) := by exact_mod_cast hv
  have hRatio : (K1.card:ℝ)≤((K1.card:ℝ)/(v:ℝ))*(v:ℝ) := by
    rw [div_mul_cancel₀ _ hv'.ne']
  have hScale := threshold_scale hsp hp hKpos hv (by positivity) (by positivity)
    hsize hpScale hEfloor hRatio hthreshold
  exact ⟨u,hu,hCB,hC,hsize,d,hd,p,E,hp,hE,hpScale,hEfloor,
    fun a ha=>⟨hpmin a ha,hEmin a ha⟩,hselected',hScale⟩

/-- One threshold bound works for every original surviving block.
Use the verified first-pool upper bound and the original height floor,
not an assumed value of the local threshold. -/
theorem uniform_threshold {s k v R u : ℕ} {W Kcap F n : ℝ}
    (hn : 0<n) (hv : 0<v) (hW : 0≤W) (hF : 0≤F) (hKcap : 0≤Kcap)
    (hK : (k:ℝ)≤Kcap) (hvfloor : n≤F*(v:ℝ))
    (hscale : (s:ℝ)^2*v≤128*(R:ℝ)^3*W^4*
      deletionLoss W R ((k:ℝ)/(v:ℝ))*(k:ℝ)^2*u) :
    (s:ℝ)^2*n≤128*(R:ℝ)^3*W^4*
      deletionLoss W R (Kcap*F/n)*Kcap^2*F*u := by
  have hv' : 0<(v:ℝ) := by exact_mod_cast hv
  have hratio : (k:ℝ)/(v:ℝ)≤Kcap*F/n := by
    apply (div_le_iff₀ hv').mpr
    -- Compare cross products explicitly so the positive denominators
    -- do not introduce an accidental zero case.
    have hh : (k:ℝ)*n≤(Kcap*F)*(v:ℝ) := calc
      _ ≤(k:ℝ)*(F*(v:ℝ)) := by gcongr
      _ ≤Kcap*(F*(v:ℝ)) := by gcongr
      _ = _ := by ring
    have h' : (k:ℝ)≤(Kcap*F*(v:ℝ))/n := (le_div_iff₀ hn).mpr hh
    simpa [div_mul_eq_mul_div] using h'
  have hL : deletionLoss W R ((k:ℝ)/(v:ℝ))≤deletionLoss W R (Kcap*F/n) := by
    unfold deletionLoss
    gcongr
  calc
    _ ≤ (s:ℝ)^2*(F*v) := by gcongr
    _ = F*((s:ℝ)^2*v) := by ring
    _ ≤ F*(128*(R:ℝ)^3*W^4*deletionLoss W R ((k:ℝ)/(v:ℝ))*(k:ℝ)^2*u) := by gcongr
    _ ≤ F*(128*(R:ℝ)^3*W^4*deletionLoss W R (Kcap*F/n)*Kcap^2*u) := by
      have hl : 0≤deletionLoss W R ((k:ℝ)/(v:ℝ)) := by unfold deletionLoss; positivity
      have hl2 : 0≤deletionLoss W R (Kcap*F/n) := by unfold deletionLoss; positivity
      gcongr
    _ = _ := by ring

def thresholdFactor (R W Kcap F n : ℝ) : ℝ :=
  128*R^3*W^4*deletionLoss W R (Kcap*F/n)*Kcap^2*F

theorem actual_threshold (P B D : Finset G) (H S : Finset (G × G))
    {s bins R b L u : ℕ} {Z Kcap F n : ℝ}
    (hn : 0<n) (hF : 0≤F) (hKcap : 0≤Kcap)
    (hK : ((popular B (threshold B (64*L))).card:ℝ)≤Kcap)
    (hvfloor : n≤F*(((2:ℕ)^b:ℕ):ℝ))
    (h : wholeSelected P B D H S s bins R b L Z u) :
    (s:ℝ)^2*n≤thresholdFactor R (2048*Z^2*(bins:ℝ)^2) Kcap F n*u ∧
    SecondLevelBlockTransfer.second D (popular B (threshold B (64*L))) u⊆popular D u := by
  let K1 := popular B (threshold B (64*L))
  let W := 2048*Z^2*(bins:ℝ)^2
  obtain ⟨hCB,hC,hsize,d,hrows,p,E,hp,hE,hpScale,hEfloor,hmin,hsel,hscale⟩ := h
  obtain ⟨J,hJC,pieces,hJ,hP,hdis,hU,hcount,huEq,hm,hlocal,hbound,ht,htbound,hkeep,hK2,
    htransfer,hNorm,hK2ne,hKpos,hEinc,hEsize,hthreshold⟩ := hsel
  exact ⟨uniform_threshold hn (Nat.pow_pos (by decide : 0<(2:ℕ))) (by positivity) hF hKcap hK hvfloor hscale,hK2⟩

theorem factor_nonnegative {R W Kcap F n : ℝ}
    (hR : 0≤R) (hW : 0≤W) (hK : 0≤Kcap) (hF : 0≤F) (hn : 0≤n) :
    0≤thresholdFactor R W Kcap F n := by
  unfold thresholdFactor deletionLoss
  positivity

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

theorem source_wide_second_level {Delta P : Finset G} {T : ℕ} {n ε C U : ℝ}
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
       (let Kcap := 1088*(poolConstant (2*M) steps)^4*n^(1+24*θ)
        let F := 524288*Z^29*n^(3*ε)
        let W := 2048*Z^2*(bucketCount P:ℝ)^2
        ∃ u : ℕ,0<u ∧ (s:ℝ)^2*n≤thresholdFactor R W Kcap F n*u ∧
          (popular D u).card*u^2*(t*2^b)^4≤E8 P ∧
          ∃ uB : Finset G → ℕ,(∃ B∈J,uB B=u) ∧
          ∀ B∈J,u≤uB B ∧
            SecondLevelBlockTransfer.second D (popular B (threshold B (64*L))) (uB B)⊆popular D u ∧
            wholeSelected P B D H S s (bucketCount P) R b L Z (uB B)) ∧
       (∀ d∈D,t*2^b≤rep P d) ∧
       ∃ u : ℕ,0<u ∧ (popular D u).card*u^2*(t*2^b)^4≤E8 P ∧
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
    source_all_anchors (𝔽:=𝔽) hT hn he hC hU hp hP hPlo hsmall hN hNheight h4 h8 hPD
      hsteps hθ hθmax he6 heθ hmθ hδ hδθ hNrank hNnew hNspan hsparse trace
  refine ⟨hNs,hNsRank,hNr,hNrRank,hW,j,hj,l,hl,k,hk,b,hb,hR,hL,hLmax,hZ,hJZ,hFfloor,hK,hbFloor,hvs,hpair,hcount,hlabel,hclass,hcommon,?_,hlocal⟩
  let ws := trimHeightGroup us j
  let H := offEdges (selectedEdges (trimEdgeUnion ws) l)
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
  let M := lossConstant T ε C U
  let Kcap := 1088*(poolConstant (2*M) steps)^4*n^(1+24*θ)
  let F := 524288*Z^29*n^(3*ε)
  let W := 2048*Z^2*(bucketCount P:ℝ)^2
  obtain ⟨hJ,hJI,hJM,hJcount,hwide,hfirst,huAll⟩ := hheavy
  refine ⟨hJ,hJI,hJM,hJcount,hwide,?_,hfirst,huAll⟩
  obtain ⟨uold,huOld,hOldUniverse,uOldB,huOldB,hOld⟩ := huAll
  have hn' : 0<n := by linarith
  have hF : 0≤F := by unfold F; positivity
  have hKcap : 0≤Kcap := by unfold Kcap; positivity
  have hvfloor : n≤F*(((2:ℕ)^b:ℕ):ℝ) := by simpa [F] using hbFloor
  have hall : ∀ B∈J,∃ u : ℕ,0<u ∧
      ((s:ℝ)^2*n≤thresholdFactor R W Kcap F n*u ∧
      SecondLevelBlockTransfer.second D (popular B (threshold B (64*L))) u⊆popular D u) ∧
      wholeSelected P B D H S s (bucketCount P) R b L Z u := by
    intro B hB
    obtain ⟨_,_,hAt⟩ := hOld B hB
    have hBP := hAt.1
    have hs := hAt.2.1
    have hK := hAt.2.2.1
    have hw := hwide B hB
    have hBne : B.Nonempty := hw.2.1.mono hw.1
    change B.card=s at hs
    have hsp : 0<s := hs ▸ card_pos.mpr hBne
    obtain ⟨u,hu,hsel⟩ := select_whole P B D H S s (bucketCount P) R b L Z hs hsp hBP hw
    have hh := actual_threshold P B D H S hn' hF hKcap hK hvfloor hsel
    exact ⟨u,hu,hh,hsel⟩
  obtain ⟨u,hu,uB,hmin,hallB⟩ := common_min J hJ _ hall
  obtain ⟨B0,hB0,hu0⟩ := hmin
  have hthreshold := (hallB B0 hB0).2.1.1
  rw [hu0] at hthreshold
  refine ⟨u,hu,hthreshold,universe_bound P D (u:=u) hfirst,uB,⟨B0,hB0,hu0⟩,?_⟩
  intro B hB
  obtain ⟨hle,⟨hscale,hK2⟩,hsel⟩ := hallB B hB
  exact ⟨hle,fun e he=>mem_filter.mpr ⟨(mem_filter.mp (hK2 he)).1,hle.trans (mem_filter.mp (hK2 he)).2⟩,hsel⟩

#print axioms source_wide_second_level
end Source

/-- Fixed-size loss constants: the remaining dimension dependence
is a power of the one common small-loss scale X, not a new threshold. -/
def factorConstant (r w k f : ℝ) : ℝ :=
  128*r^3*w^4*(2*w+64*r^2*w^3*(k*f)^2)*k^2*f

theorem factor_envelope {R W Kcap F n X r w k f : ℝ}
    (hn : 0<n) (hX : 1≤X) (hR : 0≤R) (hW : 0≤W) (hK : 0≤Kcap) (hF : 0≤F)
    (hr : 0≤r) (hw : 0≤w) (hk : 0≤k) (hf : 0≤f)
    (hRb : R≤r*X^23) (hWb : W≤w*X^4)
    (hKb : Kcap≤k*n*X^24) (hFb : F≤f*X^32) :
    thresholdFactor R W Kcap F n≤factorConstant r w k f*n^2*X^335 := by
  have hX0 : 0≤X := by linarith
  have hRatio : Kcap*F/n≤k*f*X^56 := by
    apply (div_le_iff₀ hn).mpr
    calc
      _ ≤ (k*n*X^24)*(f*X^32) := mul_le_mul hKb hFb hF (by positivity)
      _ = _ := by ring
  have hLoss : deletionLoss W R (Kcap*F/n)≤(2*w+64*r^2*w^3*(k*f)^2)*X^170 := by
    unfold deletionLoss
    calc
      _ ≤ 2*(w*X^4)+64*(r*X^23)^2*(w*X^4)^3*(k*f*X^56)^2 := by gcongr
      _ = 2*w*X^4+64*r^2*w^3*(k*f)^2*X^170 := by ring
      _ ≤ 2*w*X^170+64*r^2*w^3*(k*f)^2*X^170 := by
        gcongr
        norm_num
      _ = _ := by ring
  unfold thresholdFactor
  calc
    _ ≤128*(r*X^23)^3*(w*X^4)^4*
        ((2*w+64*r^2*w^3*(k*f)^2)*X^170)*(k*n*X^24)^2*(f*X^32) := by
      have hL : 0≤deletionLoss W R (Kcap*F/n) := by unfold deletionLoss; positivity
      gcongr
    _ = _ := by unfold factorConstant; ring

#print axioms factor_envelope
#print axioms uniform_threshold
#print axioms select_whole
#print axioms energy_floor
#print axioms deletion_scale
#print axioms threshold_scale
#print axioms transfer_at
end SpectrumWideSecondLevel

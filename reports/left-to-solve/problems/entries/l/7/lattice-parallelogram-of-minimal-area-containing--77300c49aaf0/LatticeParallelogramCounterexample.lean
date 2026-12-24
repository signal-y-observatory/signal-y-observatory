import LatticeParallelogramBasis
import Mathlib.Tactic.IntervalCases

/-! A new six-vertex polygon separates the existence of factor-two
lattice enclosures from the original-extreme-chord selection restriction. -/
namespace SignalY.LatticeParallelogram
open MeasureTheory Set
open scoped ENNReal
noncomputable section

def stressHexagon : Set ZPoint :=
  {(-5,-1),(-2,-2),(3,-3),(0,2),(-2,5),(-4,2)}

def chordHeight (d a b : ZPoint) : ℤ := idet d (zsub b a)
def relativeResidual (a b p : ZPoint) : ℤ := -idet (zsub b a) (zsub p a)
def negateDirection (d : ZPoint) : ZPoint := (-d.1,-d.2)

def originalChordGate (S : Set ZPoint) (K : ℤ) (d a b : ZPoint) : Prop :=
  let H := chordHeight d a b
  0 < H ∧ H ≤ K ∧
  (∀ p ∈ S, 0 ≤ idet d (zsub p a) ∧ idet d (zsub p a) ≤ H) ∧
  ∃ l m : ℤ, 0 < m ∧ m*H ≤ K ∧
    ∀ p ∈ S, H*l ≤ relativeResidual a b p ∧ relativeResidual a b p ≤ H*(l+m)

theorem originalChordGate_reverse (S : Set ZPoint) (K : ℤ) (d a b : ZPoint)
    (h : originalChordGate S K d a b) :
    originalChordGate S K (negateDirection d) b a := by
  have hh : chordHeight (negateDirection d) b a = chordHeight d a b := by
    simp [chordHeight,negateDirection,idet,zsub]; ring
  have hread (p : ZPoint) :
      idet (negateDirection d) (zsub p b) =
        chordHeight d a b-idet d (zsub p a) := by
    simp [chordHeight,negateDirection,idet,zsub]; ring
  have hres (p : ZPoint) : relativeResidual b a p = -relativeResidual a b p := by
    simp [relativeResidual,idet,zsub]; ring
  rcases h with ⟨hpos,hmax,hr,l,m,hm,hbudget,hspan⟩
  unfold originalChordGate
  rw [hh]
  refine ⟨hpos,hmax,?_, -(l+m),m,hm,hbudget,?_⟩
  · intro p hp
    rw [hread]
    exact ⟨by linarith [(hr p hp).2],by linarith [(hr p hp).1]⟩
  · intro p hp
    rw [hres]
    have h1 := (hspan p hp).1
    have h2 := (hspan p hp).2
    constructor <;> nlinarith

theorem originalChordGate_width (S : Set ZPoint) (K : ℤ) (d a b : ZPoint)
    (h : originalChordGate S K d a b) (L U : ℤ)
    (hL : ∃ p ∈ S, relativeResidual a b p = L)
    (hU : ∃ p ∈ S, relativeResidual a b p = U) :
    integerStripWidth (chordHeight d a b) L U*chordHeight d a b ≤ K := by
  rcases h with ⟨hpos,hmax,hr,l,m,hm,hbudget,hspan⟩
  obtain ⟨p,hp,he⟩ := hL
  obtain ⟨q,hq,hf⟩ := hU
  have h1 := (hspan p hp).1
  have h2 := (hspan q hq).2
  rw [he] at h1
  rw [hf] at h2
  have hlow := (strip_low_iff _ _ _ hpos).mp h1
  have hhigh := (strip_high_iff _ _ _ hpos).mp h2
  have hw : integerStripWidth (chordHeight d a b) L U ≤ m := by
    unfold integerStripWidth
    exact max_le (by omega) (by linarith)
  exact (mul_le_mul_of_nonneg_right hw hpos.le).trans hbudget

theorem originalChordGate_of_chart (S : Set ZPoint) (K : ℤ) (d w A B : ZPoint)
    (hd : idet d w = 1) (a b x m k H : ℤ) (hm : 0 < m) (hH : 0 < H)
    (hK : m*H ≤ K)
    (hA : latticeChart d w A = (a,b))
    (hB : latticeChart d w B = (a+k,b+H))
    (hcover : ∀ p ∈ S, latticePt (latticeChart d w p) ∈
      para (latticePt (x,b)) (latticePt (m,0)) (latticePt (k,H))) :
    originalChordGate S K d A B := by
  have hAy := congrArg Prod.snd hA
  have hBy := congrArg Prod.snd hB
  change idet d A = b at hAy
  change idet d B = b+H at hBy
  have hh : chordHeight d A B = H := by
    unfold chordHeight; rw [idet_sub_right,hAy,hBy]; ring
  have hunit : H ≤ m*H := by
    simpa using mul_le_mul_of_nonneg_right (show (1:ℤ) ≤ m by omega) hH.le
  unfold originalChordGate
  rw [hh]
  refine ⟨hH,hunit.trans hK,?_,x-a,m,hm,hK,?_⟩
  · intro p hp
    have hs := (strip_membership x b m k H (latticeChart d w p) hm hH).mp (hcover p hp)
    have hread : idet d (zsub p A) = (latticeChart d w p).2-b := by
      rw [idet_sub_right,hAy]; rfl
    rw [hread]
    exact ⟨by linarith [hs.1],by linarith [hs.2.1]⟩
  · intro p hp
    have hs := (strip_membership x b m k H (latticeChart d w p) hm hH).mp (hcover p hp)
    have hdet : relativeResidual A B p =
        chordResidual b k H (latticeChart d w p)-H*a := by
      unfold relativeResidual
      rw [← latticeChart_det d w _ _ hd,latticeChart_sub,latticeChart_sub,hA,hB,chord_residual_det]
      ring
    rw [hdet]
    unfold chordResidual
    exact ⟨by nlinarith [hs.2.2.1],by nlinarith [hs.2.2.2]⟩

theorem stress_budget_02 (H : ℤ) (hlo : 8 ≤ H) (hhi : H ≤ 60) :
    60 < integerStripWidth H (-54) (2)*H := by
  interval_cases H <;> norm_num [integerStripWidth,integerStripLow,integerStripHigh]

theorem stress_budget_03 (H : ℤ) (hlo : 21 ≤ H) (hhi : H ≤ 60) :
    60 < integerStripWidth H (-21) (34)*H := by
  interval_cases H <;> norm_num [integerStripWidth,integerStripLow,integerStripHigh]

theorem stress_budget_04 (H : ℤ) (hlo : 9 ≤ H) (hhi : H ≤ 60) :
    60 < integerStripWidth H (-3) (54)*H := by
  interval_cases H <;> norm_num [integerStripWidth,integerStripLow,integerStripHigh]

theorem stress_budget_14 (H : ℤ) (hlo : 21 ≤ H) (hhi : H ≤ 60) :
    60 < integerStripWidth H (-21) (35)*H := by
  interval_cases H <;> norm_num [integerStripWidth,integerStripLow,integerStripHigh]

theorem stress_budget_24 (H : ℤ) (hlo : 8 ≤ H) (hhi : H ≤ 60) :
    60 < integerStripWidth H (-54) (1)*H := by
  interval_cases H <;> norm_num [integerStripWidth,integerStripLow,integerStripHigh]

theorem stress_budget_25 (H : ℤ) (hlo : 19 ≤ H) (hhi : H ≤ 60) :
    60 < integerStripWidth H (-26) (31)*H := by
  interval_cases H <;> norm_num [integerStripWidth,integerStripLow,integerStripHigh]

theorem stress_chord_01 (d : ZPoint)
    (h : originalChordGate stressHexagon 60 d (-5,-1) (-2,-2)) : False := by
  have hpos := h.1
  have hhi := h.2.1
  have hr := h.2.2.1
  have r0 := hr (-5,-1) (by simp [stressHexagon])
  have r1 := hr (-2,-2) (by simp [stressHexagon])
  have r2 := hr (3,-3) (by simp [stressHexagon])
  have r3 := hr (0,2) (by simp [stressHexagon])
  have r4 := hr (-2,5) (by simp [stressHexagon])
  have r5 := hr (-4,2) (by simp [stressHexagon])
  norm_num [chordHeight,idet,zsub] at hpos r0 r1 r2 r3 r4 r5
  omega

theorem stress_chord_02 (d : ZPoint)
    (h : originalChordGate stressHexagon 60 d (-5,-1) (3,-3)) : False := by
  have hpos := h.1
  have hhi := h.2.1
  have hr := h.2.2.1
  have r0 := hr (-5,-1) (by simp [stressHexagon])
  have r1 := hr (-2,-2) (by simp [stressHexagon])
  have r2 := hr (3,-3) (by simp [stressHexagon])
  have r3 := hr (0,2) (by simp [stressHexagon])
  have r4 := hr (-2,5) (by simp [stressHexagon])
  have r5 := hr (-4,2) (by simp [stressHexagon])
  have hlo : 8 ≤ chordHeight d (-5,-1) (3,-3) := by
    rcases d with ⟨dx,dy⟩
    norm_num [chordHeight,idet,zsub] at hpos r0 r1 r2 r3 r4 r5 ⊢
    by_contra! hn
    have hlow : -3 ≤ dy := by omega
    have hhigh : dy ≤ 0 := by omega
    interval_cases dy <;> omega
  have hw := originalChordGate_width stressHexagon 60 d (-5,-1) (3,-3) h (-54) (2)
    ⟨(-2,5),by simp [stressHexagon],by norm_num [relativeResidual,idet,zsub]⟩
    ⟨(-2,-2),by simp [stressHexagon],by norm_num [relativeResidual,idet,zsub]⟩
  exact (not_lt_of_ge hw) (stress_budget_02 _ hlo hhi)

theorem stress_chord_03 (d : ZPoint)
    (h : originalChordGate stressHexagon 60 d (-5,-1) (0,2)) : False := by
  have hpos := h.1
  have hhi := h.2.1
  have hr := h.2.2.1
  have r0 := hr (-5,-1) (by simp [stressHexagon])
  have r1 := hr (-2,-2) (by simp [stressHexagon])
  have r2 := hr (3,-3) (by simp [stressHexagon])
  have r3 := hr (0,2) (by simp [stressHexagon])
  have r4 := hr (-2,5) (by simp [stressHexagon])
  have r5 := hr (-4,2) (by simp [stressHexagon])
  have hlo : 21 ≤ chordHeight d (-5,-1) (0,2) := by
    rcases d with ⟨dx,dy⟩
    norm_num [chordHeight,idet,zsub] at hpos r0 r1 r2 r3 r4 r5 ⊢
    by_contra! hn
    have hlow : -4 ≤ dy := by omega
    have hhigh : dy ≤ 0 := by omega
    interval_cases dy <;> omega
  have hw := originalChordGate_width stressHexagon 60 d (-5,-1) (0,2) h (-21) (34)
    ⟨(-2,5),by simp [stressHexagon],by norm_num [relativeResidual,idet,zsub]⟩
    ⟨(3,-3),by simp [stressHexagon],by norm_num [relativeResidual,idet,zsub]⟩
  exact (not_lt_of_ge hw) (stress_budget_03 _ hlo hhi)

theorem stress_chord_04 (d : ZPoint)
    (h : originalChordGate stressHexagon 60 d (-5,-1) (-2,5)) : False := by
  have hpos := h.1
  have hhi := h.2.1
  have hr := h.2.2.1
  have r0 := hr (-5,-1) (by simp [stressHexagon])
  have r1 := hr (-2,-2) (by simp [stressHexagon])
  have r2 := hr (3,-3) (by simp [stressHexagon])
  have r3 := hr (0,2) (by simp [stressHexagon])
  have r4 := hr (-2,5) (by simp [stressHexagon])
  have r5 := hr (-4,2) (by simp [stressHexagon])
  have hlo : 9 ≤ chordHeight d (-5,-1) (-2,5) := by
    norm_num [chordHeight,idet,zsub] at hpos r0 r1 r2 r3 r4 r5 ⊢
    omega
  have hw := originalChordGate_width stressHexagon 60 d (-5,-1) (-2,5) h (-3) (54)
    ⟨(-4,2),by simp [stressHexagon],by norm_num [relativeResidual,idet,zsub]⟩
    ⟨(3,-3),by simp [stressHexagon],by norm_num [relativeResidual,idet,zsub]⟩
  exact (not_lt_of_ge hw) (stress_budget_04 _ hlo hhi)

theorem stress_chord_05 (d : ZPoint)
    (h : originalChordGate stressHexagon 60 d (-5,-1) (-4,2)) : False := by
  have hpos := h.1
  have hhi := h.2.1
  have hr := h.2.2.1
  have r0 := hr (-5,-1) (by simp [stressHexagon])
  have r1 := hr (-2,-2) (by simp [stressHexagon])
  have r2 := hr (3,-3) (by simp [stressHexagon])
  have r3 := hr (0,2) (by simp [stressHexagon])
  have r4 := hr (-2,5) (by simp [stressHexagon])
  have r5 := hr (-4,2) (by simp [stressHexagon])
  norm_num [chordHeight,idet,zsub] at hpos r0 r1 r2 r3 r4 r5
  omega

theorem stress_chord_12 (d : ZPoint)
    (h : originalChordGate stressHexagon 60 d (-2,-2) (3,-3)) : False := by
  have hpos := h.1
  have hhi := h.2.1
  have hr := h.2.2.1
  have r0 := hr (-5,-1) (by simp [stressHexagon])
  have r1 := hr (-2,-2) (by simp [stressHexagon])
  have r2 := hr (3,-3) (by simp [stressHexagon])
  have r3 := hr (0,2) (by simp [stressHexagon])
  have r4 := hr (-2,5) (by simp [stressHexagon])
  have r5 := hr (-4,2) (by simp [stressHexagon])
  norm_num [chordHeight,idet,zsub] at hpos r0 r1 r2 r3 r4 r5
  omega

theorem stress_chord_13 (d : ZPoint)
    (h : originalChordGate stressHexagon 60 d (-2,-2) (0,2)) : False := by
  have hpos := h.1
  have hhi := h.2.1
  have hr := h.2.2.1
  have r0 := hr (-5,-1) (by simp [stressHexagon])
  have r1 := hr (-2,-2) (by simp [stressHexagon])
  have r2 := hr (3,-3) (by simp [stressHexagon])
  have r3 := hr (0,2) (by simp [stressHexagon])
  have r4 := hr (-2,5) (by simp [stressHexagon])
  have r5 := hr (-4,2) (by simp [stressHexagon])
  norm_num [chordHeight,idet,zsub] at hpos r0 r1 r2 r3 r4 r5
  omega

theorem stress_chord_14 (d : ZPoint)
    (h : originalChordGate stressHexagon 60 d (-2,-2) (-2,5)) : False := by
  have hpos := h.1
  have hhi := h.2.1
  have hr := h.2.2.1
  have r0 := hr (-5,-1) (by simp [stressHexagon])
  have r1 := hr (-2,-2) (by simp [stressHexagon])
  have r2 := hr (3,-3) (by simp [stressHexagon])
  have r3 := hr (0,2) (by simp [stressHexagon])
  have r4 := hr (-2,5) (by simp [stressHexagon])
  have r5 := hr (-4,2) (by simp [stressHexagon])
  have hlo : 21 ≤ chordHeight d (-2,-2) (-2,5) := by
    norm_num [chordHeight,idet,zsub] at hpos r0 r1 r2 r3 r4 r5 ⊢
    omega
  have hw := originalChordGate_width stressHexagon 60 d (-2,-2) (-2,5) h (-21) (35)
    ⟨(-5,-1),by simp [stressHexagon],by norm_num [relativeResidual,idet,zsub]⟩
    ⟨(3,-3),by simp [stressHexagon],by norm_num [relativeResidual,idet,zsub]⟩
  exact (not_lt_of_ge hw) (stress_budget_14 _ hlo hhi)

theorem stress_chord_15 (d : ZPoint)
    (h : originalChordGate stressHexagon 60 d (-2,-2) (-4,2)) : False := by
  have hpos := h.1
  have hhi := h.2.1
  have hr := h.2.2.1
  have r0 := hr (-5,-1) (by simp [stressHexagon])
  have r1 := hr (-2,-2) (by simp [stressHexagon])
  have r2 := hr (3,-3) (by simp [stressHexagon])
  have r3 := hr (0,2) (by simp [stressHexagon])
  have r4 := hr (-2,5) (by simp [stressHexagon])
  have r5 := hr (-4,2) (by simp [stressHexagon])
  norm_num [chordHeight,idet,zsub] at hpos r0 r1 r2 r3 r4 r5
  omega

theorem stress_chord_23 (d : ZPoint)
    (h : originalChordGate stressHexagon 60 d (3,-3) (0,2)) : False := by
  have hpos := h.1
  have hhi := h.2.1
  have hr := h.2.2.1
  have r0 := hr (-5,-1) (by simp [stressHexagon])
  have r1 := hr (-2,-2) (by simp [stressHexagon])
  have r2 := hr (3,-3) (by simp [stressHexagon])
  have r3 := hr (0,2) (by simp [stressHexagon])
  have r4 := hr (-2,5) (by simp [stressHexagon])
  have r5 := hr (-4,2) (by simp [stressHexagon])
  norm_num [chordHeight,idet,zsub] at hpos r0 r1 r2 r3 r4 r5
  omega

theorem stress_chord_24 (d : ZPoint)
    (h : originalChordGate stressHexagon 60 d (3,-3) (-2,5)) : False := by
  have hpos := h.1
  have hhi := h.2.1
  have hr := h.2.2.1
  have r0 := hr (-5,-1) (by simp [stressHexagon])
  have r1 := hr (-2,-2) (by simp [stressHexagon])
  have r2 := hr (3,-3) (by simp [stressHexagon])
  have r3 := hr (0,2) (by simp [stressHexagon])
  have r4 := hr (-2,5) (by simp [stressHexagon])
  have r5 := hr (-4,2) (by simp [stressHexagon])
  have hlo : 8 ≤ chordHeight d (3,-3) (-2,5) := by
    rcases d with ⟨dx,dy⟩
    norm_num [chordHeight,idet,zsub] at hpos r0 r1 r2 r3 r4 r5 ⊢
    by_contra! hn
    have hlow : 0 ≤ dx := by omega
    have hhigh : dx ≤ 2 := by omega
    interval_cases dx <;> omega
  have hw := originalChordGate_width stressHexagon 60 d (3,-3) (-2,5) h (-54) (1)
    ⟨(-5,-1),by simp [stressHexagon],by norm_num [relativeResidual,idet,zsub]⟩
    ⟨(0,2),by simp [stressHexagon],by norm_num [relativeResidual,idet,zsub]⟩
  exact (not_lt_of_ge hw) (stress_budget_24 _ hlo hhi)

theorem stress_chord_25 (d : ZPoint)
    (h : originalChordGate stressHexagon 60 d (3,-3) (-4,2)) : False := by
  have hpos := h.1
  have hhi := h.2.1
  have hr := h.2.2.1
  have r0 := hr (-5,-1) (by simp [stressHexagon])
  have r1 := hr (-2,-2) (by simp [stressHexagon])
  have r2 := hr (3,-3) (by simp [stressHexagon])
  have r3 := hr (0,2) (by simp [stressHexagon])
  have r4 := hr (-2,5) (by simp [stressHexagon])
  have r5 := hr (-4,2) (by simp [stressHexagon])
  have hlo : 19 ≤ chordHeight d (3,-3) (-4,2) := by
    rcases d with ⟨dx,dy⟩
    norm_num [chordHeight,idet,zsub] at hpos r0 r1 r2 r3 r4 r5 ⊢
    by_contra! hn
    have hlow : 0 ≤ dy := by omega
    have hhigh : dy ≤ 5 := by omega
    interval_cases dy <;> omega
  have hw := originalChordGate_width stressHexagon 60 d (3,-3) (-4,2) h (-26) (31)
    ⟨(-5,-1),by simp [stressHexagon],by norm_num [relativeResidual,idet,zsub]⟩
    ⟨(-2,5),by simp [stressHexagon],by norm_num [relativeResidual,idet,zsub]⟩
  exact (not_lt_of_ge hw) (stress_budget_25 _ hlo hhi)

theorem stress_chord_34 (d : ZPoint)
    (h : originalChordGate stressHexagon 60 d (0,2) (-2,5)) : False := by
  have hpos := h.1
  have hhi := h.2.1
  have hr := h.2.2.1
  have r0 := hr (-5,-1) (by simp [stressHexagon])
  have r1 := hr (-2,-2) (by simp [stressHexagon])
  have r2 := hr (3,-3) (by simp [stressHexagon])
  have r3 := hr (0,2) (by simp [stressHexagon])
  have r4 := hr (-2,5) (by simp [stressHexagon])
  have r5 := hr (-4,2) (by simp [stressHexagon])
  norm_num [chordHeight,idet,zsub] at hpos r0 r1 r2 r3 r4 r5
  omega

theorem stress_chord_35 (d : ZPoint)
    (h : originalChordGate stressHexagon 60 d (0,2) (-4,2)) : False := by
  have hpos := h.1
  have hhi := h.2.1
  have hr := h.2.2.1
  have r0 := hr (-5,-1) (by simp [stressHexagon])
  have r1 := hr (-2,-2) (by simp [stressHexagon])
  have r2 := hr (3,-3) (by simp [stressHexagon])
  have r3 := hr (0,2) (by simp [stressHexagon])
  have r4 := hr (-2,5) (by simp [stressHexagon])
  have r5 := hr (-4,2) (by simp [stressHexagon])
  norm_num [chordHeight,idet,zsub] at hpos r0 r1 r2 r3 r4 r5
  omega

theorem stress_chord_45 (d : ZPoint)
    (h : originalChordGate stressHexagon 60 d (-2,5) (-4,2)) : False := by
  have hpos := h.1
  have hhi := h.2.1
  have hr := h.2.2.1
  have r0 := hr (-5,-1) (by simp [stressHexagon])
  have r1 := hr (-2,-2) (by simp [stressHexagon])
  have r2 := hr (3,-3) (by simp [stressHexagon])
  have r3 := hr (0,2) (by simp [stressHexagon])
  have r4 := hr (-2,5) (by simp [stressHexagon])
  have r5 := hr (-4,2) (by simp [stressHexagon])
  norm_num [chordHeight,idet,zsub] at hpos r0 r1 r2 r3 r4 r5
  omega

theorem stress_no_original_chord (d a b : ZPoint)
    (ha : a ∈ stressHexagon) (hb : b ∈ stressHexagon)
    (h : originalChordGate stressHexagon 60 d a b) : False := by
  simp only [stressHexagon,Set.mem_insert_iff,Set.mem_singleton_iff] at ha hb
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl|rfl|rfl|rfl
  · have hpos := h.1; norm_num [chordHeight,idet,zsub] at hpos
  · exact stress_chord_01 d h
  · exact stress_chord_02 d h
  · exact stress_chord_03 d h
  · exact stress_chord_04 d h
  · exact stress_chord_05 d h
  · exact stress_chord_01 (negateDirection d) (originalChordGate_reverse _ _ _ _ _ h)
  · have hpos := h.1; norm_num [chordHeight,idet,zsub] at hpos
  · exact stress_chord_12 d h
  · exact stress_chord_13 d h
  · exact stress_chord_14 d h
  · exact stress_chord_15 d h
  · exact stress_chord_02 (negateDirection d) (originalChordGate_reverse _ _ _ _ _ h)
  · exact stress_chord_12 (negateDirection d) (originalChordGate_reverse _ _ _ _ _ h)
  · have hpos := h.1; norm_num [chordHeight,idet,zsub] at hpos
  · exact stress_chord_23 d h
  · exact stress_chord_24 d h
  · exact stress_chord_25 d h
  · exact stress_chord_03 (negateDirection d) (originalChordGate_reverse _ _ _ _ _ h)
  · exact stress_chord_13 (negateDirection d) (originalChordGate_reverse _ _ _ _ _ h)
  · exact stress_chord_23 (negateDirection d) (originalChordGate_reverse _ _ _ _ _ h)
  · have hpos := h.1; norm_num [chordHeight,idet,zsub] at hpos
  · exact stress_chord_34 d h
  · exact stress_chord_35 d h
  · exact stress_chord_04 (negateDirection d) (originalChordGate_reverse _ _ _ _ _ h)
  · exact stress_chord_14 (negateDirection d) (originalChordGate_reverse _ _ _ _ _ h)
  · exact stress_chord_24 (negateDirection d) (originalChordGate_reverse _ _ _ _ _ h)
  · exact stress_chord_34 (negateDirection d) (originalChordGate_reverse _ _ _ _ _ h)
  · have hpos := h.1; norm_num [chordHeight,idet,zsub] at hpos
  · exact stress_chord_45 d h
  · exact stress_chord_05 (negateDirection d) (originalChordGate_reverse _ _ _ _ _ h)
  · exact stress_chord_15 (negateDirection d) (originalChordGate_reverse _ _ _ _ _ h)
  · exact stress_chord_25 (negateDirection d) (originalChordGate_reverse _ _ _ _ _ h)
  · exact stress_chord_35 (negateDirection d) (originalChordGate_reverse _ _ _ _ _ h)
  · exact stress_chord_45 (negateDirection d) (originalChordGate_reverse _ _ _ _ _ h)
  · have hpos := h.1; norm_num [chordHeight,idet,zsub] at hpos

theorem stress_no_tight_chart (d w A B : ZPoint)
    (hd : idet d w = 1) (a b x m k H : ℤ) (hm : 0 < m) (hH : 0 < H)
    (hK : m*H ≤ 60)
    (hA : latticeChart d w A = (a,b))
    (hB : latticeChart d w B = (a+k,b+H))
    (ha : A ∈ stressHexagon) (hb : B ∈ stressHexagon)
    (hcover : ∀ p ∈ stressHexagon, latticePt (latticeChart d w p) ∈
      para (latticePt (x,b)) (latticePt (m,0)) (latticePt (k,H))) : False :=
  stress_no_original_chord d A B ha hb
    (originalChordGate_of_chart stressHexagon 60 d w A B hd a b x m k H hm hH hK hA hB hcover)

theorem stress_unrestricted_factor_two :
    convexHull ℝ (latticePt '' stressHexagon) ⊆
      para (latticePt (-8,5)) (latticePt (4,-8)) (latticePt (7,0)) ∧
    area (para (latticePt (-8,5)) (latticePt (4,-8)) (latticePt (7,0))) ≤
      2*area (convexHull ℝ (latticePt '' stressHexagon)) := by
  constructor
  · apply (lattice_hull_membership_iff _ _ _ _ (by norm_num [idet])).2
    intro p hp
    simp only [stressHexagon,Set.mem_insert_iff,Set.mem_singleton_iff] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num [idet,zsub]
  · let F := convexHull ℝ (latticePt '' stressHexagon)
    have hfinite : (latticePt '' stressHexagon).Finite := by
      unfold stressHexagon; exact (by simp : ({(-5,-1),(-2,-2),(3,-3),(0,2),(-2,5),(-4,2)}:Set ZPoint).Finite).image latticePt
    have hmem : ∀ p ∈ stressHexagon, latticePt p ∈ F := by
      intro p hp; exact subset_convexHull ℝ _ ⟨p,hp,rfl⟩
    have hh := chord_det_area_lower F (latticePt (-5,-1)) (latticePt (3,-3))
      (latticePt (-2,-2)) (latticePt (-2,5)) (convex_convexHull ℝ _)
      (hfinite.isCompact_convexHull ℝ).measure_ne_top
      (hmem _ (by simp [stressHexagon])) (hmem _ (by simp [stressHexagon]))
      (hmem _ (by simp [stressHexagon])) (hmem _ (by simp [stressHexagon]))
      (by norm_num [latticePt])
      (by rw [lattice_sub,lattice_sub,idet_cast]; norm_num [idet,zsub])
      (by rw [lattice_sub,lattice_sub,idet_cast]; norm_num [idet,zsub])
    rw [lattice_sub,lattice_sub,lattice_sub,idet_cast,idet_cast] at hh
    rw [exact_para_area,idet_cast]
    norm_num [idet,zsub] at hh ⊢
    exact hh

theorem positive_triangle_halfspaces (a b c x : Point)
    (hD : 0 < det2 (b-a) (c-a))
    (h1 : 0 ≤ det2 (b-a) (x-a))
    (h2 : 0 ≤ det2 (c-b) (x-b))
    (h3 : 0 ≤ det2 (a-c) (x-c)) : x ∈ triangle a b c := by
  let u := b-a
  let v := c-a
  let s := firstCoord a u v x
  let t := secondCoord a u v x
  have hs' : 0 ≤ det2 (x-a) (c-a) := by
    have h : det2 (x-a) (c-a) = det2 (a-c) (x-c) := by
      simp [det2,Pi.sub_apply]; ring
    rw [h]; exact h3
  have hsum' : det2 (x-a) (c-a)+det2 (b-a) (x-a) ≤ det2 (b-a) (c-a) := by
    have h : det2 (b-a) (c-a)-
        (det2 (x-a) (c-a)+det2 (b-a) (x-a)) = det2 (c-b) (x-b) := by
      simp [det2,Pi.sub_apply]; ring
    linarith
  have hs : 0 ≤ s := div_nonneg hs' hD.le
  have ht : 0 ≤ t := div_nonneg h1 hD.le
  have hst : s+t ≤ 1 := by
    dsimp [s,t,firstCoord,secondCoord,u,v]
    rw [← add_div,div_le_iff₀ hD,one_mul]
    exact hsum'
  refine ⟨sideMap u v ![s,t],⟨![s,t],?_,rfl⟩,?_⟩
  · change 0 ≤ s ∧ 0 ≤ t ∧ s+t ≤ 1
    exact ⟨hs,ht,hst⟩
  · rw [sideMap_apply]
    simpa [u,v,s,t,add_assoc] using (coordinates_recover a u v x hD.ne').symm

theorem convex_det_halfspace (a b : Point) :
    Convex ℝ {x : Point | 0 ≤ det2 (b-a) (x-a)} := by
  intro x hx y hy s t hs ht hsum
  change 0 ≤ det2 (b-a) (x-a) at hx
  change 0 ≤ det2 (b-a) (y-a) at hy
  change 0 ≤ det2 (b-a) (s • x+t • y-a)
  have hvec : s • x+t • y-a = s • (x-a)+t • (y-a) := by
    calc
      _ = s • x+t • y-(s • a+t • a) := by rw [← add_smul,hsum,one_smul]
      _ = _ := by rw [smul_sub,smul_sub]; abel
  rw [hvec]
  have hdet : det2 (b-a) (s • (x-a)+t • (y-a)) =
      s*det2 (b-a) (x-a)+t*det2 (b-a) (y-a) := by
    simp [det2,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]; ring
  rw [hdet]
  exact add_nonneg (mul_nonneg hs hx) (mul_nonneg ht hy)

theorem area_union_le_compact (S T : Set Point) (hS : IsCompact S) (hT : IsCompact T) :
    area (S∪T) ≤ area S+area T := by
  have he := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hS.measure_ne_top,hT.measure_ne_top⟩)
    (measure_union_le (μ:=volume) S T)
  rw [ENNReal.toReal_add hS.measure_ne_top hT.measure_ne_top] at he
  exact he

theorem stress_area_upper :
    area (convexHull ℝ (latticePt '' stressHexagon)) ≤ 30 := by
  let A := latticePt (-5,-1)
  let B := latticePt (-2,-2)
  let C := latticePt (3,-3)
  let D := latticePt (0,2)
  let E := latticePt (-2,5)
  let G := latticePt (-4,2)
  let F := convexHull ℝ (latticePt '' stressHexagon)
  have support (a b : ZPoint)
      (hs : ∀ p ∈ stressHexagon, 0 ≤ idet (zsub b a) (zsub p a)) :
      ∀ x ∈ F, 0 ≤ det2 (latticePt b-latticePt a) (x-latticePt a) := by
    have hsub : latticePt '' stressHexagon ⊆
        {x : Point | 0 ≤ det2 (latticePt b-latticePt a) (x-latticePt a)} := by
      rintro _ ⟨p,hp,rfl⟩
      change 0 ≤ det2 (latticePt b-latticePt a) (latticePt p-latticePt a)
      rw [lattice_sub,lattice_sub,idet_cast]
      exact_mod_cast hs p hp
    exact convexHull_min hsub (convex_det_halfspace _ _)
  have hAB := support (-5,-1) (-2,-2) (by
    intro p hp
    simp only [stressHexagon,Set.mem_insert_iff,Set.mem_singleton_iff] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num [idet,zsub])
  have hBC := support (-2,-2) (3,-3) (by
    intro p hp
    simp only [stressHexagon,Set.mem_insert_iff,Set.mem_singleton_iff] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num [idet,zsub])
  have hCD := support (3,-3) (0,2) (by
    intro p hp
    simp only [stressHexagon,Set.mem_insert_iff,Set.mem_singleton_iff] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num [idet,zsub])
  have hDE := support (0,2) (-2,5) (by
    intro p hp
    simp only [stressHexagon,Set.mem_insert_iff,Set.mem_singleton_iff] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num [idet,zsub])
  have hEG := support (-2,5) (-4,2) (by
    intro p hp
    simp only [stressHexagon,Set.mem_insert_iff,Set.mem_singleton_iff] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num [idet,zsub])
  have hGA := support (-4,2) (-5,-1) (by
    intro p hp
    simp only [stressHexagon,Set.mem_insert_iff,Set.mem_singleton_iff] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num [idet,zsub])
  let T1 := triangle A B C
  let T2 := triangle A C D
  let T3 := triangle A D E
  let T4 := triangle A E G
  have hcover : F ⊆ T1 ∪ T2 ∪ T3 ∪ T4 := by
    intro x hx
    have h_ab : 0 ≤ det2 (B-A) (x-A) := hAB x hx
    have h_bc : 0 ≤ det2 (C-B) (x-B) := hBC x hx
    have h_cd : 0 ≤ det2 (D-C) (x-C) := hCD x hx
    have h_de : 0 ≤ det2 (E-D) (x-D) := hDE x hx
    have h_eg : 0 ≤ det2 (G-E) (x-E) := hEG x hx
    have h_ga : 0 ≤ det2 (A-G) (x-G) := hGA x hx
    have flip (u v x : Point) : det2 (u-v) (x-v) = -det2 (v-u) (x-u) := by
      simp [det2,Pi.sub_apply]; ring
    by_cases hAC : det2 (C-A) (x-A) ≤ 0
    · apply Or.inl; apply Or.inl; apply Or.inl
      apply positive_triangle_halfspaces A B C x
      · norm_num [A,B,C,det2,latticePt,Pi.sub_apply]
      · exact h_ab
      · exact h_bc
      · rw [flip]; linarith
    · by_cases hAD : det2 (D-A) (x-A) ≤ 0
      · apply Or.inl; apply Or.inl; apply Or.inr
        apply positive_triangle_halfspaces A C D x
        · norm_num [A,C,D,det2,latticePt,Pi.sub_apply]
        · linarith
        · exact h_cd
        · rw [flip]; linarith
      · by_cases hAE : det2 (E-A) (x-A) ≤ 0
        · apply Or.inl; apply Or.inr
          apply positive_triangle_halfspaces A D E x
          · norm_num [A,D,E,det2,latticePt,Pi.sub_apply]
          · linarith
          · exact h_de
          · rw [flip]; linarith
        · apply Or.inr
          apply positive_triangle_halfspaces A E G x
          · norm_num [A,E,G,det2,latticePt,Pi.sub_apply]
          · linarith
          · exact h_eg
          · exact h_ga
  have hc1 : IsCompact T1 := triangle_compact _ _ _
  have hc2 : IsCompact T2 := triangle_compact _ _ _
  have hc3 : IsCompact T3 := triangle_compact _ _ _
  have hc4 : IsCompact T4 := triangle_compact _ _ _
  have hle : area F ≤ area (T1∪T2∪T3∪T4) :=
    ENNReal.toReal_mono (((hc1.union hc2).union hc3).union hc4).measure_ne_top (measure_mono hcover)
  have hu := area_union_le_compact (T1∪T2∪T3) T4 ((hc1.union hc2).union hc3) hc4
  have hv := area_union_le_compact (T1∪T2) T3 (hc1.union hc2) hc3
  have hx := area_union_le_compact T1 T2 hc1 hc2
  have htotal : area T1+area T2+area T3+area T4 = 30 := by
    dsimp [T1,T2,T3,T4]
    rw [triangle_area,triangle_area,triangle_area,triangle_area]
    norm_num [A,B,C,D,E,G,det2,latticePt,Pi.sub_apply]
  change area F ≤ 30
  linarith

theorem stress_no_factor_two_tight_chart (d w A B : ZPoint)
    (hd : idet d w = 1) (a b x m k H : ℤ) (hm : 0 < m) (hH : 0 < H)
    (hA : latticeChart d w A = (a,b))
    (hB : latticeChart d w B = (a+k,b+H))
    (ha : A ∈ stressHexagon) (hb : B ∈ stressHexagon)
    (hcover : ∀ p ∈ stressHexagon, latticePt (latticeChart d w p) ∈
      para (latticePt (x,b)) (latticePt (m,0)) (latticePt (k,H)))
    (harea : area (para (latticePt (x,b)) (latticePt (m,0)) (latticePt (k,H))) ≤
      2*area (convexHull ℝ (latticePt '' stressHexagon))) : False := by
  rw [strip_area x b m k H hm hH] at harea
  have hKr : ((m*H:ℤ):ℝ) ≤ 60 := by linarith [stress_area_upper]
  have hK : m*H ≤ 60 := by exact_mod_cast hKr
  exact stress_no_tight_chart d w A B hd a b x m k H hm hH hK hA hB ha hb hcover

theorem stress_enclosure_area :
    area (para (latticePt (-8,5)) (latticePt (4,-8)) (latticePt (7,0))) = 56 := by
  rw [exact_para_area,idet_cast]
  norm_num [idet]

theorem stress_enclosure_shear :
    idet (1,-2) (0,1) = 1 ∧
    latticeChart (1,-2) (0,1) (-5,-1) = (-5,-11) ∧
    latticeChart (1,-2) (0,1) (3,-3) = (3,3) ∧
    latticeChart (1,-2) (0,1) (-8,5) = (-8,-11) ∧
    latticeChart (1,-2) (0,1) (4,-8) = (4,0) ∧
    latticeChart (1,-2) (0,1) (7,0) = (7,14) := by
  norm_num [latticeChart,idet]

#print axioms originalChordGate_reverse
#print axioms originalChordGate_width
#print axioms originalChordGate_of_chart
#print axioms stress_no_original_chord
#print axioms stress_no_tight_chart
#print axioms stress_unrestricted_factor_two
#print axioms positive_triangle_halfspaces
#print axioms convex_det_halfspace
#print axioms area_union_le_compact
#print axioms stress_area_upper
#print axioms stress_no_factor_two_tight_chart
#print axioms stress_enclosure_area
#print axioms stress_enclosure_shear
end
end SignalY.LatticeParallelogram

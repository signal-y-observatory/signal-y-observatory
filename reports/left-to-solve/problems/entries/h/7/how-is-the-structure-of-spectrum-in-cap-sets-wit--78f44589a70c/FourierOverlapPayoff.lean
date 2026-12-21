import SpanIntersectionRank
import TwoDrawFamilyBridge

/-! The same nonzero-frequency mass in the upper and lower overlap estimates. -/

open Module TwoListSpanSampling TwoListOverlapBound TwoDrawFamilyBridge
open scoped BigOperators Classical
noncomputable section

namespace FourierOverlapPayoff

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
local notation "K" => ZMod 3

variable {E : Type*} [AddCommGroup E] [Module K E] [FiniteDimensional K E]
  [Fintype E] [DecidableEq E]

def lineSpan (A : Finset E) : Submodule K E := Submodule.span K (A : Set E)

def spanPart (Ω A : Finset E) : Finset E := Ω.filter fun x => x ∈ lineSpan A

def payoff (Ω : Finset E) (w : E → ℝ) (A B : Finset E) : ℝ :=
  SpanOverlapEnergy.mass Ω w (spanPart Ω A ∩ spanPart Ω B)

omit [FiniteDimensional K E] [Fintype E] in
private theorem payoff_eq (Ω : Finset E) (w : E → ℝ) (A B : Finset E) :
    payoff Ω w A B = ∑ x ∈ Ω.filter (fun x => x ∈ lineSpan A ⊓ lineSpan B), w x := by
  rw [Finset.sum_filter]
  unfold payoff SpanOverlapEnergy.mass SpanOverlapEnergy.hit
  refine Finset.sum_congr rfl fun x hx => ?_
  by_cases h : x ∈ lineSpan A ∧ x ∈ lineSpan B <;> simp [spanPart, hx, h]

omit [DecidableEq E] in
private theorem count_in (Ω : Finset E) (hΩ : (0 : E) ∉ Ω) (W : Submodule K E) :
    (Ω.filter (fun x => x ∈ W)).card ≤ 3 ^ finrank K W - 1 := by
  classical
  let _ : Fintype W := Fintype.ofFinite W
  let lift (x : E) : W := if hx : x ∈ W then ⟨x, hx⟩ else 0
  rw [← SpanIntersectionRank.nonzero_count W]
  apply Finset.card_le_card_of_injOn lift
  · intro x hx
    have hh := Finset.mem_filter.mp hx
    have hne : x ≠ 0 := by
      intro he
      exact hΩ (he ▸ hh.1)
    have hs : (⟨x, hh.2⟩ : W) ≠ 0 := by
      intro he
      exact hne (congrArg Subtype.val he)
    simpa [lift, hh.2, SpanIntersectionRank.nonzeroVectors] using hs
  · intro x hx y hy he
    have hxe := (Finset.mem_filter.mp hx).2
    have hye := (Finset.mem_filter.mp hy).2
    simpa [lift, hxe, hye] using congrArg Subtype.val he

/-- State relation for one list over the frozen base of the preceding list. -/
def validFrom (base s : State K E) : Prop :=
  s.accumulated = base.accumulated ⊔ lineSpan s.used ∧
    s.draws = base.draws + s.used.card

omit [FiniteDimensional K E] [Fintype E] [DecidableEq E] in
theorem valid_reset (base : State K E) : validFrom base (reset base) := by
  simp [validFrom, reset, lineSpan]

omit [FiniteDimensional K E] [Fintype E] in
theorem valid_advance (base s : State K E) (x : E) (h : validFrom base s)
    (hx : x ∉ s.used) : validFrom base (advance s x) := by
  rcases h with ⟨hspan, hdraws⟩
  constructor
  · change s.accumulated ⊔ Submodule.span K {x} = base.accumulated ⊔ lineSpan (insert x s.used)
    simp only [hspan, lineSpan, Finset.coe_insert, Submodule.span_insert]
    ac_rfl
  · change s.draws + 1 = base.draws + (insert x s.used).card
    rw [hdraws, Finset.card_insert_of_notMem hx, Nat.add_assoc]

omit [FiniteDimensional K E] [Fintype E] in
private theorem draw_congr_valid (pool : Finset E) (base : State K E)
    (f g : State K E → ℝ) (hef : ∀ s, validFrom base s → f s = g s)
    (n : ℕ) (s : State K E) (hs : validFrom base s) :
    draw pool f n s = draw pool g n s := by
  induction n generalizing s with
  | zero => exact hef s hs
  | succ n ih =>
    rw [draw, draw]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [ih (advance s x) (valid_advance base s x hs (Finset.mem_sdiff.mp hx).2)]

theorem terminal_payoff (Ω : Finset E) (hΩ : (0 : E) ∉ Ω) (w : E → ℝ) (δ : ℝ)
    (hδ : 0 ≤ δ) (hw : ∀ x ∈ Ω, w x ≤ δ) (s t : State K E)
    (hs : validFrom start s) (ht : validFrom s t) :
    payoff Ω w s.used t.used ≤ δ * ((3 : ℝ) ^ deficiency t - 1) := by
  have hS : s.accumulated = lineSpan s.used := by simpa [start] using hs.1
  have hN : s.draws = s.used.card := by simpa [start] using hs.2
  have ha : finrank K (lineSpan s.used) ≤ s.used.card :=
    finrank_span_finset_le_card (R := K) s.used
  have hb : finrank K (lineSpan t.used) ≤ t.used.card :=
    finrank_span_finset_le_card (R := K) t.used
  have hDims := Submodule.finrank_sup_add_finrank_inf_eq (lineSpan s.used) (lineSpan t.used)
  have hd : finrank K (lineSpan s.used ⊓ lineSpan t.used : Submodule K E) ≤ deficiency t := by
    rw [deficiency, ht.1, ht.2, hS, hN]
    omega
  let S := Ω.filter fun x => x ∈ lineSpan s.used ⊓ lineSpan t.used
  have hn : S.card ≤ 3 ^ deficiency t - 1 :=
    (count_in Ω hΩ _).trans (Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide) hd) 1)
  have ht' : ((S.card : ℕ) : ℝ) ≤ (3 : ℝ) ^ deficiency t - 1 := by
    have h : 1 ≤ (3 : ℕ) ^ deficiency t := Nat.one_le_pow _ _ (by decide)
    have h' : (S.card : ℝ) ≤ ((3 ^ deficiency t - 1 : ℕ) : ℝ) := by exact_mod_cast hn
    simpa only [Nat.cast_sub h, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using h'
  rw [payoff_eq]
  change ∑ x ∈ S, w x ≤ _
  calc
    _ ≤ ∑ _x ∈ S, δ := Finset.sum_le_sum fun x hx => hw x (Finset.mem_filter.mp hx).1
    _ = δ * (S.card : ℝ) := by simp [nsmul_eq_mul, mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left ht' hδ

omit [FiniteDimensional K E] [Fintype E] in
theorem diagonal_cap (Ω : Finset E) (w : E → ℝ) (hw : ∀ x ∈ Ω, 0 ≤ w x) (A : Finset E) :
    payoff Ω w A A ≤ ∑ x ∈ Ω, w x := by
  rw [payoff_eq]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun x hx _ => hw x hx)

/-- The terminal bound holds on reachable draws. Extend the payoff by zero on
inconsistent states, without changing the expectation from the initial state. -/
theorem two_draw_payoff (Ω : Finset E) (hΩ : (0 : E) ∉ Ω) (w : E → ℝ) (δ : ℝ)
    (hδ : 0 ≤ δ) (hw : ∀ x ∈ Ω, w x ≤ δ) (pool : Finset E) (n C : ℕ)
    (hn : n < pool.card)
    (hsparse : ∀ W : Submodule K E, finrank K W ≤ n + n →
      (pool.filter fun x => x ∈ W).card ≤ C) :
    twoDraw pool n n (fun s t : State K E => payoff Ω w s.used t.used) ≤
      δ * ((1 + 2 * ((C : ℝ) / ((pool.card - n : ℕ) : ℝ))) ^ (n + n) - 1) := by
  let f (s t : State K E) := if validFrom start s ∧ validFrom s t then
    payoff Ω w s.used t.used else 0
  have hf : ∀ s t, f s t ≤ δ * ((3 : ℝ) ^ deficiency t - 1) := by
    intro s t
    unfold f
    split
    · rename_i h
      exact terminal_payoff Ω hΩ w δ hδ hw s t h.1 h.2
    · exact mul_nonneg hδ (sub_nonneg.mpr (one_le_pow₀ (by norm_num)))
  have he : twoDraw pool n n f =
      twoDraw pool n n (fun s t : State K E => payoff Ω w s.used t.used) := by
    unfold twoDraw
    refine draw_congr_valid pool start _ _ ?_ n start ?_
    · intro s h
      refine draw_congr_valid pool s _ _ ?_ n (reset s) ?_
      · intro t ht
        simp [f, h, ht]
      · exact valid_reset s
    · have h := valid_reset (start : State K E)
      exact h
  rw [← he]
  exact two_draw_upper pool n n n C le_rfl le_rfl hn hsparse δ hδ f hf

/-- Expected total Fourier overlap, with a separate ambient-mass allowance for each diagonal. -/
theorem family_payoff_upper {I : Type*} [Fintype I] (Ω : Finset E) (hΩ : (0 : E) ∉ Ω)
    (w : E → ℝ) (δ : ℝ) (hδ : 0 ≤ δ) (hw : ∀ x ∈ Ω, w x ≤ δ)
    (D : ℝ) (hdiag : ∀ A, payoff Ω w A A ≤ D)
    (pool : Finset E) (n C : ℕ) (hn : n < pool.card)
    (hsparse : ∀ W : Submodule K E, finrank K W ≤ n + n →
      (pool.filter fun x => x ∈ W).card ≤ C) :
    let μ := sampleLaw pool n (start : State K E)
    (∑ f : I → Finset E, SampledSpanFamily.law μ f *
      (∑ i : I, ∑ j : I, payoff Ω w (f i) (f j))) ≤
      (Fintype.card I : ℝ) * ((Fintype.card I - 1 : ℕ) : ℝ) *
        (δ * ((1 + 2 * ((C : ℝ) / ((pool.card - n : ℕ) : ℝ))) ^ (n + n) - 1)) +
        (Fintype.card I : ℝ) * D := by
  intro μ
  refine (concrete_total_bound (I := I) pool n hn.le (payoff Ω w) D hdiag).trans ?_
  exact add_le_add
    (mul_le_mul_of_nonneg_left (two_draw_payoff Ω hΩ w δ hδ hw pool n C hn hsparse)
      (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))) le_rfl

/-- The lower estimate must be on the same sampled family, weight and normalization. -/
theorem contradiction_of_gap {I : Type*} [Fintype I] (Ω : Finset E) (hΩ : (0 : E) ∉ Ω)
    (w : E → ℝ) (δ : ℝ) (hδ : 0 ≤ δ) (hw : ∀ x ∈ Ω, w x ≤ δ)
    (D : ℝ) (hdiag : ∀ A, payoff Ω w A A ≤ D)
    (pool : Finset E) (n C : ℕ) (hn : n < pool.card)
    (hsparse : ∀ W : Submodule K E, finrank K W ≤ n + n →
      (pool.filter fun x => x ∈ W).card ≤ C)
    (lower : ℝ)
    (hl : lower ≤ ∑ f : I → Finset E, SampledSpanFamily.law
      (sampleLaw pool n (start : State K E)) f *
        (∑ i : I, ∑ j : I, payoff Ω w (f i) (f j)))
    (hgap : (Fintype.card I : ℝ) * ((Fintype.card I - 1 : ℕ) : ℝ) *
        (δ * ((1 + 2 * ((C : ℝ) / ((pool.card - n : ℕ) : ℝ))) ^ (n + n) - 1)) +
        (Fintype.card I : ℝ) * D < lower) :
    False :=
  (not_lt_of_ge (hl.trans (family_payoff_upper Ω hΩ w δ hδ hw D hdiag pool n C hn hsparse))) hgap

end FourierOverlapPayoff

#print axioms FourierOverlapPayoff.terminal_payoff
#print axioms FourierOverlapPayoff.diagonal_cap
#print axioms FourierOverlapPayoff.two_draw_payoff
#print axioms FourierOverlapPayoff.family_payoff_upper
#print axioms FourierOverlapPayoff.contradiction_of_gap

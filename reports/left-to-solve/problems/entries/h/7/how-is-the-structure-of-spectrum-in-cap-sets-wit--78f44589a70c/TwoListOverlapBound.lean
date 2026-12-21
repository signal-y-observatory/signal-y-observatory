import TwoListSpanSampling
import SpanOverlapEnergy
import Mathlib.Tactic.Linarith

/-! Expected overlap for the concrete two-list draw and the comparison gate. -/

open Module TwoListSpanSampling
open scoped BigOperators Classical
noncomputable section

namespace TwoListOverlapBound

variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E] [DecidableEq E]
  [FiniteDimensional K E]

def draw (pool : Finset E) (f : State K E → ℝ) : ℕ → State K E → ℝ
  | 0, s => f s
  | n + 1, s => ∑ x ∈ remaining pool s, weight pool s x * draw pool f n (advance s x)

def twoDraw (pool : Finset E) (a b : ℕ) (f : State K E → State K E → ℝ) : ℝ :=
  draw pool (fun s => draw pool (f s) b (reset s)) a start

private theorem rank_step_le (s : State K E) (x : E)
    (h : finrank K s.accumulated ≤ s.draws) :
    finrank K (advance s x).accumulated ≤ (advance s x).draws := by
  change finrank K (s.accumulated ⊔ Submodule.span K {x} : Submodule K E) ≤ s.draws + 1
  by_cases hx : x ∈ s.accumulated
  · rw [sup_eq_left.mpr ((Submodule.span_singleton_le_iff_mem x s.accumulated).mpr hx)]
    omega
  · rw [Submodule.finrank_sup_span_singleton hx]
    omega

private theorem draw_moment (pool : Finset E) (d L C : ℕ) (hL : L < pool.card)
    (hs : ∀ W : Submodule K E, finrank K W ≤ d →
      (pool.filter fun x => x ∈ W).card ≤ C)
    (B cap : ℝ) (hB : 0 ≤ B) (hcap : 0 ≤ cap)
    (f : State K E → ℝ) (Q : State K E → Prop)
    (hQ : ∀ s x, Q s → x ∈ remaining pool s → Q (advance s x))
    (hf : ∀ s, Q s → f s ≤ cap * (B * (3 : ℝ) ^ deficiency s - 1))
    (n : ℕ) (s : State K E) (hq : Q s)
    (hu : s.used ⊆ pool) (hused : s.used.card + n ≤ L)
    (hr : finrank K s.accumulated ≤ s.draws) (hd : s.draws + n ≤ d) :
    draw pool f n s ≤ cap * (B * (3 : ℝ) ^ deficiency s *
      (1 + 2 * ((C : ℝ) / ((pool.card - L : ℕ) : ℝ))) ^ n - 1) := by
  let p : ℝ := (C : ℝ) / ((pool.card - L : ℕ) : ℝ)
  have hp : 0 ≤ p := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  change _ ≤ cap * (B * (3 : ℝ) ^ deficiency s * (1 + 2 * p) ^ n - 1)
  induction n generalizing s with
  | zero => simpa [draw] using hf s hq
  | succ n ih =>
    have hlt : s.used.card < pool.card := by omega
    have hne : (remaining pool s).Nonempty := by
      apply Finset.card_pos.mp
      rw [remaining, Finset.card_sdiff_of_subset hu]
      omega
    have hnorm := row_normalized pool s hne
    have hfrac : ∑ x ∈ SpanRankStep.stalled s.accumulated pool s.used, weight pool s x ≤ p := by
      refine (conditional_cap pool s d C hu hlt (by omega) hs).trans ?_
      apply div_le_div_of_nonneg_left (Nat.cast_nonneg _) ?_ ?_
      · exact_mod_cast Nat.sub_pos_of_lt hL
      · exact_mod_cast (show pool.card - L ≤ pool.card - s.used.card by omega)
    have hsplit : (∑ x ∈ remaining pool s, weight pool s x *
        (3 : ℝ) ^ deficiency (advance s x)) =
        (3 : ℝ) ^ deficiency s *
          (1 + 2 * ∑ x ∈ SpanRankStep.stalled s.accumulated pool s.used, weight pool s x) := by
      calc
        _ = ∑ x ∈ remaining pool s, (weight pool s x +
            2 * (if x ∈ s.accumulated then weight pool s x else 0)) *
            (3 : ℝ) ^ deficiency s := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [advance_deficiency s x hr]
          by_cases hx : x ∈ s.accumulated
          · simp only [if_pos hx, pow_succ]
            ring
          · simp [hx]
        _ = _ := by
          rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum, hnorm,
            ← Finset.sum_filter]
          exact mul_comm _ _
    have hscale : 0 ≤ B * (1 + 2 * p) ^ n := by
      apply mul_nonneg hB (pow_nonneg ?_ _)
      linarith
    have hm : (∑ x ∈ remaining pool s, weight pool s x *
        (3 : ℝ) ^ deficiency (advance s x)) ≤ (3 : ℝ) ^ deficiency s * (1 + 2 * p) := by
      rw [hsplit]
      exact mul_le_mul_of_nonneg_left (by linarith)
        (pow_nonneg (by norm_num) _)
    rw [draw]
    calc
      _ ≤ ∑ x ∈ remaining pool s, weight pool s x *
          (cap * (B * (3 : ℝ) ^ deficiency (advance s x) * (1 + 2 * p) ^ n - 1)) := by
        refine Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left ?_ (weight_nonneg pool s x)
        obtain ⟨hxp, hxu⟩ := Finset.mem_sdiff.mp hx
        have hcard : (advance s x).used.card = s.used.card + 1 :=
          Finset.card_insert_of_notMem hxu
        exact ih (advance s x) (hQ s x hq hx) (Finset.insert_subset_iff.mpr ⟨hxp, hu⟩)
          (by rw [hcard]; omega) (rank_step_le s x hr) (by change s.draws + 1 + n ≤ d; omega)
      _ = cap * ((∑ x ∈ remaining pool s, weight pool s x *
          (3 : ℝ) ^ deficiency (advance s x)) * (B * (1 + 2 * p) ^ n) - 1) := by
        calc
          _ = ∑ x ∈ remaining pool s, cap *
              ((weight pool s x * (3 : ℝ) ^ deficiency (advance s x)) *
                (B * (1 + 2 * p) ^ n) - weight pool s x) := by
            refine Finset.sum_congr rfl fun _ _ => ?_
            ring
          _ = _ := by rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul, hnorm]
      _ ≤ cap * (((3 : ℝ) ^ deficiency s * (1 + 2 * p)) *
          (B * (1 + 2 * p) ^ n) - 1) :=
        mul_le_mul_of_nonneg_left (sub_le_sub_right (mul_le_mul_of_nonneg_right hm hscale) _) hcap
      _ = _ := by rw [pow_succ (1 + 2 * p)]; ring

/-- Both concrete draw phases use the same bound on how many offsets may be unavailable.
The terminal payoff can depend on both the first endpoint and the final endpoint. -/
theorem two_draw_upper (pool : Finset E) (a b L C : ℕ) (ha : a ≤ L) (hb : b ≤ L)
    (hL : L < pool.card)
    (hs : ∀ W : Submodule K E, finrank K W ≤ a + b →
      (pool.filter fun x => x ∈ W).card ≤ C)
    (cap : ℝ) (hcap : 0 ≤ cap) (f : State K E → State K E → ℝ)
    (hf : ∀ s t, f s t ≤ cap * ((3 : ℝ) ^ deficiency t - 1)) :
    twoDraw pool a b f ≤ cap *
      ((1 + 2 * ((C : ℝ) / ((pool.card - L : ℕ) : ℝ))) ^ (a + b) - 1) := by
  let p : ℝ := (C : ℝ) / ((pool.card - L : ℕ) : ℝ)
  have hp : 0 ≤ 1 + 2 * p := by
    have hn : 0 ≤ p := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    linarith
  change _ ≤ cap * ((1 + 2 * p) ^ (a + b) - 1)
  have hf' : ∀ s : State K E, s.draws ≤ a ∧ finrank K s.accumulated ≤ s.draws →
      draw pool (f s) b (reset s) ≤ cap * ((1 + 2 * p) ^ b *
        (3 : ℝ) ^ deficiency s - 1) := by
    intro s h
    have hh := draw_moment pool (a + b) L C hL hs 1 cap zero_le_one hcap
      (f s) (fun _ => True) (fun _ _ _ _ => trivial)
      (fun t _ => by simpa using hf s t) b (reset s) trivial
      (by simp [reset]) (by simpa [reset] using hb) h.2 (by
        change s.draws + b ≤ a + b
        omega)
    simpa [p, mul_comm] using hh
  -- The first phase tracks its own length, passing that information to the second phase.
  let Q : State K E → Prop := fun s => finrank K s.accumulated ≤ s.draws
  -- For arbitrary intermediate states the payoff need only be bounded on the reached level.
  let g : State K E → ℝ := fun s =>
    if s.draws = a then draw pool (f s) b (reset s) else
      cap * ((1 + 2 * p) ^ b * (3 : ℝ) ^ deficiency s - 1)
  have hz : finrank K (start : State K E).accumulated = 0 := finrank_bot K E
  have hr0 : finrank K (start : State K E).accumulated ≤ (start : State K E).draws :=
    hz.le
  have hh := draw_moment pool (a + b) L C hL hs ((1 + 2 * p) ^ b) cap
    (pow_nonneg hp _) hcap g Q (fun s x h _ => rank_step_le s x h)
    (fun s h => by
      unfold g
      split
      · rename_i he
        exact hf' s ⟨he.le, h⟩
      · exact le_rfl) a (start : State K E)
    hr0 (by simp [start]) (by simpa [start] using ha) hr0 (by simp [start])
  have same : ∀ (n : ℕ) (s : State K E), s.draws + n = a →
      draw pool g n s = draw pool (fun t => draw pool (f t) b (reset t)) n s := by
    intro n
    induction n with
    | zero =>
      intro s h
      have he : s.draws = a := by omega
      simp [draw, g, he]
    | succ n ih =>
      intro s h
      rw [draw, draw]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [ih (advance s x) (by change s.draws + 1 + n = a; omega)]
  rw [same a start (by simp [start])] at hh
  have hzD : deficiency (start : State K E) = 0 := by
    change 0 - finrank K (start : State K E).accumulated = 0
    exact Nat.zero_sub _
  simpa [twoDraw, hzD, p, pow_add, mul_comm] using hh

/-- Compare on a common mass scale. The link from the family sum to the two-draw
expectation is an explicit hypothesis, not an identification of those quantities. -/
theorem compare_with_lower {X ι : Type*} [DecidableEq X]
    (Ω : Finset X) (w : X → ℝ) (hw : ∀ x ∈ Ω, 0 ≤ w x)
    (hpos : 0 < ∑ x ∈ Ω, w x) (I : Finset ι) (S : ι → Finset X) {q : ℝ}
    (hq : 0 ≤ q) (he : ∀ i ∈ I, q ≤ SpanOverlapEnergy.mass Ω w (S i))
    (pool : Finset E) (a b L C : ℕ) (ha : a ≤ L) (hb : b ≤ L)
    (hL : L < pool.card)
    (hs : ∀ W : Submodule K E, finrank K W ≤ a + b →
      (pool.filter fun x => x ∈ W).card ≤ C)
    (cap scale : ℝ) (hcap : 0 ≤ cap) (hscale : 0 ≤ scale)
    (f : State K E → State K E → ℝ)
    (hf : ∀ s t, f s t ≤ cap * ((3 : ℝ) ^ deficiency t - 1))
    (hlink : (∑ i ∈ I, ∑ j ∈ I, SpanOverlapEnergy.mass Ω w (S i ∩ S j)) ≤
      scale * twoDraw pool a b f) :
    ((I.card : ℝ) * q) ^ 2 / (∑ x ∈ Ω, w x) ≤ scale * (cap *
      ((1 + 2 * ((C : ℝ) / ((pool.card - L : ℕ) : ℝ))) ^ (a + b) - 1)) := by
  exact (SpanOverlapEnergy.shared_energy_of_each Ω w hw hpos I S hq he).trans
    (hlink.trans (mul_le_mul_of_nonneg_left
      (two_draw_upper pool a b L C ha hb hL hs cap hcap f hf) hscale))

end TwoListOverlapBound

#print axioms TwoListOverlapBound.two_draw_upper
#print axioms TwoListOverlapBound.compare_with_lower

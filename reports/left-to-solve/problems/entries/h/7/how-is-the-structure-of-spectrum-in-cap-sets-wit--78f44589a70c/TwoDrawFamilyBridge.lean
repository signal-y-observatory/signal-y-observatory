import SampledSpanFamily
import TwoListOverlapBound
import Mathlib.Data.Fintype.Powerset

/-! The law of a selected set and the distinct-position overlap expectation. -/

open Module TwoListSpanSampling TwoListOverlapBound
open scoped BigOperators Classical
noncomputable section

namespace TwoDrawFamilyBridge

variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E]
  [DecidableEq E] [Fintype E]

/-- The base contributes rank and occurrences, but does not change the second pool. -/
def carry (base s : State K E) : State K E :=
  ⟨base.accumulated ⊔ s.accumulated, s.used, base.draws + s.draws⟩

omit [DecidableEq E] [Fintype E] in
theorem carry_start (base : State K E) : carry base start = reset base := by
  cases base
  simp [carry, start, reset]

omit [Fintype E] in
theorem advance_carry (base s : State K E) (x : E) :
    advance (carry base s) x = carry base (advance s x) := by
  simp [advance, carry, sup_assoc, Nat.add_assoc]

omit [Fintype E] in
theorem draw_carry (pool : Finset E) (g : Finset E → ℝ) (n : ℕ) (base s : State K E) :
    draw pool (fun t => g t.used) n (carry base s) =
      draw pool (fun t => g t.used) n s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    have hr : remaining pool (carry base s) = remaining pool s := rfl
    have hw (x : E) : weight pool (carry base s) x = weight pool s x := rfl
    rw [draw, draw, hr]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hw, advance_carry, ih]

/-- The distribution of the terminal set of used offsets. -/
def sampleLaw (pool : Finset E) (n : ℕ) (s : State K E) (u : Finset E) : ℝ :=
  draw pool (fun t => if t.used = u then 1 else 0) n s

theorem draw_expand (pool : Finset E) (g : Finset E → ℝ) (n : ℕ) (s : State K E) :
    draw pool (fun t => g t.used) n s =
      ∑ u : Finset E, sampleLaw pool n s u * g u := by
  induction n generalizing s with
  | zero => simp [draw, sampleLaw]
  | succ n ih =>
    rw [draw]
    calc
      _ = ∑ x ∈ remaining pool s, weight pool s x *
          (∑ u : Finset E, sampleLaw pool n (advance s x) u * g u) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [ih]
      _ = ∑ u : Finset E, ∑ x ∈ remaining pool s,
          (weight pool s x * sampleLaw pool n (advance s x) u) * g u := by
        simp only [Finset.mul_sum, ← mul_assoc]
        exact Finset.sum_comm
      _ = _ := by simp only [sampleLaw, draw, Finset.sum_mul]

omit [Fintype E] in
theorem draw_one (pool : Finset E) (n : ℕ) (s : State K E)
    (hu : s.used ⊆ pool) (hlen : s.used.card + n ≤ pool.card) :
    draw pool (fun _ => 1) n s = 1 := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [draw]
    have hne : (remaining pool s).Nonempty := by
      apply Finset.card_pos.mp
      rw [remaining, Finset.card_sdiff_of_subset hu]
      omega
    calc
      _ = ∑ x ∈ remaining pool s, weight pool s x := by
        refine Finset.sum_congr rfl fun x hx => ?_
        obtain ⟨hxp, hxu⟩ := Finset.mem_sdiff.mp hx
        have hcard : (advance s x).used.card = s.used.card + 1 :=
          Finset.card_insert_of_notMem hxu
        rw [ih (advance s x) (Finset.insert_subset_iff.mpr ⟨hxp, hu⟩)
          (by rw [hcard]; omega), mul_one]
      _ = 1 := row_normalized pool s hne

theorem sampleLaw_total (pool : Finset E) (n : ℕ) (s : State K E)
    (hu : s.used ⊆ pool) (hlen : s.used.card + n ≤ pool.card) :
    ∑ u, sampleLaw pool n s u = 1 := by
  have h := draw_expand pool (fun _ => 1) n s
  rw [draw_one pool n s hu hlen] at h
  simpa only [mul_one] using h.symm

omit [Fintype E] in
theorem sampleLaw_nonneg (pool : Finset E) (n : ℕ) (s : State K E) (u : Finset E) :
    0 ≤ sampleLaw pool n s u := by
  unfold sampleLaw
  induction n generalizing s with
  | zero =>
    rw [draw]
    split <;> norm_num
  | succ n ih =>
    rw [draw]
    exact Finset.sum_nonneg fun x _ => mul_nonneg (weight_nonneg pool s x) (ih _)

/-- The second pool is reset, so the outcome sets have product law, even though
the rank used to analyze them accumulates across the phases. -/
theorem twoDraw_pairMean (pool : Finset E) (n : ℕ) (cost : Finset E → Finset E → ℝ) :
    twoDraw pool n n (fun s t : State K E => cost s.used t.used) =
      SampledSpanFamily.pairMean (sampleLaw pool n (start : State K E)) cost := by
  have hi (s : State K E) :
      draw pool (fun t => cost s.used t.used) n (reset s) =
        ∑ u, sampleLaw pool n (start : State K E) u * cost s.used u := by
    rw [← carry_start s, draw_carry, draw_expand]
  unfold twoDraw
  simp_rw [hi]
  rw [draw_expand pool (fun v => ∑ u, sampleLaw pool n (start : State K E) u * cost v u)]
  unfold SampledSpanFamily.pairMean
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [Finset.mul_sum, mul_assoc]

theorem concrete_family {I : Type*} [Fintype I] (pool : Finset E) (n : ℕ)
    (hn : n ≤ pool.card) (cost : Finset E → Finset E → ℝ) :
    let μ := sampleLaw pool n (start : State K E)
    (∑ f : I → Finset E, SampledSpanFamily.law μ f * SampledSpanFamily.offDiagonal cost f) =
      (Fintype.card I : ℝ) * ((Fintype.card I - 1 : ℕ) : ℝ) *
        twoDraw pool n n (fun s t : State K E => cost s.used t.used) := by
  intro μ
  have hm : ∑ u, μ u = 1 :=
    sampleLaw_total pool n start (by simp [start]) (by simpa [start] using hn)
  rw [SampledSpanFamily.expected_offDiagonal μ hm, twoDraw_pairMean]

theorem concrete_total_bound {I : Type*} [Fintype I] (pool : Finset E) (n : ℕ)
    (hn : n ≤ pool.card) (cost : Finset E → Finset E → ℝ)
    (diag : ℝ) (hd : ∀ u, cost u u ≤ diag) :
    let μ := sampleLaw pool n (start : State K E)
    (∑ f : I → Finset E, SampledSpanFamily.law μ f * (∑ i : I, ∑ j : I, cost (f i) (f j))) ≤
      (Fintype.card I : ℝ) * ((Fintype.card I - 1 : ℕ) : ℝ) *
        twoDraw pool n n (fun s t : State K E => cost s.used t.used) +
        (Fintype.card I : ℝ) * diag := by
  intro μ
  have hm : ∑ u, μ u = 1 :=
    sampleLaw_total pool n start (by simp [start]) (by simpa [start] using hn)
  rw [twoDraw_pairMean]
  exact SampledSpanFamily.expected_total_le μ hm (sampleLaw_nonneg pool n start) cost diag hd

end TwoDrawFamilyBridge

#print axioms TwoDrawFamilyBridge.sampleLaw_total
#print axioms TwoDrawFamilyBridge.twoDraw_pairMean
#print axioms TwoDrawFamilyBridge.concrete_family
#print axioms TwoDrawFamilyBridge.concrete_total_bound

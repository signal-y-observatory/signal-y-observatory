import FourierOverlapPayoff
import RetainedOverlapLower
import SameFamilyOverlap

/-! Identify the sampled span-intersection payoff with the retained-fiber
Fourier mass, then compare both bounds under the actual draw law. -/

open scoped BigOperators Classical
noncomputable section

namespace ConcreteFourierGap
open Module FourierOverlapPayoff TwoDrawFamilyBridge TwoListSpanSampling

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
local notation "K" => ZMod 3

variable {U V E I : Type*} [AddCommGroup U] [Fintype U] [AddCommGroup V] [Fintype V]
  [AddCommGroup E] [Module K E] [FiniteDimensional K E] [Fintype E] [DecidableEq E]
  [Fintype I] [Nonempty I]

def labels (φ : E ↪ AddChar V ℂ) (Ω a : Finset E) : Finset (AddChar V ℂ) :=
  (spanPart Ω a).map φ

def avgWeight (φ : E ↪ AddChar V ℂ) (A : U → Finset V) (x : E) : ℝ :=
  (∑ u, RetainedOverlapLower.weight (A u) (φ x)) / (Fintype.card U : ℝ)

theorem payoff_as_fibers (φ : E ↪ AddChar V ℂ) (A : U → Finset V) (Ω a b : Finset E) :
    payoff Ω (avgWeight φ A) a b =
      (∑ u, RetainedFiberInputs.normalized (A u) (labels φ Ω a ∩ labels φ Ω b)) /
        (Fintype.card U : ℝ) := by
  let G := spanPart Ω a ∩ spanPart Ω b
  have hG : G ⊆ Ω := fun x hx => (Finset.mem_filter.mp (Finset.mem_inter.mp hx).1).1
  have hfilter : Ω.filter (fun x => x ∈ spanPart Ω a ∩ spanPart Ω b) = G := by
    ext x
    simp only [Finset.mem_filter]
    exact ⟨And.right, fun hx => ⟨hG hx, hx⟩⟩
  have hl : labels φ Ω a ∩ labels φ Ω b = G.map φ := by
    exact (Finset.map_inter _ _).symm
  rw [hl]
  simp only [payoff, SpanOverlapEnergy.mass, SpanOverlapEnergy.hit, mul_ite, mul_one,
    mul_zero, ← Finset.sum_filter, hfilter, ← RetainedOverlapLower.sum_weight, Finset.sum_map]
  unfold avgWeight
  rw [← Finset.sum_div, Finset.sum_comm]

theorem family_as_fibers (φ : E ↪ AddChar V ℂ) (A : U → Finset V) (Ω : Finset E)
    (f : I → Finset E) :
    (∑ i, ∑ j, payoff Ω (avgWeight φ A) (f i) (f j)) =
      (Fintype.card I : ℝ) ^ 2 * RetainedOverlapLower.overlap A (fun i => labels φ Ω (f i)) := by
  have hu : (0 : ℝ) < Fintype.card U := by exact_mod_cast Fintype.card_pos
  have hi : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  let F (u : U) (i j : I) :=
    RetainedFiberInputs.normalized (A u) (labels φ Ω (f i) ∩ labels φ Ω (f j))
  have hswap : (∑ i, ∑ j, ∑ u, F u i j) = ∑ u, ∑ i, ∑ j, F u i j := by
    calc
      _ = ∑ i, ∑ u, ∑ j, F u i j := by
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  simp_rw [payoff_as_fibers]
  unfold RetainedOverlapLower.overlap
  change (∑ i, ∑ j, (∑ u, F u i j) / (Fintype.card U : ℝ)) = _
  simp_rw [← Finset.sum_div]
  rw [hswap]
  field_simp
  rfl

def familyLaw (pool : Finset E) (d : ℕ) (f : I → Finset E) : ℝ :=
  SampledSpanFamily.law (sampleLaw pool d (start : State K E)) f

theorem concrete_gap (φ : E ↪ AddChar V ℂ) (A : U → Finset V) (R : Finset U) (Ω pool : Finset E)
    (d C : ℕ) {t δ D η q : ℝ} (hΩ : (0 : E) ∉ Ω) (hd₀ : d < pool.card)
    (hsparse : ∀ W : Submodule K E, finrank K W ≤ d + d →
      (pool.filter fun x => x ∈ W).card ≤ C)
    (hη : 0 ≤ η) (hq : 0 ≤ q)
    (hgood : ∀ a, 0 < sampleLaw pool d (start : State K E) a →
      (Fintype.card U : ℝ) * η ≤ (RetainedFiberInputs.good A R (labels φ Ω a) q).card)
    (hw : ∀ x ∈ Ω, avgWeight φ A x ≤ δ) (hdiag : ∀ a, payoff Ω (avgWeight φ A) a a ≤ D)
    (ht : 4 ≤ t) (hd : (d : ℝ) ≤ t ^ 4)
    (hp : (C : ℝ) / ((pool.card - d : ℕ) : ℝ) ≤ 1 / t ^ 7)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1 / t ^ 17) (hD : D / (Fintype.card I : ℝ) ≤ 1 / t ^ 20)
    (hprod : 1 / t ^ 9 ≤ η * q) : False := by
  let M := (Fintype.card I : ℝ)
  let p := (C : ℝ) / ((pool.card - d : ℕ) : ℝ)
  let μ : (I → Finset E) → ℝ := familyLaw pool d
  have hMnat : 1 ≤ Fintype.card I := Fintype.card_pos
  have hM : 1 ≤ M := by dsimp [M]; exact_mod_cast hMnat
  have hMsq : 0 < M ^ 2 := pow_pos (by linarith : 0 < M) 2
  have hμ : ∑ f, μ f = 1 := by
    apply SampledSpanFamily.law_total
    exact sampleLaw_total pool d start (by simp [start]) (by simpa [start] using hd₀.le)
  have hμ₀ (f : I → Finset E) : 0 ≤ μ f :=
    Finset.prod_nonneg fun i _ => sampleLaw_nonneg pool d start (f i)
  have hpoint (f : I → Finset E) (hf : 0 < μ f) (i : I) :
      0 < sampleLaw pool d (start : State K E) (f i) := by
    by_contra! h
    have hz := le_antisymm h (sampleLaw_nonneg pool d start (f i))
    have hz' : μ f = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hz
    linarith
  have hl (f : I → Finset E) (hf : 0 < μ f) :
      (η * q) ^ 2 ≤ RetainedOverlapLower.overlap A (fun i => labels φ Ω (f i)) :=
    RetainedOverlapLower.lower A R _ hη hq fun i => hgood (f i) (hpoint f hf i)
  have hL : 1 / t ^ 18 ≤ (η * q) ^ 2 := by
    have ht₀ : 0 < t := by linarith
    calc
      _ = (1 / t ^ 9) ^ 2 := by field_simp
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hprod 2
  have hsum : M ^ 2 * (η * q) ^ 2 ≤
      ∑ f : I → Finset E, μ f * (∑ i, ∑ j, payoff Ω (avgWeight φ A) (f i) (f j)) := by
    calc
      _ = ∑ f : I → Finset E, μ f * (M ^ 2 * (η * q) ^ 2) := by rw [← Finset.sum_mul, hμ, one_mul]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro f _
        rcases (hμ₀ f).eq_or_lt with hz | hh
        · simp [← hz]
        · rw [family_as_fibers]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hl f hh) hMsq.le) hh.le
  have hbound := family_payoff_upper (I := I) Ω hΩ (avgWeight φ A) δ hδ hw D hdiag pool d C hd₀ hsparse
  have hcombine := hsum.trans hbound
  rw [Nat.cast_sub hMnat, Nat.cast_one] at hcombine
  have hgap := SmallStallBudget.gap_of_envelopes d ht (by positivity) hδ hM hd hp hδ' hD hL
  have hlt := mul_lt_mul_of_pos_left hgap hMsq
  have he : M ^ 2 * (((M - 1) / M) * (δ * ((1 + 2 * p) ^ (d + d) - 1)) + D / M) =
      M * (M - 1) * (δ * ((1 + 2 * p) ^ (d + d) - 1)) + M * D := by
    have hM₀ : 0 < M := by linarith
    field_simp <;> ring
  rw [he] at hlt
  exact (not_lt_of_ge hcombine) hlt

#print axioms payoff_as_fibers
#print axioms family_as_fibers
#print axioms concrete_gap
end ConcreteFourierGap

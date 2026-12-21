import SpanOverlapEnergy
import SampledSpanFamily
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Compare the two overlap bounds at unit total mass in every retained fiber. -/

open scoped BigOperators Classical
noncomputable section

namespace FiberFamilyGap

open SpanOverlapEnergy

variable {V I X A : Type*} [Fintype V] [Nonempty V] [Fintype I] [DecidableEq X]

def goodPos (Ω : V → Finset X) (w : V → X → ℝ) (S : V → I → Finset X) (q : ℝ) (v : V) :
    Finset I := Finset.univ.filter fun i => q ≤ mass (Ω v) (w v) (S v i)

def goodFiber (Ω : V → Finset X) (w : V → X → ℝ) (S : V → I → Finset X) (q : ℝ) (i : I) :
    Finset V := Finset.univ.filter fun v => q ≤ mass (Ω v) (w v) (S v i)

def totalOverlap (Ω : V → Finset X) (w : V → X → ℝ) (S : V → I → Finset X) : ℝ :=
  ∑ v, ∑ i : I, ∑ j : I, mass (Ω v) (w v) (S v i ∩ S v j)

omit [Nonempty V] in
theorem good_transpose (Ω : V → Finset X) (w : V → X → ℝ) (S : V → I → Finset X) (q : ℝ) :
    ∑ v, (goodPos Ω w S q v).card = ∑ i, (goodFiber Ω w S q i).card := by
  simp only [goodPos, goodFiber, Finset.card_eq_sum_ones, Finset.sum_filter]
  exact Finset.sum_comm

private theorem mass_nonneg (Ω : Finset X) (w : X → ℝ) (hw : ∀ x ∈ Ω, 0 ≤ w x)
    (S : Finset X) : 0 ≤ mass Ω w S := by
  unfold mass
  refine Finset.sum_nonneg fun x hx => mul_nonneg (hw x hx) ?_
  unfold hit
  split <;> norm_num

/-- Dividing by a fiber's total mass scales every selected span or intersection
by the same factor. The positive-total restriction is used when applying bounds. -/
theorem mass_normalized (Ω : Finset X) (w : X → ℝ) (S : Finset X) :
    mass Ω (fun x => w x / (∑ y ∈ Ω, w y)) S =
      mass Ω w S / (∑ y ∈ Ω, w y) := by
  unfold mass
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [div_mul_eq_mul_div]

theorem self_pair_normalized (Ω : Finset X) (w : X → ℝ) (S : Finset X) (raw : ℝ)
    (h : 0 < ∑ x ∈ Ω, w x) (hcap : mass Ω w S ≤ raw) :
    mass Ω (fun x => w x / (∑ y ∈ Ω, w y)) S ≤ raw / (∑ y ∈ Ω, w y) := by
  rw [mass_normalized]
  exact div_le_div_of_nonneg_right hcap h.le

/-- Count the good sample-fiber incidences in either order. No common good set of fibers
for all sample positions is required. -/
theorem lower (Ω : V → Finset X) (w : V → X → ℝ) (S : V → I → Finset X) (ν : ℕ) (q : ℝ)
    (hq : 0 ≤ q) (hw : ∀ v x, x ∈ Ω v → 0 ≤ w v x)
    (hn : ∀ v, ∑ x ∈ Ω v, w v x = 1)
    (hg : ∀ i, ν ≤ (goodFiber Ω w S q i).card) :
    (((Fintype.card I : ℝ) * (ν : ℝ)) * q) ^ 2 / (Fintype.card V : ℝ) ≤
      totalOverlap Ω w S := by
  have hnV : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
  let c (v : V) : ℝ := ((goodPos Ω w S q v).card : ℝ) * q
  have hcnt : Fintype.card I * ν ≤ ∑ v, (goodPos Ω w S q v).card := by
    rw [good_transpose]
    simpa [nsmul_eq_mul] using
      (Finset.sum_le_sum (s := (Finset.univ : Finset I)) (fun i _ => hg i))
  have hs : ((Fintype.card I : ℝ) * (ν : ℝ)) * q ≤ ∑ v, c v := by
    have h' : (Fintype.card I : ℝ) * (ν : ℝ) ≤
        ∑ v, ((goodPos Ω w S q v).card : ℝ) := by exact_mod_cast hcnt
    unfold c
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right h' hq
  have hsq : (∑ v, c v) ^ 2 ≤ (Fintype.card V : ℝ) * ∑ v, c v ^ 2 := by
    simpa [nsmul_eq_mul] using
      (Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset V) (fun _ => (1 : ℝ)) c)
  have hf (v : V) : c v ^ 2 ≤ ∑ i : I, ∑ j : I, mass (Ω v) (w v) (S v i ∩ S v j) := by
    let J := goodPos Ω w S q v
    have hh := shared_energy_of_each (Ω v) (w v) (hw v) (by rw [hn v]; exact zero_lt_one)
      J (S v) hq (fun i hi => (Finset.mem_filter.mp hi).2)
    have hh' : c v ^ 2 ≤ ∑ i ∈ J, ∑ j ∈ J, mass (Ω v) (w v) (S v i ∩ S v j) := by
      simpa [c, J, hn v] using hh
    refine hh'.trans ?_
    calc
      _ ≤ ∑ i ∈ J, ∑ j : I, mass (Ω v) (w v) (S v i ∩ S v j) :=
        Finset.sum_le_sum fun i _ =>
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ J)
            (fun j _ _ => mass_nonneg _ _ (hw v) _)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ J)
        (fun i _ _ => Finset.sum_nonneg fun j _ => mass_nonneg _ _ (hw v) _)
  apply (div_le_iff₀ hnV).2
  have hnon : 0 ≤ ((Fintype.card I : ℝ) * (ν : ℝ)) * q :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hq
  calc
    _ ≤ (∑ v, c v) ^ 2 := pow_le_pow_left₀ hnon hs 2
    _ ≤ (Fintype.card V : ℝ) * totalOverlap Ω w S := hsq.trans (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun v _ => hf v) hnV.le)
    _ = _ := mul_comm _ _

section Comparison

variable [Fintype A]

/-- The lower bound only has to hold on families with positive sampling weight. -/
theorem expected_lower (Ω : V → Finset X) (w : V → X → ℝ) (S : V → A → Finset X)
    (μ : A → ℝ) (hμ : ∑ a, μ a = 1) (hm : ∀ a, 0 ≤ μ a) (ν : ℕ) (q : ℝ)
    (hq : 0 ≤ q) (hw : ∀ v x, x ∈ Ω v → 0 ≤ w v x)
    (hn : ∀ v, ∑ x ∈ Ω v, w v x = 1)
    (hg : ∀ a, 0 < μ a →
      ν ≤ (Finset.univ.filter (fun v => q ≤ mass (Ω v) (w v) (S v a))).card) :
    (((Fintype.card I : ℝ) * (ν : ℝ)) * q) ^ 2 / (Fintype.card V : ℝ) ≤
      ∑ f : I → A, SampledSpanFamily.law μ f *
        ∑ v, ∑ i : I, ∑ j : I, mass (Ω v) (w v) (S v (f i) ∩ S v (f j)) := by
  let L := (((Fintype.card I : ℝ) * (ν : ℝ)) * q) ^ 2 / (Fintype.card V : ℝ)
  change L ≤ _
  have hprod : ∀ f : I → A, 0 ≤ SampledSpanFamily.law μ f :=
    fun f => Finset.prod_nonneg fun i _ => hm (f i)
  have hsingle (f : I → A) (hf : 0 < SampledSpanFamily.law μ f) (i : I) :
      0 < μ (f i) := by
    rcases (hm (f i)).eq_or_lt with he | he
    · have hz : SampledSpanFamily.law μ f = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) he.symm
      rw [hz] at hf
      exact False.elim (lt_irrefl _ hf)
    · exact he
  have hrow (f : I → A) (hf : 0 < SampledSpanFamily.law μ f) :
      L ≤ ∑ v, ∑ i : I, ∑ j : I, mass (Ω v) (w v) (S v (f i) ∩ S v (f j)) :=
    lower Ω w (fun v i => S v (f i)) ν q hq hw hn
      (fun i => hg (f i) (hsingle f hf i))
  calc
    L = ∑ f : I → A, SampledSpanFamily.law μ f * L := by
      rw [← Finset.sum_mul, SampledSpanFamily.law_total μ hμ, one_mul]
    _ ≤ _ := by
      refine Finset.sum_le_sum fun f _ => ?_
      rcases (hprod f).eq_or_lt with hz | hp
      · simp [← hz]
      · exact mul_le_mul_of_nonneg_left (hrow f hp) hp.le

/-- Put the good-incidence lower bound and the two-draw upper bound on the same
expected sum. The distinct-pair average and the self-pair cap are separate inputs. -/
theorem same_scale (Ω : V → Finset X) (w : V → X → ℝ) (S : V → A → Finset X)
    (μ : A → ℝ) (hμ : ∑ a, μ a = 1) (hm : ∀ a, 0 ≤ μ a) (ν : ℕ) (q B D : ℝ)
    (hq : 0 ≤ q) (hw : ∀ v x, x ∈ Ω v → 0 ≤ w v x)
    (hn : ∀ v, ∑ x ∈ Ω v, w v x = 1)
    (hg : ∀ a, 0 < μ a →
      ν ≤ (Finset.univ.filter (fun v => q ≤ mass (Ω v) (w v) (S v a))).card)
    (hB : ∀ v, SampledSpanFamily.pairMean μ
      (fun a b => mass (Ω v) (w v) (S v a ∩ S v b)) ≤ B)
    (hD : ∀ v a, mass (Ω v) (w v) (S v a ∩ S v a) ≤ D) :
    (((Fintype.card I : ℝ) * (ν : ℝ)) * q) ^ 2 / (Fintype.card V : ℝ) ≤
      (Fintype.card V : ℝ) * ((Fintype.card I : ℝ) * ((Fintype.card I - 1 : ℕ) : ℝ) * B +
        (Fintype.card I : ℝ) * D) := by
  refine (expected_lower Ω w S μ hμ hm ν q hq hw hn hg (I := I)).trans ?_
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ _v : V, ((Fintype.card I : ℝ) * ((Fintype.card I - 1 : ℕ) : ℝ) * B +
        (Fintype.card I : ℝ) * D) := by
      refine Finset.sum_le_sum fun v _ => ?_
      have he := SampledSpanFamily.expected_total_le μ hμ hm
        (fun a b => mass (Ω v) (w v) (S v a ∩ S v b)) D (hD v) (I := I)
      simp_rw [Finset.mul_sum] at he
      refine he.trans ?_
      exact add_le_add (mul_le_mul_of_nonneg_left (hB v)
        (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))) le_rfl
    _ = _ := by simp [nsmul_eq_mul, mul_add]

/-- Divide by the number of fibers and by the number of ordered position pairs,
retaining the diagonal correction. -/
theorem normalized_scale [Nonempty I] (Ω : V → Finset X) (w : V → X → ℝ)
    (S : V → A → Finset X) (μ : A → ℝ) (hμ : ∑ a, μ a = 1)
    (hm : ∀ a, 0 ≤ μ a) (ν : ℕ) (q B D : ℝ) (hq : 0 ≤ q)
    (hw : ∀ v x, x ∈ Ω v → 0 ≤ w v x) (hn : ∀ v, ∑ x ∈ Ω v, w v x = 1)
    (hg : ∀ a, 0 < μ a →
      ν ≤ (Finset.univ.filter (fun v => q ≤ mass (Ω v) (w v) (S v a))).card)
    (hB : ∀ v, SampledSpanFamily.pairMean μ
      (fun a b => mass (Ω v) (w v) (S v a ∩ S v b)) ≤ B)
    (hD : ∀ v a, mass (Ω v) (w v) (S v a ∩ S v a) ≤ D) :
    (((ν : ℝ) * q) / (Fintype.card V : ℝ)) ^ 2 ≤
      (((Fintype.card I - 1 : ℕ) : ℝ) / (Fintype.card I : ℝ)) * B +
        D / (Fintype.card I : ℝ) := by
  let M : ℝ := Fintype.card I
  let H : ℝ := Fintype.card V
  let M' : ℝ := ((Fintype.card I - 1 : ℕ) : ℝ)
  have hM : 0 < M := by dsimp [M]; exact_mod_cast Fintype.card_pos
  have hH : 0 < H := by dsimp [H]; exact_mod_cast Fintype.card_pos
  have hs := same_scale (I := I) Ω w S μ hμ hm ν q B D hq hw hn hg hB hD
  change ((M * (ν : ℝ)) * q) ^ 2 / H ≤ H * (M * M' * B + M * D) at hs
  change (((ν : ℝ) * q) / H) ^ 2 ≤ (M' / M) * B + D / M
  apply le_of_mul_le_mul_of_pos_right _ (mul_pos hH (pow_pos hM 2))
  calc
    _ = ((M * (ν : ℝ)) * q) ^ 2 / H := by field_simp
    _ ≤ _ := hs
    _ = _ := by field_simp

end Comparison
/-- An exact sufficient gap between three powers, allowing room for exponent losses.
This does not assert that the paper-specific estimates meet these envelopes. -/
theorem strict_power_gap {t L B D : ℝ} (ht : 2 ≤ t)
    (hl : 1 / t ^ 9 ≤ L) (hb : B ≤ 1 / t ^ 10) (hd : D ≤ 1 / t ^ 11) :
    B + D < L := by
  have hp : 0 < t := by linarith
  have hpow : 0 ≤ (t - 2) * (t + 1) := mul_nonneg (by linarith) (by linarith)
  have hlt : t + 1 < t ^ 2 := by nlinarith
  refine lt_of_le_of_lt (add_le_add hb hd) (lt_of_lt_of_le ?_ hl)
  apply lt_of_mul_lt_mul_of_nonneg_right _ (pow_nonneg hp.le 11)
  calc
    _ = t + 1 := by field_simp
    _ < t ^ 2 := hlt
    _ = _ := by field_simp

end FiberFamilyGap

#print axioms FiberFamilyGap.lower
#print axioms FiberFamilyGap.expected_lower
#print axioms FiberFamilyGap.same_scale
#print axioms FiberFamilyGap.normalized_scale
#print axioms FiberFamilyGap.strict_power_gap
#print axioms FiberFamilyGap.self_pair_normalized

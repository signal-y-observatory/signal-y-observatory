import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Image
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace AffineStretch

abbrev Point := ℝ × ℝ

def dist2 (a b : Point) : ℝ := (b.1 - a.1)^2 + (b.2 - a.2)^2

def det (a b c : Point) : ℝ :=
  (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

def stretch (t : ℝ) (p : Point) : Point := (t * p.1, p.2)

def Similar (S T : Set Point) : Prop :=
  ∃ (f : Point → Point) (u : ℝ), 0 < u ∧ f '' S = T ∧
    ∀ a ∈ S, ∀ b ∈ S, dist2 (f a) (f b) = u * dist2 a b

def affine (a b c d e f : ℝ) (p : Point) : Point :=
  (a * p.1 + b * p.2 + e, c * p.1 + d * p.2 + f)

def AllAffineImages (S : Set Point) : Prop :=
  ∀ a b c d e f : ℝ, a * d - b * c ≠ 0 → Similar S (affine a b c d e f '' S)

def DistanceBounded (S : Set Point) : Prop :=
  ∃ M : ℝ, 0 < M ∧ ∀ a ∈ S, ∀ b ∈ S, dist2 a b ≤ M

def HasTriangle (S : Set Point) : Prop :=
  ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, det a b c ≠ 0

theorem dist_nonneg (a b : Point) : 0 ≤ dist2 a b := by
  unfold dist2
  exact add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem gram (a b c : Point) :
    4 * det a b c ^ 2 =
      4 * dist2 a b * dist2 a c - (dist2 a b + dist2 a c - dist2 b c)^2 := by
  unfold det dist2
  ring

theorem similarity_area {S : Set Point} {f : Point → Point} {u : ℝ}
    (hf : ∀ a ∈ S, ∀ b ∈ S, dist2 (f a) (f b) = u * dist2 a b)
    {a b c : Point} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) :
    det (f a) (f b) (f c) ^ 2 = u^2 * det a b c ^ 2 := by
  have h := gram (f a) (f b) (f c)
  rw [hf a ha b hb, hf a ha c hc, hf b hb c hc] at h
  have hscaled : 4 * det (f a) (f b) (f c) ^ 2 = u^2 * (4 * det a b c ^ 2) := by
    rw [h, gram a b c]
    ring
  apply mul_left_cancel₀ (show (4 : ℝ) ≠ 0 by norm_num)
  calc
    _ = u^2 * (4 * det a b c ^ 2) := hscaled
    _ = _ := by ring

theorem stretch_det (t : ℝ) (a b c : Point) :
    det (stretch t a) (stretch t b) (stretch t c) = t * det a b c := by
  unfold det stretch
  dsimp
  ring

theorem det_bound {M : ℝ} {a b c : Point} (hM : 0 ≤ M)
    (hb : dist2 a b ≤ M) (hc : dist2 a c ≤ M) : det a b c ^ 2 ≤ M^2 := by
  have hp := mul_le_mul hb hc (dist_nonneg a c) hM
  nlinarith only [gram a b c, hp, sq_nonneg (dist2 a b + dist2 a c - dist2 b c)]

theorem horizontal_pair {S : Set Point} (h : HasTriangle S) :
    ∃ p ∈ S, ∃ q ∈ S, q.1 - p.1 ≠ 0 := by
  obtain ⟨a, ha, b, hb, c, hc, hd⟩ := h
  by_cases hx : b.1 - a.1 = 0
  · refine ⟨a, ha, c, hc, ?_⟩
    intro hy
    exact hd (by simp [det, hx, hy])
  · exact ⟨a, ha, b, hb, hx⟩

/-- A bounded noncollinear set fails the all-affine-images test on a horizontal stretch. -/
theorem stretch_obstruction {S : Set Point} (hB : DistanceBounded S) (hT : HasTriangle S) :
    ∃ t : ℝ, 1 < t ∧ ¬ Similar S (stretch t '' S) := by
  obtain ⟨M, hM, hBound⟩ := hB
  have hpair := horizontal_pair hT
  obtain ⟨a, ha, b, hb, c, hc, hdet⟩ := hT
  obtain ⟨p, hp, q, hq, hdx⟩ := hpair
  let d : ℝ := (q.1 - p.1)^2
  let A : ℝ := det a b c ^ 2
  have hd : 0 < d := sq_pos_of_ne_zero hdx
  have hA : 0 < A := sq_pos_of_ne_zero hdet
  let K : ℝ := d^2 * A
  have hK : 0 < K := mul_pos (pow_pos hd 2) hA
  let t : ℝ := M^4 / K + 1
  have ht : 1 < t := by
    dsimp [t]
    linarith only [div_pos (pow_pos hM 4) hK]
  have ht0 : 0 < t := by linarith
  have hlarge : M^4 < t^2 * K := calc
    M^4 < t * K := by
      dsimp [t]
      rw [add_mul, div_mul_cancel₀ _ hK.ne', one_mul]
      linarith
    _ ≤ t^2 * K := by
      have hm := mul_le_mul_of_nonneg_right ht.le ht0.le
      rw [one_mul, ← pow_two] at hm
      exact mul_le_mul_of_nonneg_right hm hK.le
  refine ⟨t, ht, ?_⟩
  intro hs
  obtain ⟨f, u, hu, heq, hf⟩ := hs
  have hinto (x : Point) (hx : x ∈ S) : ∃ y ∈ S, stretch t y = f x := by
    show f x ∈ stretch t '' S
    rw [← heq]
    exact ⟨x, hx, rfl⟩
  have honto (x : Point) (hx : x ∈ S) : ∃ y ∈ S, f y = stretch t x := by
    show stretch t x ∈ f '' S
    rw [heq]
    exact ⟨x, hx, rfl⟩
  obtain ⟨p', hp', ep⟩ := honto p hp
  obtain ⟨q', hq', eq⟩ := honto q hq
  have hstretch : t^2 * d ≤ dist2 (stretch t p) (stretch t q) := by
    calc
      t^2 * d = (t * q.1 - t * p.1)^2 := by dsimp [d]; ring
      _ ≤ dist2 (stretch t p) (stretch t q) := by
        change (t * q.1 - t * p.1)^2 ≤ (t * q.1 - t * p.1)^2 + (q.2 - p.2)^2
        exact le_add_of_nonneg_right (sq_nonneg _)
  have hdist : t^2 * d ≤ u * M := by
    rw [← ep, ← eq, hf p' hp' q' hq'] at hstretch
    exact hstretch.trans (mul_le_mul_of_nonneg_left (hBound p' hp' q' hq') hu.le)
  obtain ⟨a', ha', ea⟩ := hinto a ha
  obtain ⟨b', hb', eb⟩ := hinto b hb
  obtain ⟨c', hc', ec⟩ := hinto c hc
  have harea : u^2 * A ≤ t^2 * M^2 := calc
    u^2 * A = det (f a) (f b) (f c)^2 := (similarity_area hf ha hb hc).symm
    _ = t^2 * det a' b' c'^2 := by rw [← ea, ← eb, ← ec, stretch_det]; ring
    _ ≤ t^2 * M^2 :=
      mul_le_mul_of_nonneg_left
        (det_bound hM.le (hBound a' ha' b' hb') (hBound a' ha' c' hc')) (sq_nonneg t)
  have hsq : t^4 * d^2 ≤ u^2 * M^2 := calc
    _ = (t^2 * d) * (t^2 * d) := by ring
    _ ≤ (u * M) * (u * M) :=
      mul_le_mul hdist hdist (mul_nonneg (sq_nonneg t) hd.le) (mul_nonneg hu.le hM.le)
    _ = _ := by ring
  have hprod : (t^2 * K) * t^2 ≤ M^4 * t^2 := calc
    _ = (t^4 * d^2) * A := by dsimp [K]; ring
    _ ≤ (u^2 * M^2) * A := mul_le_mul_of_nonneg_right hsq hA.le
    _ = (u^2 * A) * M^2 := by ring
    _ ≤ (t^2 * M^2) * M^2 := mul_le_mul_of_nonneg_right harea (sq_nonneg M)
    _ = _ := by ring
  exact (not_lt_of_ge hprod) (mul_lt_mul_of_pos_right hlarge (sq_pos_of_ne_zero ht0.ne'))

theorem not_all_affine_images {S : Set Point} (hB : DistanceBounded S) (hT : HasTriangle S) :
    ¬ AllAffineImages S := by
  intro hall
  obtain ⟨t, ht, hn⟩ := stretch_obstruction hB hT
  have htn : t ≠ 0 := ne_of_gt (by linarith)
  have h := hall t 0 0 1 0 0 (by simpa using htn)
  have he : affine t 0 0 1 0 0 = stretch t := by
    funext x
    simp [affine, stretch]
  rw [he] at h
  exact hn h

#print axioms stretch_obstruction
#print axioms not_all_affine_images

end AffineStretch

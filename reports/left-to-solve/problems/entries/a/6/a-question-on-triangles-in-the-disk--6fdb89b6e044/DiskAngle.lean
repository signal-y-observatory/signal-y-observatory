import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Set Filter
open scoped Topology
noncomputable section

namespace DiskAngle



theorem coordCauchyUpper
    (x y X Y r R : ℝ) (hr : 0 ≤ r) (hR : 0 ≤ R)
    (hr2 : r ^ 2 = x ^ 2 + y ^ 2) (hR2 : R ^ 2 = X ^ 2 + Y ^ 2) :
    x * X + y * Y ≤ r * R := by
  have hsq : (x * X + y * Y) ^ 2 + (x * Y - y * X) ^ 2 = (r * R) ^ 2 := by
    calc
      _ = (x ^ 2 + y ^ 2) * (X ^ 2 + Y ^ 2) := by ring
      _ = (r * R) ^ 2 := by rw [← hr2, ← hR2]; ring
  by_contra h
  have hp : 0 ≤ r * R := mul_nonneg hr hR
  have hlt : r * R < x * X + y * Y := lt_of_not_ge h
  have hprod := mul_pos (sub_pos.mpr hlt) (show 0 < x * X + y * Y + r * R by linarith)
  nlinarith [sq_nonneg (x * Y - y * X)]

/-- Monotonicity of the numerator `r ⟪z,v⟫` along the affine segment. -/
theorem radiusDotStep
    (x y vx vy d r R : ℝ) (hd : 0 < d) (hr : 0 ≤ r) (hR : 0 ≤ R)
    (hr2 : r ^ 2 = x ^ 2 + y ^ 2)
    (hR2 : R ^ 2 = (x + d * vx) ^ 2 + (y + d * vy) ^ 2) :
    r * (x * vx + y * vy) ≤ R * ((x + d * vx) * vx + (y + d * vy) * vy) := by
  let X := x + d * vx
  let Y := y + d * vy
  change R ^ 2 = X ^ 2 + Y ^ 2 at hR2
  change r * (x * vx + y * vy) ≤ R * (X * vx + Y * vy)
  have hx : d * vx = X - x := by dsimp [X]; ring
  have hy : d * vy = Y - y := by dsimp [Y]; ring
  have hCS := coordCauchyUpper x y X Y r R hr hR hr2 hR2
  have hg : 0 ≤ (r + R) * (r - R) ^ 2 + (r + R) * (r * R - (x * X + y * Y)) :=
    add_nonneg (mul_nonneg (add_nonneg hr hR) (sq_nonneg _))
      (mul_nonneg (add_nonneg hr hR) (sub_nonneg.mpr hCS))
  have hresult : 0 ≤ d * (R * (X * vx + Y * vy) - r * (x * vx + y * vy)) := by
    calc
      0 ≤ (r + R) * (r - R) ^ 2 + (r + R) * (r * R - (x * X + y * Y)) := hg
      _ = R * (X * (X - x) + Y * (Y - y)) - r * (x * (X - x) + y * (Y - y)) := by
        calc
          _ = R * R ^ 2 + r * r ^ 2 - (r + R) * (x * X + y * Y) := by ring
          _ = _ := by rw [hR2, hr2]; ring
      _ = d * (R * (X * vx + Y * vy) - r * (x * vx + y * vy)) := by
        rw [← hx, ← hy]
        ring
  by_contra h
  exact (not_lt_of_ge hresult) (mul_neg_of_pos_of_neg hd (sub_neg.mpr (lt_of_not_ge h)))


/-- A derivative whose sign is controlled by a nondecreasing numerator
cannot pass from positive to negative along the interval. -/
theorem le_max_of_scaled_deriv {f d p : ℝ → ℝ} {t : ℝ}
    (ht : t ∈ Icc (0:ℝ) 1)
    (hf : ContinuousOn f (Icc (0:ℝ) 1))
    (hd : ∀ u ∈ Ioo (0:ℝ) 1, HasDerivAt f (d u) u)
    (hp : ∀ u ∈ Ioo (0:ℝ) 1, 0 < p u)
    (hm : MonotoneOn (fun u => p u * d u) (Ioo (0:ℝ) 1)) :
    f t ≤ max (f 0) (f 1) := by
  by_contra! h
  have ha : f 0 < f t := (le_max_left _ _).trans_lt h
  have hb : f 1 < f t := (le_max_right _ _).trans_lt h
  have h0 : 0 < t := lt_of_le_of_ne ht.1 (by intro he; rw [← he] at ha; exact (lt_irrefl _ ha))
  have h1 : t < 1 := lt_of_le_of_ne ht.2 (by intro he; rw [he] at hb; exact (lt_irrefl _ hb))
  obtain ⟨u, hu, hdu⟩ := exists_hasDerivAt_eq_slope f d h0
    (hf.mono (fun _ hx => ⟨hx.1, hx.2.trans ht.2⟩))
    (fun x hx => hd x ⟨hx.1, hx.2.trans h1⟩)
  obtain ⟨v, hv, hdv⟩ := exists_hasDerivAt_eq_slope f d h1
    (hf.mono (fun _ hx => ⟨ht.1.trans hx.1, hx.2⟩))
    (fun x hx => hd x ⟨h0.trans hx.1, hx.2⟩)
  have hu' : u ∈ Ioo (0:ℝ) 1 := ⟨hu.1, hu.2.trans h1⟩
  have hv' : v ∈ Ioo (0:ℝ) 1 := ⟨h0.trans hv.1, hv.2⟩
  have pu : 0 < d u := by rw [hdu]; exact div_pos (sub_pos.mpr ha) (sub_pos.mpr h0)
  have nv : d v < 0 := by rw [hdv]; exact div_neg_of_neg_of_pos (sub_neg.mpr hb) (sub_pos.mpr h1)
  exact (not_lt_of_ge (hm hu' hv' (hu.2.trans hv.1).le))
    ((mul_neg_of_pos_of_neg (hp v hv') nv).trans (mul_pos (hp u hu') pu))

def X (a v : ℂ) (t : ℝ) : ℝ := a.re + t * v.re
def Y (a v : ℂ) (t : ℝ) : ℝ := a.im + t * v.im
def path (a v : ℂ) (t : ℝ) : ℂ := a + t • v

lemma path_re (a v : ℂ) (t : ℝ) : (path a v t).re = X a v t := by simp [path, X]
lemma path_im (a v : ℂ) (t : ℝ) : (path a v t).im = Y a v t := by simp [path, Y]

lemma norm_path (a v : ℂ) (t : ℝ) :
    ‖path a v t‖ = √ (X a v t ^ 2 + Y a v t ^ 2) := by
  rw [Complex.norm_def, Complex.normSq_apply, path_re, path_im]
  congr 1
  ring

lemma arg_path {a v : ℂ} {t : ℝ} (hx : 0 < X a v t) :
    (path a v t).arg = Real.arctan (Y a v t / X a v t) := by
  have h : |(path a v t).arg| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (by simpa only [path_re] using hx))
  rw [← path_re, ← path_im, ← Complex.tan_arg]
  exact (Real.arctan_tan ((abs_lt.mp h).1) ((abs_lt.mp h).2)).symm

def score (k c : ℝ) (z : ℂ) : ℝ := k * ‖z‖ + c * z.arg

theorem score_hasDeriv {a v : ℂ} {t : ℝ} (k c : ℝ) (hx : 0 < X a v t) :
    HasDerivAt (fun u => score k c (path a v u))
      (k * (X a v t * v.re + Y a v t * v.im) / ‖path a v t‖ +
        c * (a.re * v.im - a.im * v.re) / ‖path a v t‖ ^ 2) t := by
  have dx : HasDerivAt (X a v) v.re t := by
    change HasDerivAt (fun u : ℝ => a.re + u * v.re) v.re t
    simpa only [id_eq, one_mul] using (((hasDerivAt_id t).mul_const v.re).const_add a.re)
  have dy : HasDerivAt (Y a v) v.im t := by
    change HasDerivAt (fun u : ℝ => a.im + u * v.im) v.im t
    simpa only [id_eq, one_mul] using (((hasDerivAt_id t).mul_const v.im).const_add a.im)
  have hq : 0 < X a v t ^ 2 + Y a v t ^ 2 := by positivity
  have hr : (‖path a v t‖ : ℝ) ^ 2 = X a v t ^ 2 + Y a v t ^ 2 := by
    rw [norm_path, Real.sq_sqrt hq.le]
  have hn : 0 < ‖path a v t‖ := by rw [norm_path]; exact Real.sqrt_pos.2 hq
  have hd := ((dx.pow 2).add (dy.pow 2)).sqrt (ne_of_gt hq)
  have dnorm : HasDerivAt (fun u => ‖path a v u‖)
      ((X a v t * v.re + Y a v t * v.im) / ‖path a v t‖) t := by
    simp_rw [norm_path]
    have he :
        (2 : ℝ) * X a v t ^ (2-1 : ℕ) * v.re + 2 * Y a v t ^ (2-1 : ℕ) * v.im =
          2 * (X a v t * v.re + Y a v t * v.im) := by norm_num; ring
    have hd' : HasDerivAt (fun u => √(X a v u ^ 2 + Y a v u ^ 2))
        ((2 * (X a v t * v.re + Y a v t * v.im)) /
          (2 * √(X a v t ^ 2 + Y a v t ^ 2))) t := by
      simpa only [Pi.add_apply, Pi.pow_apply, Nat.cast_ofNat, he] using hd
    have hv : (2 * (X a v t * v.re + Y a v t * v.im)) /
          (2 * √(X a v t ^ 2 + Y a v t ^ 2)) =
          (X a v t * v.re + Y a v t * v.im) / √(X a v t ^ 2 + Y a v t ^ 2) := by
      field_simp
    rwa [hv] at hd'
  have hrat := dy.div dx hx.ne'
  have hdarg := (Real.hasDerivAt_arctan _).comp t hrat
  have da : HasDerivAt (fun u => (path a v u).arg)
      ((a.re * v.im - a.im * v.re) / ‖path a v t‖ ^ 2) t := by
    have he : (fun u => (path a v u).arg) =ᶠ[𝓝 t]
          (fun u => Real.arctan (Y a v u / X a v u)) := by
      filter_upwards [dx.continuousAt (lt_mem_nhds hx)] with u hu
      exact arg_path hu
    have hv :
        1 / (1 + (Y a v t / X a v t) ^ 2) *
          ((v.im * X a v t - Y a v t * v.re) / X a v t ^ 2) =
        (a.re * v.im - a.im * v.re) / ‖path a v t‖ ^ 2 := by
      rw [hr]
      have hh : 0 < 1 + (Y a v t / X a v t) ^ 2 := by positivity
      field_simp [hx.ne', hq.ne', hh.ne']
      dsimp [X, Y]
      ring
    change HasDerivAt (fun u => Real.arctan (Y a v u / X a v u))
      (1 / (1 + (Y a v t / X a v t) ^ 2) *
          ((v.im * X a v t - Y a v t * v.re) / X a v t ^ 2)) t at hdarg
    rw [hv] at hdarg
    exact hdarg.congr_of_eventuallyEq he
  have he : k * ((X a v t * v.re + Y a v t * v.im) / ‖path a v t‖) +
        c * ((a.re * v.im - a.im * v.re) / ‖path a v t‖ ^ 2) =
      k * (X a v t * v.re + Y a v t * v.im) / ‖path a v t‖ +
        c * (a.re * v.im - a.im * v.re) / ‖path a v t‖ ^ 2 := by ring
  have h := (dnorm.const_mul k).add (da.const_mul c)
  rw [he] at h
  exact h

def mix (a b : ℂ) (t : ℝ) : ℂ := (1-t) • a + t • b

lemma path_sub_eq_mix (a b : ℂ) (t : ℝ) :
    path a (b-a) t = mix a b t := by simp [path, mix, smul_sub, sub_smul]; abel

lemma mix_re (a b : ℂ) (t : ℝ) : (mix a b t).re = (1-t)*a.re + t*b.re := by
  simp [mix]

lemma score_continuousAt (k c : ℝ) {z : ℂ} (hx : 0 ≤ z.re) (hz : z ≠ 0) :
    ContinuousAt (score k c) z := by
  refine (continuousAt_const.mul continuous_norm.continuousAt).add
    (continuousAt_const.mul (Complex.continuousAt_arg ?_))
  rw [Complex.mem_slitPlane_iff]
  by_contra! h
  apply hz
  exact Complex.ext (le_antisymm h.1 hx) h.2

theorem score_mix_pos {k : ℝ} (hk : 0 ≤ k) (c : ℝ) {a b : ℂ}
    (ha : 0 < a.re) (hb : 0 < b.re) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    score k c (mix a b t) ≤ max (score k c a) (score k c b) := by
  let v := b-a
  have hX (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) : 0 < X a v u := by
    rw [← path_re, path_sub_eq_mix, mix_re]
    rcases eq_or_lt_of_le hu.1 with rfl | hu0
    · simpa using ha
    exact add_pos_of_nonneg_of_pos
      (mul_nonneg (sub_nonneg.mpr hu.2) ha.le) (mul_pos hu0 hb)
  have hd (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) := score_hasDeriv k c (hX u hu)
  have hn (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) : 0 < ‖path a v u‖ := by
    rw [norm_path]
    have := hX u hu
    exact Real.sqrt_pos.2 (by positivity)
  have hrsq (u : ℝ) : (‖path a v u‖ : ℝ)^2 = X a v u ^ 2 + Y a v u ^ 2 := by
    rw [norm_path, Real.sq_sqrt (by positivity)]
  have hm : MonotoneOn (fun u => ‖path a v u‖ * (X a v u * v.re + Y a v u * v.im)) (Ioo 0 1) := by
    intro u hu w hw huw
    rcases eq_or_lt_of_le huw with rfl | huw'
    · rfl
    have ex : X a v u + (w-u)*v.re = X a v w := by unfold X; ring
    have ey : Y a v u + (w-u)*v.im = Y a v w := by unfold Y; ring
    have hstep := radiusDotStep (X a v u) (Y a v u) v.re v.im (w-u)
      ‖path a v u‖ ‖path a v w‖ (sub_pos.mpr huw') (norm_nonneg _) (norm_nonneg _)
      (hrsq u) (by rw [ex, ey]; exact hrsq w)
    simpa only [ex, ey] using hstep
  have result := le_max_of_scaled_deriv ht
    (fun u hu => (hd u hu).continuousAt.continuousWithinAt)
    (fun u hu => hd u (Ioo_subset_Icc_self hu))
    (fun u hu => sq_pos_of_pos (hn u (Ioo_subset_Icc_self hu))) (by
      intro u hu w hw huw
      dsimp
      have hs (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) :
          ‖path a v x‖ ^ 2 * (k * (X a v x * v.re + Y a v x * v.im) / ‖path a v x‖ +
            c * (a.re * v.im - a.im * v.re) / ‖path a v x‖ ^ 2) =
          k * (‖path a v x‖ * (X a v x * v.re + Y a v x * v.im)) +
            c * (a.re * v.im - a.im * v.re) := by
        field_simp [(hn x (Ioo_subset_Icc_self hx)).ne']
      rw [hs u hu, hs w hw]
      exact add_le_add_left (mul_le_mul_of_nonneg_left (hm hu hw huw) hk) _)
  simpa [path_sub_eq_mix, v, mix] using result

lemma score_zero (k c : ℝ) : score k c 0 = 0 := by simp [score, Complex.arg_zero]

lemma score_smul_le {k : ℝ} (hk : 0 ≤ k) (c : ℝ) (z : ℂ)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    score k c (t • z) ≤ max 0 (score k c z) := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · simp [score_zero]
  have hag : (t • z).arg = z.arg := by
    rw [Complex.real_smul]
    exact Complex.arg_real_mul z ht0
  rw [score, hag, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
  refine le_trans ?_ (le_max_right _ _)
  unfold score
  exact add_le_add_left
    (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg z) ht.2) hk) _

theorem score_mix {k : ℝ} (hk : 0 ≤ k) (c : ℝ) {a b : ℂ}
    (ha : 0 ≤ a.re) (hb : 0 ≤ b.re) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    score k c (mix a b t) ≤ max (score k c a) (score k c b) := by
  by_cases ha0 : a = 0
  · simpa [ha0, mix, score_zero] using score_smul_le hk c b ht
  by_cases hb0 : b = 0
  · simpa [hb0, mix, score_zero, max_comm] using score_smul_le hk c a
      (show 1-t ∈ Icc (0:ℝ) 1 by exact ⟨by linarith [ht.2], by linarith [ht.1]⟩)
  let z := mix a b t
  have hz : 0 ≤ z.re := by rw [mix_re]; exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) ha) (mul_nonneg ht.1 hb)
  by_cases hz0 : z = 0
  · rw [show mix a b t = 0 from hz0, score_zero]
    have hre : a.im * (1-t) + b.im * t = 0 := by
      have hh := congrArg Complex.im hz0
      simp [z, mix] at hh
      linarith
    have hsgn : 0 ≤ c * a.im ∨ 0 ≤ c * b.im := by
      by_contra! hn
      have hsum : (1-t)*(c*a.im) + t*(c*b.im) = 0 := by linear_combination c * hre
      rcases eq_or_lt_of_le ht.1 with rfl | hp
      · simp only [sub_zero, one_mul, zero_mul, add_zero] at hsum
        linarith [hn.1]
      nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht.2) hn.1.le, mul_neg_of_pos_of_neg hp hn.2]
    have H (w : ℂ) (hw : 0 ≤ w.re) (hh : 0 ≤ c*w.im) : 0 ≤ score k c w := by
      unfold score
      apply add_nonneg (mul_nonneg hk (norm_nonneg _))
      rw [Complex.arg_of_re_nonneg hw]
      rcases le_or_gt 0 c with hc | hc
      · by_cases hh' : 0 ≤ w.im
        · exact mul_nonneg hc (Real.arcsin_nonneg.mpr (div_nonneg hh' (norm_nonneg _)))
        · have ce : c = 0 := by
            rcases hc.eq_or_lt with hc | hc
            · exact hc.symm
            · exact False.elim ((not_lt_of_ge hh) (mul_neg_of_pos_of_neg hc (lt_of_not_ge hh')))
          simp [ce]
      · have hi : w.im ≤ 0 := by
          by_contra! hi
          exact (not_lt_of_ge hh) (mul_neg_of_neg_of_pos hc hi)
        exact mul_nonneg_of_nonpos_of_nonpos hc.le (Real.arcsin_nonpos.mpr (div_nonpos_of_nonpos_of_nonneg hi (norm_nonneg _)))
    exact hsgn.elim (fun h => (H a ha h).trans (le_max_left _ _))
      (fun h => (H b hb h).trans (le_max_right _ _))
  let shift (w : ℂ) (e : ℝ) := w + (e : ℂ)
  have hs (w : ℂ) : ContinuousAt (shift w) 0 :=
    (continuous_const.add Complex.continuous_ofReal).continuousAt
  have H (w : ℂ) (hw : 0 ≤ w.re) (h0 : w ≠ 0) :
      Tendsto (fun e => score k c (shift w e)) (𝓝[>] (0:ℝ)) (𝓝 (score k c w)) := by
    have h : shift w 0 = w := by simp [shift]
    have hh := ((score_continuousAt k c hw h0).comp_of_eq (hs w) h).continuousWithinAt
      (s := Ioi (0 : ℝ))
    change Tendsto (score k c ∘ shift w) (𝓝[>] (0:ℝ)) (𝓝 (score k c w))
    change Tendsto (score k c ∘ shift w) (𝓝[>] (0:ℝ)) (𝓝 ((score k c ∘ shift w) 0)) at hh
    have he : (score k c ∘ shift w) 0 = score k c w := congrArg (score k c) h
    rw [he] at hh
    exact hh
  apply le_of_tendsto_of_tendsto (H z hz hz0) ((H a ha ha0).max (H b hb hb0))
  filter_upwards [self_mem_nhdsWithin] with e (he : 0 < e)
  have hm : mix (shift a e) (shift b e) t = shift z e := by
    apply Complex.ext
    all_goals simp [shift, z, mix]
    ring
  rw [← hm]
  exact score_mix_pos hk c (by simp [shift]; linarith) (by simp [shift]; linarith) ht

def angularRegion (k : ℝ) : Set ℂ :=
  {z | 0 ≤ z.re ∧ ‖z‖ * k + |z.arg| ≤ k}

theorem angularRegion_convex {k : ℝ} (hk : 0 ≤ k) : Convex ℝ (angularRegion k) := by
  intro a ha b hb s t hs ht hst
  have ht1 : t ≤ 1 := by linarith
  have he : s = 1-t := by linarith
  subst s
  show mix a b t ∈ angularRegion k
  have side (w : ℂ) (hw : w ∈ angularRegion k) :
      score k 1 w ≤ k ∧ score k (-1) w ≤ k := by
    obtain ⟨_, h⟩ := hw
    constructor <;> unfold score
    · linarith [le_abs_self w.arg]
    · linarith [neg_le_abs w.arg]
  have hpos := (score_mix hk 1 ha.1 hb.1 ⟨ht, ht1⟩).trans
    (max_le (side _ ha).1 (side _ hb).1)
  have hneg := (score_mix hk (-1) ha.1 hb.1 ⟨ht, ht1⟩).trans
    (max_le (side _ ha).2 (side _ hb).2)
  refine ⟨?_, ?_⟩
  · rw [mix_re]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht1) ha.1) (mul_nonneg ht hb.1)
  · simp only [score] at hpos hneg
    rcases le_or_gt 0 (mix a b t).arg with h | h
    · rw [abs_of_nonneg h]; linarith
    · rw [abs_of_neg h]; linarith

/-- The open unit disk together with the one boundary anchor is convex. -/
theorem open_disk_with_anchor_convex :
    Convex ℝ {z : ℂ | ‖z‖ < 1 ∨ z = 1} := by
  intro a ha b hb s t hs ht hst
  change ‖a‖ < 1 ∨ a = 1 at ha
  change ‖b‖ < 1 ∨ b = 1 at hb
  change ‖s • a + t • b‖ < 1 ∨ s • a + t • b = 1
  rcases eq_or_lt_of_le hs with rfl | hs'
  · have : t = 1 := by linarith
    simpa [this] using hb
  rcases eq_or_lt_of_le ht with rfl | ht'
  · have : s = 1 := by linarith
    simpa [this] using ha
  have eb (c : ℂ) (hc : ‖c‖ < 1 ∨ c = 1) : ‖c‖ ≤ 1 :=
    hc.elim le_of_lt (by rintro rfl; simp)
  have hnorm : ‖s • a + t • b‖ ≤ s * ‖a‖ + t * ‖b‖ := by
    simpa [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs, abs_of_nonneg ht] using
      norm_add_le (s • a) (t • b)
  rcases ha with ha | rfl
  · left
    calc
      _ ≤ s * ‖a‖ + t * ‖b‖ := hnorm
      _ < s * 1 + t * 1 :=
        add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left ha hs') (mul_le_mul_of_nonneg_left (eb b hb) ht)
      _ = 1 := by simpa using hst
  rcases hb with hb | rfl
  · left
    calc
      _ ≤ s * ‖(1:ℂ)‖ + t * ‖b‖ := hnorm
      _ < s * 1 + t * 1 :=
        add_lt_add_of_le_of_lt (by simp) (mul_lt_mul_of_pos_left hb ht')
      _ = 1 := by simpa using hst
  · right
    rw [← add_smul, hst, one_smul]

/-- The angle version of MathOverflow 344268, with the principal argument
and excluding the boundary point where the claimed quotient is undefined.
No non-collinearity assumption is needed. -/
theorem triangle_angle_ratio (a b z : ℂ)
    (ha : 0 ≤ a.re) (hb : 0 ≤ b.re) (hra : ‖a‖ < 1) (hrb : ‖b‖ < 1)
    (hz : z ∈ convexHull ℝ ({a,b,1} : Set ℂ)) (hnz : z ≠ 1) :
    |z.arg| / (1-‖z‖) ≤ max (|a.arg| / (1-‖a‖)) (|b.arg| / (1-‖b‖)) := by
  have hp : ({a,b,1} : Set ℂ) ⊆ {w : ℂ | ‖w‖ < 1 ∨ w = 1} := by
    intro w hw
    simp only [mem_insert_iff, mem_singleton_iff] at hw
    rcases hw with rfl | rfl | rfl
    · exact Or.inl hra
    · exact Or.inl hrb
    · exact Or.inr rfl
  have hp' : ‖z‖ < 1 ∨ z = 1 := convexHull_min hp open_disk_with_anchor_convex hz
  have hrz : ‖z‖ < 1 := hp'.resolve_right hnz
  let k := max (|a.arg| / (1-‖a‖)) (|b.arg| / (1-‖b‖))
  change _ ≤ k
  have hk : 0 ≤ k := (div_nonneg (abs_nonneg _) (sub_nonneg.mpr hra.le)).trans (le_max_left _ _)
  have entered (w : ℂ) (hw : 0 ≤ w.re) (hrw : ‖w‖ < 1)
      (h : |w.arg| / (1-‖w‖) ≤ k) : w ∈ angularRegion k := by
    have h' := (div_le_iff₀ (sub_pos.mpr hrw)).mp h
    exact ⟨hw, by linarith⟩
  have hc : ({a,b,1} : Set ℂ) ⊆ angularRegion k := by
    intro w hw
    simp only [mem_insert_iff, mem_singleton_iff] at hw
    rcases hw with rfl | rfl | rfl
    · exact entered _ ha hra (le_max_left _ _)
    · exact entered _ hb hrb (le_max_right _ _)
    · simp [angularRegion, Complex.arg_one]
  have h := convexHull_min hc (angularRegion_convex hk) hz
  exact (div_le_iff₀ (sub_pos.mpr hrz)).mpr (by have := h.2; linarith)

#print axioms triangle_angle_ratio
end DiskAngle

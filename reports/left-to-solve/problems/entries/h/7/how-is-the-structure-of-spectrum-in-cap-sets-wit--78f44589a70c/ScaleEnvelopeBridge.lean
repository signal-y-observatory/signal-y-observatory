import PaperScaleMargins
import Mathlib.Tactic.Ring

/-! Derive every numerical margin in the scale audit from the explicit
source envelopes. Structural spectrum and no-increment data are not proved here. -/

namespace ScaleEnvelopeBridge

noncomputable def p (u : ℝ) (n : ℤ) : ℝ := u ^ n

private theorem pp {u : ℝ} (hu : 0 < u) (a b : ℤ) :
    p u a * p u b = p u (a + b) :=
  (zpow_add₀ hu.ne' _ _).symm

private theorem mono {u : ℝ} (hu : 1 ≤ u) {a b : ℤ} (hab : a ≤ b) :
    p u a ≤ p u b :=
  zpow_le_zpow_right₀ hu hab

private theorem pos {u : ℝ} (hu : 0 < u) (n : ℤ) : 0 < p u n :=
  zpow_pos hu _

private theorem psq {u : ℝ} (hu : 0 < u) (n : ℤ) :
    p u n ^ 2 = p u (n + n) := by rw [pow_two, pp hu]

set_option maxHeartbeats 1800000 in
theorem margins_from_envelopes {u ρ h L P m s d M : ℝ}
    (hu : 200 ≤ u) (hρlo : p u (-289) ≤ ρ) (hρhi : ρ ≤ p u (-287))
    (hh : 0 ≤ h) (hhu : h ≤ u) (hL : 0 ≤ L) (hLu : L ≤ u)
    (hP : p u 575 ≤ P) (hm : p u 287 ≤ m) (hs : ρ * p u (-289) ≤ s)
    (hdlo : p u 192 / 2 ≤ d) (hdhi : d ≤ p u 192) (hM : p u 768 ≤ M) :
    let τ := 20 * p u (-288)
    let b := p u (-280)
    let ε := h * τ
    let hi := ρ * (1 + ε)
    let δ := (ε / (ε + b)) * (ρ * (1 - b))
    let γ := (h + 1) * τ + b
    let ζ := (h + d) * τ + b
    let C := hi * (ρ * ζ)
    let q := ρ * p u (-100)
    let η := p u (-4)
    (0 < b ∧ b ≤ 1 / 2) ∧
    (h + d ≤ p u 288 / 2 ∧ h + 1 ≤ p u 288 / 2) ∧
    hi ≤ 1 / 2 ∧
    δ / (m * s ^ 2) + h * L + (h + 1) * L * (d + 1 + (d + d + h) * L * p u 336) ≤ P ∧
    q * hi < C ∧ q * hi + η * (C - q * hi) ≤ d * m * s ^ 2 ∧
    p u (-432) ≤ η * q ∧
    4 * ρ * γ ^ 2 ≤ p u (-816) ∧
    4 * hi * ζ ≤ M * p u (-960) := by
  have hu₁ : 1 ≤ u := by linarith
  have hu₀ : 0 < u := by linarith
  have pn (n : ℤ) := (pos hu₀ n).le
  have hρ := lt_of_lt_of_le (pos hu₀ (-289)) hρlo
  have hu_eq : p u 1 = u := by simp [p]
  have one_eq : p u 0 = 1 := by simp [p]
  have e1 : 1 ≤ p u 192 := by rw [← one_eq]; exact mono hu₁ (by norm_num)
  have eh : h ≤ p u 192 := calc
    h ≤ u := hhu
    _ = p u 1 := hu_eq.symm
    _ ≤ _ := mono hu₁ (by norm_num)
  have es : 0 < s := lt_of_lt_of_le (mul_pos hρ (pos hu₀ _)) hs
  have em : 0 < m := (pos hu₀ 287).trans_le hm
  have ed : 0 ≤ d := (div_nonneg (pn 192) (by norm_num)).trans hdlo
  let τ := 20 * p u (-288)
  let b := p u (-280)
  let ε := h * τ
  let hi := ρ * (1 + ε)
  let δ := (ε / (ε + b)) * (ρ * (1 - b))
  let γ := (h + 1) * τ + b
  let ζ := (h + d) * τ + b
  let C := hi * (ρ * ζ)
  let q := ρ * p u (-100)
  let η := p u (-4)
  obtain ⟨hroom, hhalf, hcodim, hE, hstrict, hprod, hpoint, hdiag⟩ :=
    PaperScaleMargins.finite_margins hu
  change 20 * p u 573 + p u 2 + 10 * p u 531 ≤ p u 575 at hroom
  change 4 * p u (-287) ≤ 1 at hhalf
  change 4 * p u 192 ≤ p u 288 at hcodim
  change 168 * p u (-100) ≤ p u (-99) at hE
  change 2 * p u (-100) < 10 * p u (-96) at hstrict
  change p u (-432) ≤ p u (-393) at hprod
  change 6724 * p u (-847) ≤ p u (-816) at hpoint
  change 328 * p u (-1151) ≤ p u (-960) at hdiag
  have hτ : 0 ≤ τ := mul_nonneg (by norm_num) (pn _)
  have hb : 0 < b := pos hu₀ _
  have hbhalf : b ≤ 1 / 2 := by
    have hb' : 2 * b ≤ 1 := calc
      _ ≤ u * p u (-280) := mul_le_mul_of_nonneg_right (by linarith) (pn _)
      _ = p u (-279) := by nth_rw 1 [← hu_eq]; rw [pp hu₀]; norm_num
      _ ≤ 1 := by rw [← one_eq]; exact mono hu₁ (by norm_num)
    linarith only [hb']
  have hε : 0 ≤ ε := mul_nonneg hh hτ
  have hεcap : ε ≤ 20 * p u (-287) := calc
    ε ≤ u * τ := mul_le_mul_of_nonneg_right hhu hτ
    _ = _ := by
      change u * (20 * p u (-288)) = _
      nth_rw 1 [← hu_eq]
      rw [show p u 1 * (20 * p u (-288)) = 20 * (p u 1 * p u (-288)) by ring,
        pp hu₀]
      norm_num
  have hεone : ε ≤ 1 := calc
    _ ≤ 20 * p u (-287) := hεcap
    _ ≤ u * p u (-287) := mul_le_mul_of_nonneg_right (by linarith) (pn _)
    _ = p u (-286) := by nth_rw 1 [← hu_eq]; rw [pp hu₀]; norm_num
    _ ≤ 1 := by rw [← one_eq]; exact mono hu₁ (by norm_num)
  have hhi₀ : ρ ≤ hi := by dsimp [hi]; nlinarith only [mul_nonneg hρ.le hε]
  have hhin : 0 ≤ hi := hρ.le.trans hhi₀
  have hhi : hi ≤ 2 * ρ := by dsimp [hi]; nlinarith only [mul_le_mul_of_nonneg_left hεone hρ.le]
  have hhiHalf : hi ≤ 1 / 2 := by linarith only [hhi, hρhi, hhalf]
  have hfrac : ε / (ε + b) ≤ 20 * p u (-7) := by
    apply (div_le_iff₀ (add_pos_of_nonneg_of_pos hε hb)).2
    calc
      _ ≤ 20 * p u (-287) := hεcap
      _ = (20 * p u (-7)) * b := by
        change _ = (20 * p u (-7)) * p u (-280)
        rw [mul_assoc, pp hu₀]
        norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hε)
        (mul_nonneg (by norm_num) (pn _))
  have hδ : δ ≤ 20 * (ρ * p u (-7)) := by
    have hr : ρ * (1 - b) ≤ ρ := by nlinarith only [mul_nonneg hρ.le hb.le]
    calc
      δ ≤ (20 * p u (-7)) * ρ :=
        mul_le_mul hfrac hr (mul_nonneg hρ.le (by linarith only [hbhalf]))
          (mul_nonneg (by norm_num) (pn _))
      _ = _ := by ring
  have hss : ρ ^ 2 * p u (-578) ≤ s ^ 2 := by
    have hk := pow_le_pow_left₀ (mul_nonneg hρ.le (pn _)) hs 2
    rw [mul_pow, psq hu₀] at hk
    norm_num at hk
    exact hk
  have hms : ρ ^ 2 * p u (-291) ≤ m * s ^ 2 := calc
    _ = p u 287 * (ρ ^ 2 * p u (-578)) := by
      rw [show p u 287 * (ρ ^ 2 * p u (-578)) = ρ ^ 2 * (p u 287 * p u (-578)) by ring,
        pp hu₀]
      norm_num
    _ ≤ _ := mul_le_mul hm hss (mul_nonneg (sq_nonneg _) (pn _)) em.le
  have hcharge : δ / (m * s ^ 2) ≤ 20 * p u 573 := by
    apply (div_le_iff₀ (mul_pos em (pow_pos es _))).2
    calc
      δ ≤ 20 * (ρ * p u (-7)) := hδ
      _ = 20 * (ρ * (p u (-289) * p u 282)) := by rw [pp hu₀]; norm_num
      _ ≤ 20 * (ρ * (ρ * p u 282)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hρlo (pn _)) hρ.le)
          (by norm_num)
      _ = (20 * p u 573) * (ρ ^ 2 * p u (-291)) := by
        rw [show (20 * p u 573) * (ρ ^ 2 * p u (-291)) =
          20 * (ρ ^ 2 * (p u 573 * p u (-291))) by ring, pp hu₀]
        norm_num
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hms (mul_nonneg (by norm_num) (pn _))
  have eh1 : h + 1 ≤ 2 * p u 1 := by
    rw [hu_eq]
    linarith only [hhu, hu₁]
  have hzero : h * L ≤ p u 2 := calc
    _ ≤ p u 1 * p u 1 := mul_le_mul (by rwa [hu_eq]) (by rwa [hu_eq]) hL (pn _)
    _ = _ := by rw [pp hu₀]; norm_num
  have hB : (h + 1) * L ≤ 2 * p u 2 := calc
    _ ≤ (2 * p u 1) * p u 1 := mul_le_mul eh1 (by rwa [hu_eq]) hL (mul_nonneg (by norm_num) (pn _))
    _ = _ := by rw [mul_assoc, pp hu₀]; norm_num
  have hCn : (d + d + h) * L ≤ 3 * p u 193 := calc
    _ ≤ (3 * p u 192) * p u 1 :=
      mul_le_mul (by linarith only [hdhi, eh]) (by rwa [hu_eq]) hL (mul_nonneg (by norm_num) (pn _))
    _ = _ := by rw [mul_assoc, pp hu₀]; norm_num
  have hneed : (h + 1) * L * (d + 1 + (d + d + h) * L * p u 336) ≤
      10 * p u 531 := by
    have hc := mul_le_mul_of_nonneg_right hCn (pn 336)
    rw [show (3 * p u 193) * p u 336 = 3 * p u 529 by
      rw [mul_assoc, pp hu₀]
      norm_num] at hc
    have hinner : d + 1 + (d + d + h) * L * p u 336 ≤ 2 * p u 192 + 3 * p u 529 :=
      by linarith only [hdhi, e1, hc]
    calc
      _ ≤ (2 * p u 2) * (2 * p u 192 + 3 * p u 529) :=
        mul_le_mul hB hinner
          (add_nonneg (add_nonneg ed zero_le_one)
            (mul_nonneg (mul_nonneg (by linarith only [ed, hh]) hL) (pn _)))
          (mul_nonneg (by norm_num) (pn _))
      _ = 4 * p u 194 + 6 * p u 531 := by
        calc
          _ = 4 * (p u 2 * p u 192) + 6 * (p u 2 * p u 529) := by ring
          _ = _ := by rw [pp hu₀, pp hu₀]; norm_num
      _ ≤ _ := by linarith only [mono hu₁ (show (194 : ℤ) ≤ 531 by norm_num)]
  have hγ : γ ≤ 41 * p u (-280) := by
    have hk := mul_le_mul_of_nonneg_right eh1 hτ
    change _ ≤ (2 * p u 1) * (20 * p u (-288)) at hk
    rw [show (2 * p u 1) * (20 * p u (-288)) = 40 * (p u 1 * p u (-288)) by ring,
      pp hu₀] at hk
    norm_num at hk
    dsimp only [γ, b]
    linarith only [hk, mono hu₁ (show (-287 : ℤ) ≤ -280 by norm_num)]
  have hζlow : 10 * p u (-96) ≤ ζ := by
    have hx := mul_le_mul_of_nonneg_right hdlo hτ
    have he : p u 192 / 2 * τ = 10 * p u (-96) := by
      change p u 192 / 2 * (20 * p u (-288)) = _
      rw [show p u 192 / 2 * (20 * p u (-288)) = 10 * (p u 192 * p u (-288)) by ring, pp hu₀]
      norm_num
    rw [he] at hx
    have hn := mul_nonneg hh hτ
    dsimp only [ζ]
    rw [add_mul]
    linarith only [hx, hn, hb]
  have hζ : ζ ≤ 41 * p u (-96) := by
    have hx := mul_le_mul_of_nonneg_right (show h + d ≤ 2 * p u 192 by linarith only [eh, hdhi]) hτ
    change _ ≤ (2 * p u 192) * (20 * p u (-288)) at hx
    rw [show (2 * p u 192) * (20 * p u (-288)) = 40 * (p u 192 * p u (-288)) by ring,
      pp hu₀] at hx
    norm_num at hx
    dsimp only [ζ, b]
    linarith only [hx, mono hu₁ (show (-280 : ℤ) ≤ -96 by norm_num)]
  have hζn : 0 ≤ ζ := (mul_nonneg (by norm_num) (pn _)).trans hζlow
  have hγn : 0 ≤ γ := add_nonneg (mul_nonneg (by linarith only [hh]) hτ) hb.le
  have hClow : ρ ^ 2 * (10 * p u (-96)) ≤ C := by
    calc
      _ = ρ * (ρ * (10 * p u (-96))) := by ring
      _ ≤ _ := mul_le_mul hhi₀ (mul_le_mul_of_nonneg_left hζlow hρ.le)
        (mul_nonneg hρ.le (mul_nonneg (by norm_num) (pn _))) hhin
  have hCcap : C ≤ ρ ^ 2 * (82 * p u (-96)) := by
    calc
      _ ≤ (2 * ρ) * (ρ * (41 * p u (-96))) :=
        mul_le_mul hhi (mul_le_mul_of_nonneg_left hζ hρ.le)
          (mul_nonneg hρ.le hζn) (mul_nonneg (by norm_num) hρ.le)
      _ = _ := by ring
  have hqcap : q * hi ≤ ρ ^ 2 * (2 * p u (-100)) := by
    calc
      _ ≤ q * (2 * ρ) := mul_le_mul_of_nonneg_left hhi (mul_nonneg hρ.le (pn _))
      _ = _ := by dsimp only [q]; ring
  have hgap : q * hi < C := hqcap.trans_lt
    ((mul_lt_mul_of_pos_left hstrict (sq_pos_of_pos hρ)).trans_le hClow)
  have helow : ρ ^ 2 * p u (-99) / 2 ≤ d * m * s ^ 2 := by
    calc
      _ = (p u 192 / 2) * (ρ ^ 2 * p u (-291)) := by
        rw [show p u 192 / 2 * (ρ ^ 2 * p u (-291)) =
          ρ ^ 2 * (p u 192 * p u (-291)) / 2 by ring, pp hu₀]
        norm_num
      _ ≤ d * (m * s ^ 2) :=
        mul_le_mul hdlo hms (mul_nonneg (sq_nonneg _) (pn _)) ed
      _ = _ := by ring
  have heup : q * hi + η * (C - q * hi) ≤ ρ ^ 2 * (84 * p u (-100)) := by
    have hqn : 0 ≤ q * hi := mul_nonneg (mul_nonneg hρ.le (pn _)) hhin
    calc
      _ ≤ ρ ^ 2 * (2 * p u (-100)) + η * (ρ ^ 2 * (82 * p u (-96))) :=
        add_le_add hqcap (mul_le_mul_of_nonneg_left (by linarith only [hqn, hCcap]) (pn _))
      _ = _ := by
        change ρ ^ 2 * (2 * p u (-100)) + p u (-4) * (ρ ^ 2 * (82 * p u (-96))) = _
        rw [show p u (-4) * (ρ ^ 2 * (82 * p u (-96))) =
          ρ ^ 2 * (82 * (p u (-4) * p u (-96))) by ring, pp hu₀]
        norm_num
        ring
  have hecomp : ρ ^ 2 * (84 * p u (-100)) ≤ ρ ^ 2 * p u (-99) / 2 := by
    have hk := mul_le_mul_of_nonneg_left hE (sq_nonneg ρ)
    linarith only [hk]
  have hηq : p u (-432) ≤ η * q := calc
    _ ≤ p u (-393) := hprod
    _ = p u (-289) * (p u (-4) * p u (-100)) := by rw [pp hu₀, pp hu₀]; norm_num
    _ ≤ ρ * (p u (-4) * p u (-100)) :=
      mul_le_mul_of_nonneg_right hρlo (mul_nonneg (pn _) (pn _))
    _ = _ := by dsimp only [η, q]; ring
  have hupt : 4 * ρ * γ ^ 2 ≤ p u (-816) := calc
    _ ≤ (4 * p u (-287)) * (41 * p u (-280)) ^ 2 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hρhi (by norm_num))
        (pow_le_pow_left₀ hγn hγ 2) (sq_nonneg _) (mul_nonneg (by norm_num) (pn _))
    _ = 6724 * p u (-847) := by
      rw [mul_pow, psq hu₀]
      norm_num
      rw [show (4 * p u (-287)) * (1681 * p u (-560)) =
        6724 * (p u (-287) * p u (-560)) by ring, pp hu₀]
      norm_num
    _ ≤ _ := hpoint
  have hudiag : 4 * hi * ζ ≤ M * p u (-960) := by
    have hhi' : hi ≤ 2 * p u (-287) := by linarith only [hhi, hρhi]
    have hmarg := mul_le_mul_of_nonneg_right hdiag (pn 768)
    rw [mul_assoc, pp hu₀, pp hu₀] at hmarg
    norm_num at hmarg
    calc
      _ ≤ (4 * (2 * p u (-287))) * (41 * p u (-96)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hhi' (by norm_num)) hζ hζn (mul_nonneg (by norm_num) (mul_nonneg (by norm_num) (pn _)))
      _ = 328 * p u (-383) := by
        rw [show (4 * (2 * p u (-287))) * (41 * p u (-96)) =
          328 * (p u (-287) * p u (-96)) by ring, pp hu₀]
        norm_num
      _ ≤ p u (-192) := hmarg
      _ = p u 768 * p u (-960) := by rw [pp hu₀]; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_right hM (pn _)
  have hcod : h + d ≤ p u 288 / 2 ∧ h + 1 ≤ p u 288 / 2 := by
    constructor <;> linarith only [eh, hdhi, e1, hcodim]
  exact ⟨⟨hb, hbhalf⟩, hcod, hhiHalf,
    (add_le_add (add_le_add hcharge hzero) hneed).trans (hroom.trans hP),
    hgap, heup.trans (hecomp.trans helow), hηq, hupt, hudiag⟩

#print axioms margins_from_envelopes
end ScaleEnvelopeBridge

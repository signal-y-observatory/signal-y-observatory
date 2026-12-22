import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Absorb fixed constants and integer rounding in the cap-set source
envelopes. The weakened power bounds are hypotheses, not a proof of
the spectrum structure theorem. Put u = v² and N = v^576. -/

namespace SourceScaleRounding
noncomputable section

def sparsity (v C : ℝ) : ℕ := ⌈C * v⌉₊
def pieceHalf (v : ℝ) : ℕ := ⌈v ^ 574⌉₊
def drawSize (v : ℝ) : ℕ := ⌊v ^ 384⌋₊
def familySize (v : ℝ) : ℕ := ⌈v ^ 1536⌉₊

theorem rounded_sparsity {v C : ℝ} {n r : ℕ}
    (hn : (n : ℝ) ≤ (r : ℝ) * (C * v)) :
    n ≤ r * sparsity v C := by
  have h : (n : ℝ) ≤ (r : ℝ) * (sparsity v C : ℝ) :=
    hn.trans (mul_le_mul_of_nonneg_left (Nat.le_ceil _) (Nat.cast_nonneg r))
  exact_mod_cast h

private theorem squarePow (v : ℝ) (n : ℕ) : (v ^ 2) ^ n = v ^ (2 * n) := by
  rw [pow_mul]

/-- With N = v^576, E and F represent the paper's small powers
of N. This step only needs 0 < E,F ≤ v. -/
theorem normalize_source {v C E F ρ : ℝ} {h P k : ℕ}
    (hv : 1 ≤ v) (hC : 0 < C) (hE : 0 < E) (hEv : E ≤ v)
    (hF : 0 < F) (hFv : F ≤ v)
    (hρlo : 1 / (C * v ^ 576 * E) ≤ ρ) (hρhi : ρ ≤ C / v ^ 576)
    (hh : (h : ℝ) ≤ C * F)
    (hP : v ^ 1152 / (C * F) ≤ (P : ℝ)) (hk : v ^ 576 / (C * F) ≤ (k : ℝ)) :
    1 / (C * v ^ 577) ≤ ρ ∧ ρ ≤ C / v ^ 575 ∧ (h : ℝ) ≤ C * v ∧
    v ^ 1151 / C ≤ (P : ℝ) ∧ v ^ 575 / C ≤ (k : ℝ) := by
  have v₀ : 0 < v := by linarith
  have vp (n : ℕ) : 0 < v ^ n := pow_pos v₀ _
  have hden : C * v ^ 576 * E ≤ C * v ^ 577 := by
    rw [show v ^ 577 = v ^ 576 * v by exact pow_succ v 576, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left hEv (mul_pos hC (vp 576)).le
  have hρ1 := (one_div_le_one_div_of_le (mul_pos (mul_pos hC (vp 576)) hE) hden).trans hρlo
  have hρ2 : ρ ≤ C / v ^ 575 := hρhi.trans <| by
    apply div_le_div_of_nonneg_left hC.le (vp 575)
    exact pow_le_pow_right₀ hv (by norm_num)
  have move (n : ℕ) : v ^ n / C ≤ v ^ (n + 1) / (C * F) := by
    apply (div_le_div_iff₀ hC (mul_pos hC hF)).2
    rw [pow_succ]
    calc
      v ^ n * (C * F) = C * (v ^ n * F) := by ring
      _ ≤ C * (v ^ n * v) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hFv (vp n).le) hC.le
      _ = (v ^ n * v) * C := mul_comm _ _
  exact ⟨hρ1, hρ2, hh.trans (mul_le_mul_of_nonneg_left hFv hC.le),
    (move 1151).trans hP, (move 575).trans hk⟩

/-- A bound by density squared yields the needed density-relative
coefficient bound. The two original constants are charged once, as a product. -/
theorem magnitude_from_density {v C D c ρ β : ℝ}
    (hv : 0 < v) (hD : 0 < D) (hc : 0 < c) (hC : D * c ≤ C)
    (hρ : 1 / (D * v ^ 577) ≤ ρ) (hβ : ρ ^ 2 / c ≤ β) :
    ρ / (C * v ^ 577) ≤ β := by
  have hd : 0 < D * v ^ 577 := mul_pos hD (pow_pos hv _)
  have hc' : 0 < C * v ^ 577 := mul_pos ((mul_pos hD hc).trans_le hC) (pow_pos hv _)
  have hr : 0 ≤ ρ := (one_div_pos.mpr hd).le.trans hρ
  have hbound : c / (C * v ^ 577) ≤ ρ := calc
    c / (C * v ^ 577) ≤ 1 / (D * v ^ 577) := by
      apply (div_le_div_iff₀ hc' hd).2
      calc
        c * (D * v ^ 577) = (D * c) * v ^ 577 := by ring
        _ ≤ 1 * (C * v ^ 577) := by
          simpa only [one_mul] using mul_le_mul_of_nonneg_right hC (pow_nonneg hv.le 577)
    _ ≤ ρ := hρ
  refine le_trans ?_ hβ
  apply (le_div_iff₀ hc).2
  have h := mul_le_mul_of_nonneg_left hbound hr
  rw [pow_two]
  calc
    ρ / (C * v ^ 577) * c = ρ * (c / (C * v ^ 577)) := by ring
    _ ≤ ρ * ρ := h

set_option maxHeartbeats 1500000 in
theorem exact_envelopes {v C ρ β : ℝ} {h P k : ℕ}
    (hv : 200 ≤ v ^ 2) (hv₁ : 1 ≤ v) (hC : 1 ≤ C) (hCv : 4 * C ≤ v)
    (hρlo : 1 / (C * v ^ 577) ≤ ρ) (hρhi : ρ ≤ C / v ^ 575)
    (hh : (h : ℝ) ≤ C * v)
    (hP : v ^ 1151 / C ≤ (P : ℝ)) (hk : v ^ 575 / C ≤ (k : ℝ))
    (hβ : ρ / (C * v ^ 577) ≤ β) :
    let u := v ^ 2
    let L := sparsity v C
    let m := pieceHalf v
    let s := ρ / u ^ 289
    let d := drawSize v
    let M := familySize v
    200 ≤ u ∧ 1 / u ^ 289 ≤ ρ ∧ ρ ≤ 1 / u ^ 287 ∧ (h : ℝ) ≤ u ∧
    0 < L ∧ (L : ℝ) ≤ u ∧ u ^ 575 ≤ (P : ℝ) ∧ u ^ 287 ≤ (m : ℝ) ∧
    2 * m ≤ k ∧ 2 * s ≤ β ∧ u ^ 192 / 2 ≤ (d : ℝ) ∧ (d : ℝ) ≤ u ^ 192 ∧
    u ^ 768 ≤ (M : ℝ) := by
  have hv₀ : 0 < v := by linarith
  have hC₀ : 0 < C := by linarith
  have hp (n : ℕ) : 0 < v ^ n := pow_pos hv₀ _
  have hp1 (n : ℕ) : 1 ≤ v ^ n := one_le_pow₀ hv₁
  have hcV : C ≤ v := by linarith
  have grow (n : ℕ) {a : ℝ} (ha : a ≤ v) : a * v ^ n ≤ v ^ (n + 1) := by
    rw [pow_succ, mul_comm (v ^ n) v]
    exact mul_le_mul_of_nonneg_right ha (hp n).le
  have hden := grow 577 hcV
  have hρ₀ : 0 < ρ := (one_div_pos.mpr (mul_pos hC₀ (hp 577))).trans_le hρlo
  have hrlo : 1 / v ^ 578 ≤ ρ :=
    (one_div_le_one_div_of_le (mul_pos hC₀ (hp 577)) hden).trans hρlo
  have hrhi : ρ ≤ 1 / v ^ 574 := hρhi.trans
    ((div_le_div_iff₀ (hp 575) (hp 574)).2 (by simpa only [one_mul] using grow 574 hcV))
  have hP' : v ^ 1150 ≤ (P : ℝ) :=
    ((le_div_iff₀ hC₀).2 (by simpa only [mul_comm C] using grow 1150 hcV)).trans hP
  have hL₀ : 0 < sparsity v C := by
    have hl : 0 < (sparsity v C : ℝ) := (mul_pos hC₀ hv₀).trans_le (Nat.le_ceil _)
    exact_mod_cast hl
  have hL' : (sparsity v C : ℝ) ≤ v ^ 2 := by
    have hceil := Nat.ceil_lt_add_one (mul_nonneg hC₀.le hv₀.le)
    have hspace : C * v + v ≤ v * v := by
      have hcv' : C + 1 ≤ v := by linarith
      simpa only [add_mul, one_mul] using mul_le_mul_of_nonneg_right hcv' hv₀.le
    unfold sparsity
    rw [pow_two]
    linarith
  have hm' : v ^ 574 ≤ (pieceHalf v : ℝ) := Nat.le_ceil _
  have hmc : (pieceHalf v : ℝ) ≤ 2 * v ^ 574 := by
    have hceil := Nat.ceil_lt_add_one (hp 574).le
    unfold pieceHalf
    linarith only [hceil, hp1 574]
  have hmass : 4 * v ^ 574 ≤ v ^ 575 / C := by
    apply (le_div_iff₀ hC₀).2
    calc
      4 * v ^ 574 * C = (4 * C) * v ^ 574 := by ring
      _ ≤ v ^ 575 := grow 574 hCv
  have hk' : 2 * pieceHalf v ≤ k := by
    have hh' : 2 * (pieceHalf v : ℝ) ≤ (k : ℝ) := by linarith only [hmc, hmass, hk]
    exact_mod_cast hh'
  have hβ' : 2 * (ρ / v ^ 578) ≤ β := by
    rw [← mul_div_assoc]
    apply le_trans _ hβ
    apply (div_le_div_iff₀ (hp 578) (mul_pos hC₀ (hp 577))).2
    calc
      (2 * ρ) * (C * v ^ 577) = ρ * ((2 * C) * v ^ 577) := by ring
      _ ≤ ρ * v ^ 578 := mul_le_mul_of_nonneg_left (grow 577 (by linarith)) hρ₀.le
  have hdlo : v ^ 384 / 2 ≤ (drawSize v : ℝ) := by
    have hfloor := Nat.lt_floor_add_one (v ^ 384)
    have hv₂ : 2 ≤ v := by linarith
    have hlarge : 2 ≤ v ^ 384 := by
      calc
        2 ≤ 2 * v ^ 383 := by linarith only [hp1 383]
        _ ≤ v ^ 384 := grow 383 hv₂
    unfold drawSize
    linarith only [hfloor, hlarge]
  have hdhi : (drawSize v : ℝ) ≤ v ^ 384 := Nat.floor_le (hp 384).le
  have hM' : v ^ 1536 ≤ (familySize v : ℝ) := Nat.le_ceil _
  have hhu : (h : ℝ) ≤ v ^ 2 := hh.trans (by simpa only [pow_one] using grow 1 hcV)
  dsimp only
  simp only [squarePow]
  exact ⟨hv, hrlo, hrhi, hhu, hL₀, hL', hP', hm', hk', hβ', hdlo, hdhi, hM'⟩

#print axioms rounded_sparsity
#print axioms normalize_source
#print axioms magnitude_from_density
#print axioms exact_envelopes
end
end SourceScaleRounding

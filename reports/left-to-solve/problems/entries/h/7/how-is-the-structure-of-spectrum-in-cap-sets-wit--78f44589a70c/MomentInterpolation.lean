import SpectrumFourierMoment
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! Discrete log convexity keeps the second and high even Fourier moments
on the same scale while bounding the eighth moment. -/
namespace MomentInterpolation

open Finset
noncomputable section

variable {ι : Type*}

def moment (s : Finset ι) (f : ι → ℝ) (j : ℕ) : ℝ :=
  ∑ i ∈ s, f i ^ j

theorem moment_nonneg (s : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, 0≤f i) (j : ℕ) :
    0 ≤ moment s f j := by
  unfold moment
  exact sum_nonneg fun i hi => pow_nonneg (hf i hi) _

theorem moment_log_convex (s : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, 0≤f i) (j : ℕ) :
    moment s f (j+1) ^ 2 ≤ moment s f j * moment s f (j+2) := by
  unfold moment
  apply sum_sq_le_sum_mul_sum_of_sq_le_mul
  · exact fun i hi => pow_nonneg (hf i hi) _
  · exact fun i hi => pow_nonneg (hf i hi) _
  · intro i _
    rw [← pow_mul, ← pow_add]
    rw [show (j+1)*2 = j+(j+2) by omega]

theorem ratios_mono (S : ℕ → ℝ) (hpos : ∀ j, 0 < S j)
    (hlog : ∀ j, S (j+1)^2 ≤ S j * S (j+2)) :
    Monotone (fun j => S (j+1) / S j) := by
  apply monotone_nat_of_le_succ
  intro j
  apply (div_le_div_iff₀ (hpos j) (hpos (j+1))).2
  simpa [pow_two, mul_comm] using hlog j

theorem extrapolation_step (S : ℕ → ℝ) (hpos : ∀ j, 0 < S j)
    (hlog : ∀ j, S (j+1)^2 ≤ S j * S (j+2)) {m : ℕ} (hm : 3 ≤ m) :
    S 4 * S m ^ 3 ≤ S 1 * S (m+1) ^ 3 := by
  have hmono := ratios_mono S hpos hlog
  have a := (div_le_div_iff₀ (hpos 1) (hpos m)).1 (hmono (show 1 ≤ m by omega))
  have b := (div_le_div_iff₀ (hpos 2) (hpos m)).1 (hmono (show 2 ≤ m by omega))
  have c := (div_le_div_iff₀ (hpos 3) (hpos m)).1 (hmono hm)
  have hn (j : ℕ) : 0 ≤ S j := (hpos j).le
  have hab := mul_le_mul a b (mul_nonneg (hn 3) (hn m)) (mul_nonneg (hn (m+1)) (hn 1))
  have hprod := mul_le_mul hab c (mul_nonneg (hn 4) (hn m))
      (mul_nonneg (mul_nonneg (hn (m+1)) (hn 1)) (mul_nonneg (hn (m+1)) (hn 2)))
  have he : (S 2 * S m * (S 3 * S m) * (S 4 * S m)) =
      (S 2*S 3)*(S 4*S m^3) := by ring
  have he' : (S (m+1) * S 1 * (S (m+1)*S 2) * (S (m+1)*S 3)) =
      (S 2*S 3)*(S 1 * S (m+1)^3) := by ring
  rw [he, he'] at hprod
  exact le_of_mul_le_mul_left hprod (mul_pos (hpos 2) (hpos 3))

theorem interpolate_positive (S : ℕ → ℝ) (hpos : ∀ j, 0 < S j)
    (hlog : ∀ j, S (j+1)^2 ≤ S j * S (j+2)) (k : ℕ) :
    S 4 ^ (k+3) ≤ S 1 ^ k * S (k+4)^3 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := extrapolation_step S hpos hlog (show 3 ≤ k+4 by omega)
    calc
      S 4 ^ (k+1+3) = S 4 ^ (k+3) * S 4 := by rw [show k+1+3=k+3+1 by omega, pow_succ]
      _ ≤ (S 1 ^ k * S (k+4)^3) * S 4 :=
        mul_le_mul_of_nonneg_right ih (hpos 4).le
      _ = S 1 ^ k * (S 4 * S (k+4)^3) := by ring
      _ ≤ S 1 ^ k * (S 1 * S (k+4+1)^3) := mul_le_mul_of_nonneg_left h (pow_nonneg (hpos 1).le _)
      _ = S 1 ^ (k+1) * S (k+1+4)^3 := by
        rw [pow_succ, show k+4+1=k+1+4 by omega]
        ring

theorem moment_interpolation (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (k : ℕ) :
    moment s f 4 ^ (k+3) ≤ moment s f 1 ^ k * moment s f (k+4)^3 := by
  by_cases h : ∃ i ∈ s, 0 < f i
  · obtain ⟨i, hi, hp⟩ := h
    apply interpolate_positive
    · intro j
      exact lt_of_lt_of_le (pow_pos hp j) (single_le_sum (fun i hi => pow_nonneg (hf i hi) _) hi)
    · exact moment_log_convex s f hf
  · have hz (i : ι) (hi : i ∈ s) : f i = 0 := by
      exact le_antisymm (le_of_not_gt (fun ht => h ⟨i, hi, ht⟩)) (hf i hi)
    have h4 : moment s f 4 = 0 := by
      unfold moment
      apply sum_eq_zero
      intro i hi
      simp [hz i hi]
    rw [h4, zero_pow (by omega)]
    exact mul_nonneg (pow_nonneg (moment_nonneg s f hf 1) _) (pow_nonneg (moment_nonneg s f hf _) _)

section Fourier

open SpectrumFourierMoment
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

theorem one_collision (P : Finset G) : (collisions P 1).card = P.card := by
  classical
  rw [← Fintype.card_coe P, ← Finset.card_univ]
  refine Finset.card_bij (fun a _ => a.1 0) (fun _ _ => mem_univ _) ?_ ?_
  · intro a ha b hb hab
    have hA : a.1 0 = a.2 0 := by
      apply Subtype.ext
      simpa [collisions, readSum] using (mem_filter.mp ha).2
    have hB : b.1 0 = b.2 0 := by
      apply Subtype.ext
      simpa [collisions, readSum] using (mem_filter.mp hb).2
    apply Prod.ext
    · funext i
      fin_cases i
      exact hab
    · funext i
      fin_cases i
      exact hA.symm.trans (hab.trans hB)
  · intro b _
    exact ⟨(fun _ => b, fun _ => b), by simp [collisions, readSum], rfl⟩

theorem fourier_moment_eq (P : Finset G) (j : ℕ) :
    moment (univ : Finset (AddChar G ℂ)) (fun χ => ‖rawFourier P χ‖^2) j =
      (Fintype.card G : ℝ)*(collisions P j).card := by
  simpa [moment, pow_mul] using full_fourier_moment P j

/-- For m=k+4, the exact source-scale inequality is E8^(m-1)
≤ |P|^(m-4) E_(2m)^3. The ambient cardinality cancels. -/
theorem collision_interpolation (P : Finset G) (k : ℕ) :
    ((collisions P 4).card : ℝ)^(k+3) ≤
      (P.card : ℝ)^k * ((collisions P (k+4)).card : ℝ)^3 := by
  have h := moment_interpolation (univ : Finset (AddChar G ℂ))
    (fun χ => ‖rawFourier P χ‖^2) (fun _ _ => sq_nonneg _) k
  simp only [fourier_moment_eq, one_collision] at h
  let N : ℝ := Fintype.card G
  have hN : 0 < N := by
    have : 0 < Fintype.card G := Fintype.card_pos
    dsimp [N]
    exact_mod_cast this
  change (N * ((collisions P 4).card : ℝ))^(k+3) ≤
    (N * (P.card : ℝ))^k * (N * ((collisions P (k+4)).card : ℝ))^3 at h
  simp only [mul_pow] at h
  apply le_of_mul_le_mul_left _ (pow_pos hN (k+3))
  calc
    N^(k+3) * ((collisions P 4).card : ℝ)^(k+3) ≤
      (N^k * (P.card : ℝ)^k) * (N^3 * ((collisions P (k+4)).card : ℝ)^3) := h
    _ = _ := by rw [pow_add]; ring

end Fourier

#print axioms moment_interpolation
#print axioms one_collision
#print axioms collision_interpolation
end
end MomentInterpolation

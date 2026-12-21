import RetainedFiberInputs

/-! All-fiber pair average on the nonzero Fourier spectrum.
An empty fiber has weight zero, not unit weight. -/

open scoped Classical BigOperators
noncomputable section

namespace RetainedOverlapLower
open RetainedFiberInputs

variable {U V I : Type*} [AddCommGroup U] [Fintype U] [AddCommGroup V] [Fintype V]
  [DecidableEq V] [Fintype I] [Nonempty I]

abbrev freq (V : Type*) [AddCommGroup V] := AddChar V ℂ

def weight (A : Finset V) (ψ : freq V) : ℝ :=
  if ψ ≠ 0 then ‖FourierRemoval.fourier A ψ‖ ^ 2 / total A else 0

omit [DecidableEq V] in
theorem weight_nonneg (A : Finset V) (ψ : freq V) : 0 ≤ weight A ψ := by
  have ht : 0 ≤ total A := Finset.sum_nonneg fun _ _ => sq_nonneg _
  unfold weight
  split <;> positivity

omit [DecidableEq V] in
theorem sum_weight (A : Finset V) (L : Finset (freq V)) :
    ∑ ψ ∈ L, weight A ψ = normalized A L := by
  simp only [weight, normalized, spectrumMass, Finset.sum_div]
  rw [← Finset.sum_filter]
  congr 1
  ext ψ
  simp [and_comm]

omit [DecidableEq V] in
theorem weight_total_le (A : Finset V) : ∑ ψ, weight A ψ ≤ 1 := by
  rw [sum_weight]
  change total A / total A ≤ 1
  by_cases h : total A = 0
  · simp [h]
  · rw [div_self h]

def overlap (A : U → Finset V) (S : I → Finset (freq V)) : ℝ :=
  (∑ u, ∑ i, ∑ j, normalized (A u) (S i ∩ S j)) /
    ((Fintype.card U : ℝ) * (Fintype.card I : ℝ) ^ 2)

theorem lower (A : U → Finset V) (R : Finset U) (S : I → Finset (freq V))
    {η q : ℝ} (hη : 0 ≤ η) (hq : 0 ≤ q)
    (hgood : ∀ i, (Fintype.card U : ℝ) * η ≤ ((good A R (S i) q).card : ℝ)) :
    (η * q) ^ 2 ≤ overlap A S := by
  let W (z : U × freq V) := weight (A z.1) z.2
  let b (i : I) (ψ : freq V) : ℝ := if ψ ∈ S i then 1 else 0
  let c (z : U × freq V) := ∑ i, b i z.2
  let n := (Fintype.card U : ℝ)
  let m := (Fintype.card I : ℝ)
  have hn : 0 < n := by dsimp [n]; exact_mod_cast (Fintype.card_pos (α := U))
  have hm : 0 < m := by dsimp [m]; exact_mod_cast (Fintype.card_pos (α := I))
  have hsum (u : U) (i : I) :
      ∑ ψ, weight (A u) ψ * b i ψ = normalized (A u) (S i) := by
    rw [← sum_weight]
    simp [b, mul_ite]
  have hpair (u : U) (i j : I) :
      ∑ ψ, weight (A u) ψ * (b i ψ * b j ψ) = normalized (A u) (S i ∩ S j) := by
    rw [← sum_weight]
    have hf : (Finset.univ.filter fun ψ => ψ ∈ S i ∩ S j) = S i ∩ S j := by ext ψ; simp
    rw [← hf, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro ψ _
    by_cases hi : ψ ∈ S i <;> by_cases hj : ψ ∈ S j <;> simp [b, hi, hj]
  have hfirst : ∑ z, W z * c z = ∑ i, ∑ u, normalized (A u) (S i) := by
    rw [Fintype.sum_prod_type]
    simp only [W, c, Finset.mul_sum]
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (freq V)))
      (t := (Finset.univ : Finset I))]
    rw [Finset.sum_comm]
    simp_rw [hsum]
  have hsecond : ∑ z, W z * (c z ^ 2) =
      ∑ u, ∑ i, ∑ j, normalized (A u) (S i ∩ S j) := by
    rw [Fintype.sum_prod_type]
    simp only [W, c, pow_two, Finset.sum_mul, Finset.mul_sum]
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (freq V)))
      (t := (Finset.univ : Finset I))]
    simp_rw [hpair]
    simp_rw [Finset.inter_comm]
  have hW : ∑ z, W z ≤ n := by
    rw [Fintype.sum_prod_type]
    exact (Finset.sum_le_sum (fun u _ => weight_total_le (A u))).trans (by simp [n])
  have hmass (u : U) (i : I) : 0 ≤ normalized (A u) (S i) := by
    rw [← sum_weight]
    exact Finset.sum_nonneg fun ψ _ => weight_nonneg _ _
  have hc (i : I) : n * η * q ≤ ∑ u, normalized (A u) (S i) := by
    calc
      _ ≤ ((good A R (S i) q).card : ℝ) * q := mul_le_mul_of_nonneg_right (hgood i) hq
      _ = ∑ _ ∈ good A R (S i) q, q := by simp [nsmul_eq_mul]
      _ ≤ ∑ u ∈ good A R (S i) q, normalized (A u) (S i) :=
        Finset.sum_le_sum fun u hu => (Finset.mem_filter.mp hu).2
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun u _ _ => hmass u i)
  have hlinear : m * n * η * q ≤ ∑ z, W z * c z := by
    rw [hfirst]
    calc
      _ = ∑ _ : I, n * η * q := by simp [m, nsmul_eq_mul, mul_assoc]
      _ ≤ _ := Finset.sum_le_sum fun i _ => hc i
  have hcs : (∑ z, W z * c z) ^ 2 ≤ (∑ z, W z) * ∑ z, W z * c z ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (U × freq V))
      (fun z => Real.sqrt (W z)) (fun z => Real.sqrt (W z) * c z)
    have hroot (z : U × freq V) : Real.sqrt (W z) ^ 2 = W z :=
      Real.sq_sqrt (weight_nonneg _ _)
    simpa only [mul_pow, ← mul_assoc, ← pow_two, hroot] using h
  have hnon : 0 ≤ ∑ z, W z * c z ^ 2 :=
    Finset.sum_nonneg fun z _ => mul_nonneg (weight_nonneg _ _) (sq_nonneg _)
  apply (le_div_iff₀ (mul_pos hn (pow_pos hm 2))).2
  rw [← hsecond]
  apply le_of_mul_le_mul_left _ hn
  calc
    _ = (m * n * η * q) ^ 2 := by ring
    _ ≤ _ := (pow_le_pow_left₀ (by positivity) hlinear 2).trans
      (hcs.trans (mul_le_mul_of_nonneg_right hW hnon))

/-- A single fraction can be recovered separately for every span from its own
surviving coefficients. No requirement that their good fibers coincide. -/
theorem from_survivors (A : U → Finset V) (R : Finset U) (S : I → Finset (freq V))
    (P : I → Finset (freq V × freq U)) {s η q lo hi C : ℝ}
    (hs : 0 ≤ s) (hη : 0 ≤ η) (hq : 0 < q) (hlo : 0 < lo)
    (hhi₀ : 0 < hi) (hhi : hi < 1) (ht : q * hi < C)
    (h₁ : ∀ u ∈ R, lo ≤ density (A u)) (h₂ : ∀ u, density (A u) ≤ hi)
    (hbad : ∀ u ∉ R, A u = ∅)
    (hP : ∀ i, P i ⊆ (S i).erase 0 ×ˢ Finset.univ)
    (hC : ∀ i u, spectrumMass (A u) ((S i).erase 0) ≤ C)
    (hlarge : ∀ i, ∀ p ∈ P i, s ≤ ‖SpanFiberEnergy.globalCoeff
      (ambientSize U V) (chart A) p.2 p.1‖)
    (hcount : ∀ i, q * hi + η * (C - q * hi) ≤ ((P i).card : ℝ) * s ^ 2) :
    (η * q) ^ 2 ≤ overlap A S := by
  apply lower A R S hη hq.le
  intro i
  have hn : (0 : ℝ) ≤ Fintype.card U := Nat.cast_nonneg _
  refine ((le_div_iff₀ (sub_pos.mpr ht)).2 ?_).trans
    (good_count A R (S i) (P i) (hP i) hs hq hlo hhi₀ hhi ht h₁ h₂ hbad (hC i) (hlarge i))
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith [hcount i]) hn

#print axioms lower
#print axioms from_survivors
end RetainedOverlapLower

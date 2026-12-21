import BadFiberSpectralSurvival

/-! Exact ambient mass of deleted equal-size fibers, and its use in the
Fourier survivor budget. Each fiber is measured relative to its own size. -/

open scoped Classical BigOperators
noncomputable section
namespace DeletedFiberDensity

variable {G U V : Type*} [Fintype G] [Fintype U] [Fintype V]

def coarse (σ : (U × V) ≃ G) (x : G) : U := (σ.symm x).1

def slice (σ : (U × V) ≃ G) (A : Finset G) (u : U) : Finset V :=
  Finset.univ.filter fun v => σ (u, v) ∈ A

def density (σ : (U × V) ≃ G) (A : Finset G) (u : U) : ℝ :=
  ((slice σ A u).card : ℝ) / (Fintype.card V : ℝ)

private theorem fiber_card (σ : (U × V) ≃ G) (A : Finset G) (u : U) :
    (A.filter fun x => coarse σ x = u).card = (slice σ A u).card := by
  have he : A.filter (fun x => coarse σ x = u) =
      (({u} : Finset U) ×ˢ slice σ A u).map σ.toEmbedding := by
    ext x
    rw [Finset.mem_filter, Finset.mem_map]
    constructor
    · intro h
      refine ⟨σ.symm x, Finset.mem_product.mpr ⟨?_, ?_⟩, σ.apply_symm_apply x⟩
      · exact Finset.mem_singleton.mpr h.2
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have hz : (u, (σ.symm x).2) = σ.symm x := by
          exact Prod.ext h.2.symm rfl
        rw [hz, σ.apply_symm_apply]
        exact h.1
    · rintro ⟨⟨v, w⟩, hp, rfl⟩
      obtain ⟨hv, hw⟩ := Finset.mem_product.mp hp
      have heq : v = u := Finset.mem_singleton.mp hv
      subst v
      exact ⟨(Finset.mem_filter.mp hw).2, by simp [coarse]⟩
  rw [he, Finset.card_map, Finset.card_product, Finset.card_singleton, one_mul]

theorem removed_card (σ : (U × V) ≃ G) (A : Finset G) (R : Finset U) :
    (BadFiberSpectralSurvival.removed A (coarse σ) R).card =
      ∑ u ∈ (Finset.univ \ R), (slice σ A u).card := by
  let D := BadFiberSpectralSurvival.removed A (coarse σ) R
  have hmaps : ∀ x ∈ D, coarse σ x ∈ Finset.univ \ R := by
    intro x hx
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  apply Finset.sum_congr rfl
  intro u hu
  have hnot := (Finset.mem_sdiff.mp hu).2
  have he : D.filter (fun x => coarse σ x = u) = A.filter (fun x => coarse σ x = u) := by
    ext x
    simp only [D, BadFiberSpectralSurvival.removed, Finset.mem_filter]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.symm ▸ hnot⟩, h.2⟩⟩
  rw [he, fiber_card]

theorem removed_density_eq (σ : (U × V) ≃ G) (A : Finset G) (R : Finset U) :
    ((BadFiberSpectralSurvival.removed A (coarse σ) R).card : ℝ) / (Fintype.card G : ℝ) =
      (∑ u ∈ (Finset.univ \ R), density σ A u) / (Fintype.card U : ℝ) := by
  have hc := Fintype.card_congr σ
  rw [Fintype.card_prod] at hc
  rw [removed_card, ← hc, Nat.cast_mul, Nat.cast_sum]
  unfold density
  rw [← Finset.sum_div, div_div, mul_comm (Fintype.card V : ℝ)]

theorem removed_density_le (σ : (U × V) ≃ G) (A : Finset G) (R : Finset U)
    {β b : ℝ} (hβ : 0 ≤ β) (hb : 0 ≤ b)
    (hcount : (((Finset.univ \ R : Finset U).card : ℕ) : ℝ) ≤ β * (Fintype.card U : ℝ))
    (hcap : ∀ u ∉ R, density σ A u ≤ b) :
    ((BadFiberSpectralSurvival.removed A (coarse σ) R).card : ℝ) / (Fintype.card G : ℝ) ≤
      β * b := by
  by_cases hU : (Fintype.card U : ℝ) = 0
  · rw [removed_density_eq, hU, div_zero]
    exact mul_nonneg hβ hb
  · rw [removed_density_eq]
    apply (div_le_iff₀ (lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hU))).2
    calc
      _ ≤ ∑ _u ∈ (Finset.univ \ R), b := Finset.sum_le_sum fun u hu =>
        hcap u (Finset.mem_sdiff.mp hu).2
      _ = (((Finset.univ \ R : Finset U).card : ℕ) : ℝ) * b := by simp [nsmul_eq_mul]
      _ ≤ (β * (Fintype.card U : ℝ)) * b := mul_le_mul_of_nonneg_right hcount hb
      _ = _ := by ring

/-- The density bound can replace the exact removed mass in the spectral budget. -/
theorem survival_budget [AddCommGroup G] {E : Type*}
    (σ : (U × V) ≃ G) (A : Finset G) (R : Finset U)
    (χ : E ↪ AddChar G ℂ) (I : Finset E) (piece : E → Finset E) (m : ℕ)
    {β b s t : ℝ} (hβ : 0 ≤ β) (hb : 0 ≤ b) (ht : 0 < t)
    (hcount : (((Finset.univ \ R : Finset U).card : ℕ) : ℝ) ≤ β * (Fintype.card U : ℝ))
    (hcap : ∀ u ∉ R, density σ A u ≤ b)
    (hd : (I : Set E).PairwiseDisjoint piece) (hm : ∀ i ∈ I, m ≤ (piece i).card)
    (hlarge : ∀ i ∈ I, ∀ x ∈ piece i, s + t ≤ ‖FourierRemoval.fourier A (χ x)‖) :
    ∃ J ⊆ I,
      (((I \ J).card : ℕ) : ℝ) * (m : ℝ) ≤ 2 * (β * b / t ^ 2) ∧
      ∀ i ∈ J, let P := BadFiberSpectralSurvival.survivors A (coarse σ) R χ (piece i) t
        P ⊆ piece i ∧ (piece i).card < 2 * P.card ∧ ∀ x ∈ P,
          s < ‖FourierRemoval.fourier (BadFiberSpectralSurvival.retained A (coarse σ) R) (χ x)‖ := by
  obtain ⟨J, hJ, hbad, hgood⟩ :=
    BadFiberSpectralSurvival.survival_budget A (coarse σ) R χ I piece m ht hd hm hlarge
  exact ⟨J, hJ, hbad.trans (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (removed_density_le σ A R hβ hb hcount hcap) (sq_nonneg t))
    (by norm_num)), hgood⟩

#print axioms removed_card
#print axioms removed_density_eq
#print axioms removed_density_le
#print axioms survival_budget
end DeletedFiberDensity

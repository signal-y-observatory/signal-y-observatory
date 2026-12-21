import DeletedFiberDensity
import SparseFiberBound

/-! Specialize the finite deficit count to the actual fibers of the original
ambient set. The deleted fibers are selected by their own density. -/

open scoped Classical BigOperators
noncomputable section
namespace OriginalFiberDeficit

open DeletedFiberDensity
variable {G U V : Type*} [Fintype G] [Fintype U] [Fintype V]

def originalDensity (A : Finset G) : ℝ :=
  (A.card : ℝ) / (Fintype.card G : ℝ)

def kept (σ : (U × V) ≃ G) (A : Finset G) (b : ℝ) : Finset U :=
  Finset.univ.filter fun u => originalDensity A - b < density σ A u

theorem mean_exact (σ : (U × V) ≃ G) (A : Finset G) :
    ∑ u, density σ A u = (Fintype.card U : ℝ) * originalDensity A := by
  have h := removed_density_eq σ A (∅ : Finset U)
  have he : BadFiberSpectralSurvival.removed A (coarse σ) (∅ : Finset U) = A := by
    simp [BadFiberSpectralSurvival.removed]
  rw [he, Finset.sdiff_empty] at h
  change originalDensity A = (∑ u, density σ A u) / (Fintype.card U : ℝ) at h
  by_cases hc : Fintype.card U = 0
  · rw [hc]
    haveI := Fintype.card_eq_zero_iff.mp hc
    simp
  · have hU : (Fintype.card U : ℝ) ≠ 0 := by exact_mod_cast hc
    apply (eq_div_iff hU).mp at h
    simpa only [mul_comm] using h.symm

theorem bad_eq_sparse (σ : (U × V) ≃ G) (A : Finset G) (b : ℝ) :
    Finset.univ \ kept σ A b = SparseFiberBound.sparse (density σ A) (originalDensity A) b := by
  ext u
  simp [kept, SparseFiberBound.sparse, not_lt]

theorem bad_budget (σ : (U × V) ≃ G) (A : Finset G) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 < b) (hbelow : b ≤ originalDensity A)
    (hcap : ∀ u, density σ A u ≤ originalDensity A + a) :
    (((Finset.univ \ kept σ A b).card : ℕ) : ℝ) ≤ (a / (a + b)) * (Fintype.card U : ℝ) ∧
    originalDensity (BadFiberSpectralSurvival.removed A (coarse σ) (kept σ A b)) ≤
      (a / (a + b)) * (originalDensity A - b) := by
  have hab : 0 < a + b := add_pos_of_nonneg_of_pos ha hb
  have hc : (((Finset.univ \ kept σ A b).card : ℕ) : ℝ) ≤
      (a / (a + b)) * (Fintype.card U : ℝ) := by
    rw [bad_eq_sparse, mul_comm]
    exact SparseFiberBound.sparse_count (density σ A) _ a b (mean_exact σ A) hcap hab
  refine ⟨hc, removed_density_le σ A (kept σ A b) (div_nonneg ha hab.le)
    (sub_nonneg.mpr hbelow) hc ?_⟩
  intro u hu
  exact le_of_not_gt fun hg => hu (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg⟩)

theorem relative_budget (σ : (U × V) ≃ G) (A : Finset G) {ε τ : ℝ}
    (hρ : 0 < originalDensity A) (hε : 0 ≤ ε) (hτ : 0 < τ) (hτ' : τ ≤ 1)
    (hcap : ∀ u, density σ A u ≤ originalDensity A * (1 + ε)) :
    let R := kept σ A (originalDensity A * τ)
    (((Finset.univ \ R).card : ℕ) : ℝ) ≤ (ε / (ε + τ)) * (Fintype.card U : ℝ) ∧
    originalDensity (BadFiberSpectralSurvival.removed A (coarse σ) R) ≤
      (ε / (ε + τ)) * (originalDensity A * (1 - τ)) := by
  have hb := bad_budget σ A (mul_nonneg hρ.le hε) (mul_pos hρ hτ)
    (by nlinarith only [mul_le_mul_of_nonneg_left hτ' hρ.le])
    (fun u => by linarith only [hcap u])
  have hratio : (originalDensity A * ε) / (originalDensity A * ε + originalDensity A * τ) =
      ε / (ε + τ) := by
    rw [← mul_add, mul_div_mul_left _ _ hρ.ne']
  rw [hratio, show originalDensity A - originalDensity A * τ = originalDensity A * (1 - τ) by ring] at hb
  exact hb

#print axioms mean_exact
#print axioms bad_budget
#print axioms relative_budget
end OriginalFiberDeficit

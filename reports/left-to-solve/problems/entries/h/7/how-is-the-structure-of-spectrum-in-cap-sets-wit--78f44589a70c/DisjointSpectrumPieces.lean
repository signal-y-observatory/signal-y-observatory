import FourierRemoval

open scoped BigOperators

namespace DisjointSpectrumPieces

variable {ι Γ : Type*} [DecidableEq Γ]

/-- Pieces losing at least half their members to a set of affected frequencies. -/
def failed (I : Finset ι) (pieces : ι → Finset Γ) (D : Finset Γ) : Finset ι :=
  I.filter fun i => (pieces i).card ≤ 2 * (pieces i ∩ D).card

/-- Count affected coefficients once, even when the pieces lie in overlapping cosets. -/
theorem failure_budget (I : Finset ι) (pieces : ι → Finset Γ) (D : Finset Γ)
    (hd : (I : Set ι).PairwiseDisjoint pieces) (m : ℕ)
    (hm : ∀ i ∈ I, m ≤ (pieces i).card) :
    (failed I pieces D).card * m ≤ 2 * D.card := by
  classical
  let J := failed I pieces D
  have hj : J ⊆ I := Finset.filter_subset _ _
  have hp : (J : Set ι).PairwiseDisjoint (fun i => pieces i ∩ D) := by
    intro i hi j hj' hij
    exact (hd (hj hi) (hj hj') hij).mono Finset.inter_subset_left Finset.inter_subset_left
  have hu : J.biUnion (fun i => pieces i ∩ D) ⊆ D := by
    intro x hx
    obtain ⟨i, _, hxi⟩ := Finset.mem_biUnion.mp hx
    exact (Finset.mem_inter.mp hxi).2
  change J.card * m ≤ _
  calc
    J.card * m = ∑ _i ∈ J, m := (Finset.sum_const_nat (m := m) (fun _ _ => rfl)).symm
    _ ≤ ∑ i ∈ J, 2 * (pieces i ∩ D).card := by
      refine Finset.sum_le_sum fun i hi => (hm i (hj hi)).trans ?_
      exact (Finset.mem_filter.mp hi).2
    _ = 2 * (J.biUnion (fun i => pieces i ∩ D)).card := by
      rw [Finset.card_biUnion hp, Finset.mul_sum]
    _ ≤ 2 * D.card := Nat.mul_le_mul_left _ (Finset.card_le_card hu)

theorem retained_majority (I : Finset ι) (pieces : ι → Finset Γ) (D : Finset Γ)
    {i : ι} (hi : i ∈ I) (h : i ∉ failed I pieces D) :
    (pieces i).card < 2 * (pieces i \ D).card := by
  classical
  have hn : ¬ (pieces i).card ≤ 2 * (pieces i ∩ D).card :=
    fun h' => h (Finset.mem_filter.mpr ⟨hi, h'⟩)
  have hs := Finset.card_sdiff_add_card_inter (pieces i) D
  omega

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

theorem fourier_failure_budget (A B : Finset G) (h : B ⊆ A) {t : ℝ} (ht : 0 < t)
    (I : Finset ι) (pieces : ι → Finset (AddChar G ℂ))
    (hd : (I : Set ι).PairwiseDisjoint pieces) (m : ℕ)
    (hm : ∀ i ∈ I, m ≤ (pieces i).card) :
    ((failed I pieces (FourierRemoval.affected A B t)).card : ℝ) * (m : ℝ) ≤
      2 * ((((A \ B).card : ℝ) / (Fintype.card G : ℝ)) / t ^ 2) := by
  calc
    _ ≤ 2 * ((FourierRemoval.affected A B t).card : ℝ) := by
      exact_mod_cast failure_budget I pieces (FourierRemoval.affected A B t) hd m hm
    _ ≤ _ := mul_le_mul_of_nonneg_left (FourierRemoval.affected_count A B h ht) (by norm_num)

omit [DecidableEq G] in
theorem fourier_retained_majority (A B : Finset G) {s t : ℝ}
    (I : Finset ι) (pieces : ι → Finset (AddChar G ℂ)) {i : ι}
    (hi : i ∈ I) (hf : i ∉ failed I pieces (FourierRemoval.affected A B t))
    (hlarge : ∀ χ ∈ pieces i, s + t ≤ ‖FourierRemoval.fourier A χ‖) :
    (pieces i).card < 2 * ((pieces i).filter
      (fun χ => s < ‖FourierRemoval.fourier B χ‖)).card := by
  have hr := retained_majority I pieces (FourierRemoval.affected A B t) hi hf
  refine hr.trans_le (Nat.mul_le_mul_left _ (Finset.card_le_card ?_))
  intro χ hχ
  obtain ⟨hmem, hnot⟩ := Finset.mem_sdiff.mp hχ
  exact Finset.mem_filter.mpr
    ⟨hmem, FourierRemoval.retains_threshold A B hnot (hlarge χ hmem)⟩

end DisjointSpectrumPieces

#print axioms DisjointSpectrumPieces.failure_budget
#print axioms DisjointSpectrumPieces.retained_majority
#print axioms DisjointSpectrumPieces.fourier_failure_budget
#print axioms DisjointSpectrumPieces.fourier_retained_majority

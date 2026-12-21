import DisjointSpectrumPieces

/-! Delete entire coarse fibers while retaining the exact source coefficient
identities. Small Fourier changes and failed pieces are counted separately. -/

open scoped Classical
noncomputable section

namespace BadFiberSpectralSurvival

variable {G U E : Type*} [AddCommGroup G] [Fintype G]

def retained (A : Finset G) (loc : G → U) (R : Finset U) : Finset G :=
  A.filter fun x => loc x ∈ R

def removed (A : Finset G) (loc : G → U) (R : Finset U) : Finset G :=
  A.filter fun x => loc x ∉ R

theorem removed_eq (A : Finset G) (loc : G → U) (R : Finset U) :
    A \ retained A loc R = removed A loc R := by
  ext x
  simp [removed, retained] <;> tauto

theorem exact_change (A : Finset G) (loc : G → U) (R : Finset U) (χ : AddChar G ℂ) :
    FourierRemoval.fourier A χ - FourierRemoval.fourier (retained A loc R) χ =
      FourierRemoval.fourier (removed A loc R) χ := by
  have hs : retained A loc R ⊆ A := Finset.filter_subset _ _
  rw [FourierRemoval.fourier_sub A (retained A loc R) hs χ, removed_eq A loc R]

def survivors (A : Finset G) (loc : G → U) (R : Finset U)
    (χ : E ↪ AddChar G ℂ) (P : Finset E) (t : ℝ) : Finset E :=
  P.filter fun x => ‖FourierRemoval.fourier (removed A loc R) (χ x)‖ < t

theorem survival_budget (A : Finset G) (loc : G → U) (R : Finset U)
    (χ : E ↪ AddChar G ℂ) (I : Finset E) (piece : E → Finset E) (m : ℕ)
    {s t : ℝ} (ht : 0 < t)
    (hd : (I : Set E).PairwiseDisjoint piece) (hm : ∀ i ∈ I, m ≤ (piece i).card)
    (hlarge : ∀ i ∈ I, ∀ x ∈ piece i, s + t ≤ ‖FourierRemoval.fourier A (χ x)‖) :
    ∃ J ⊆ I,
      (((I \ J).card : ℕ) : ℝ) * (m : ℝ) ≤
        2 * ((((removed A loc R).card : ℝ) / (Fintype.card G : ℝ)) / t ^ 2) ∧
      ∀ i ∈ J, let P := survivors A loc R χ (piece i) t
        P ⊆ piece i ∧ (piece i).card < 2 * P.card ∧
          ∀ x ∈ P, s < ‖FourierRemoval.fourier (retained A loc R) (χ x)‖ := by
  let B := retained A loc R
  let Ws (i : E) := (piece i).map χ
  let F := DisjointSpectrumPieces.failed I Ws (FourierRemoval.affected A B t)
  have hF : F ⊆ I := Finset.filter_subset _ _
  have hmap : (I : Set E).PairwiseDisjoint Ws := by
    intro a ha b hb hab
    exact (Finset.disjoint_map χ).mpr (hd ha hb hab)
  have hm' : ∀ i ∈ I, m ≤ (Ws i).card := by
    intro i hi
    simpa [Ws] using hm i hi
  refine ⟨I \ F, Finset.sdiff_subset, ?_, ?_⟩
  · have hback : I \ (I \ F) = F := by
      ext x
      refine ⟨fun hx => ?_, fun hx => ?_⟩
      · obtain ⟨hi, hn⟩ := Finset.mem_sdiff.mp hx
        by_contra h
        exact hn (Finset.mem_sdiff.mpr ⟨hi, h⟩)
      · exact Finset.mem_sdiff.mpr ⟨hF hx, fun h => (Finset.mem_sdiff.mp h).2 hx⟩
    rw [hback]
    have h := DisjointSpectrumPieces.fourier_failure_budget A B (Finset.filter_subset _ _) ht I Ws hmap m hm'
    rwa [show A \ B = removed A loc R from removed_eq A loc R] at h
  · intro i hi
    let P := survivors A loc R χ (piece i) t
    obtain ⟨hiI, hiF⟩ := Finset.mem_sdiff.mp hi
    have hsmall (x : E) :
        χ x ∉ FourierRemoval.affected A B t ↔
          ‖FourierRemoval.fourier (removed A loc R) (χ x)‖ < t := by
      simp only [FourierRemoval.affected, Finset.mem_filter, Finset.mem_univ, true_and,
        show FourierRemoval.fourier A (χ x) - FourierRemoval.fourier B (χ x) =
          FourierRemoval.fourier (removed A loc R) (χ x) from exact_change A loc R (χ x),
        not_le]
    have hsub : Ws i \ FourierRemoval.affected A B t ⊆ P.map χ := by
      intro y hy
      obtain ⟨hyI, hyF⟩ := Finset.mem_sdiff.mp hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hyI
      exact Finset.mem_map.mpr
        ⟨x, Finset.mem_filter.mpr ⟨hx, (hsmall x).mp hyF⟩, rfl⟩
    refine ⟨Finset.filter_subset _ _, ?_, ?_⟩
    · have h := DisjointSpectrumPieces.retained_majority I Ws
        (FourierRemoval.affected A B t) hiI hiF
      have h' := Nat.mul_le_mul_left 2 (Finset.card_le_card hsub)
      simpa [Ws] using h.trans_le h'
    · intro x hx
      obtain ⟨hxI, hxsmall⟩ := Finset.mem_filter.mp hx
      exact FourierRemoval.retains_threshold A B ((hsmall x).mpr hxsmall)
        (hlarge i hiI x hxI)

#print axioms exact_change
#print axioms survival_budget
end BadFiberSpectralSurvival

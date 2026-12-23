import SpectrumDifferenceFibers

/-! Bateman–Katz §6, popular-band anchor extraction. All edges retain
their original ordered endpoints and locked difference. A ceiling on
the original quadruple participation bounds each row's degree. -/

noncomputable section
open scoped Classical BigOperators
open Finset SpectrumFourierMoment SpectrumDifferenceFibers

namespace SpectrumPopularAnchors
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

def high (P : Finset G) (j : ℕ) : Finset ↥P :=
  univ.filter fun a => (graphPairs P j).card ≤ 2*P.card*(neighbors P j a).card

def low (P : Finset G) (j : ℕ) : Finset ↥P :=
  univ.filter fun a => ¬ (graphPairs P j).card ≤ 2*P.card*(neighbors P j a).card

theorem high_row (P : Finset G) (j : ℕ) (a : ↥P) (ha : a ∈ high P j) :
    (graphPairs P j).card ≤ 2*P.card*(neighbors P j a).card :=
  (mem_filter.mp ha).2

theorem row_partition (P : Finset G) (j : ℕ) :
    (∑ a ∈ high P j, (neighbors P j a).card) +
    (∑ a ∈ low P j, (neighbors P j a).card) = (graphPairs P j).card := by
  rw [graph_degree_sum]
  exact sum_filter_add_sum_filter_not univ _ _

theorem low_half (P : Finset G) (j : ℕ) :
    2*(∑ a ∈ low P j, (neighbors P j a).card) ≤ (graphPairs P j).card := by
  by_cases hp : 0 < P.card
  · apply Nat.le_of_mul_le_mul_left _ hp
    calc
      P.card*(2*(∑ a ∈ low P j, (neighbors P j a).card)) =
          ∑ a ∈ low P j, 2*P.card*(neighbors P j a).card := by
            rw [← mul_assoc, mul_comm P.card 2, mul_sum]
      _ ≤ ∑ _a ∈ low P j, (graphPairs P j).card := by
        apply sum_le_sum
        intro a ha
        exact (not_le.mp (mem_filter.mp ha).2).le
      _ = (low P j).card*(graphPairs P j).card := by simp [nsmul_eq_mul]
      _ ≤ P.card*(graphPairs P j).card := by
        apply Nat.mul_le_mul_right
        simpa using (card_le_univ (low P j))
  · have hP : P = ∅ := card_eq_zero.mp (by omega)
    subst P
    simp [low]

theorem high_half (P : Finset G) (j : ℕ) :
    (graphPairs P j).card ≤ 2*(∑ a ∈ high P j, (neighbors P j a).card) := by
  have h := row_partition P j
  have l := low_half P j
  omega

/-- The original fixed-first-slot ceiling applies without replacing
any endpoint, including when the retained band has repeated differences. -/
theorem high_count (P : Finset G) (j : ℕ) (T : ℝ)
    (hT : ∀ a : ↥P, ((firstQuadruples P a).card : ℝ) ≤ T) :
    (2:ℝ)^j * (graphPairs P j).card ≤ 2*T*(high P j).card := by
  have hhalf : ((graphPairs P j).card : ℝ) ≤
      2*(∑ a ∈ high P j, ((neighbors P j a).card : ℝ)) := by
    exact_mod_cast high_half P j
  have hsum : (2:ℝ)^j * (∑ a ∈ high P j, ((neighbors P j a).card : ℝ)) ≤
      (high P j).card*T := by
    rw [mul_sum]
    calc
      _ ≤ ∑ _a ∈ high P j, T := by
        apply sum_le_sum
        intro a _
        have hrow : (2:ℝ)^j * (neighbors P j a).card ≤ (firstQuadruples P a).card := by
          exact_mod_cast row_degree_bound P j a
        exact hrow.trans (hT a)
      _ = _ := by simp [nsmul_eq_mul]
  calc
    _ ≤ (2:ℝ)^j*(2*(∑ a ∈ high P j, ((neighbors P j a).card : ℝ))) :=
      mul_le_mul_of_nonneg_left hhalf (by positivity)
    _ = 2*((2:ℝ)^j*(∑ a ∈ high P j, ((neighbors P j a).card : ℝ))) := by ring
    _ ≤ 2*((high P j).card*T) := mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ = _ := by ring

/-- On the selected band, large energy forces both many anchors and
a lower degree at each such anchor. The logarithmic bucket count is
explicit; all inequalities are division-free. -/
theorem popular_high_anchors (P : Finset G) (T : ℝ)
    (hT : ∀ a : ↥P, ((firstQuadruples P a).card : ℝ) ≤ T) :
    ∃ j ∈ range (bucketCount P),
      ((collisions P 2).card : ℝ) ≤
        4*(bucketCount P : ℝ)*T*(high P j).card ∧
      ∀ a ∈ high P j, (collisions P 2).card ≤
        bucketCount P*2^(j+1)*(2*P.card*(neighbors P j a).card) := by
  obtain ⟨j,hj,_,hE⟩ := popular_band P
  refine ⟨j,hj,?_,?_⟩
  · have hE' : ((collisions P 2).card : ℝ) ≤
          (bucketCount P : ℝ)*(2:ℝ)^(j+1)*(graphPairs P j).card := by
        exact_mod_cast hE
    have hH := high_count P j T hT
    calc
      _ ≤ _ := hE'
      _ = 2*(bucketCount P : ℝ)*((2:ℝ)^j*(graphPairs P j).card) := by rw [pow_succ]; ring
      _ ≤ 2*(bucketCount P : ℝ)*(2*T*(high P j).card) :=
        mul_le_mul_of_nonneg_left hH (by positivity)
      _ = _ := by ring
  · intro a ha
    exact hE.trans (Nat.mul_le_mul_left _ (high_row P j a ha))

/-- Source-form adapter: the retained-spectrum ceiling counts exactly
the same original collisions as the first-address filter. -/
theorem source_ceiling_bridge (P : Finset G) (T : ℝ)
    (hT : ∀ x ∈ P, (((collisions P 2).filter
      fun z => (z.1 0:G)=x).card : ℝ) ≤ T) :
    ∃ j ∈ range (bucketCount P),
      ((collisions P 2).card : ℝ) ≤
        4*(bucketCount P : ℝ)*T*(high P j).card ∧
      ∀ a ∈ high P j, (collisions P 2).card ≤
        bucketCount P*2^(j+1)*(2*P.card*(neighbors P j a).card) :=
  popular_high_anchors P T (fun a => hT (a:G) a.property)

#print axioms source_ceiling_bridge
#print axioms row_partition
#print axioms low_half
#print axioms high_half
#print axioms high_count
#print axioms popular_high_anchors
end SpectrumPopularAnchors

import SetspaceResidueSubsetMinimum

namespace SignalY.SetspaceResidueDecoded
open SignalY.SetspaceResidueSubset SignalY.SetspaceResidueSubsetMinimum
open SignalY.SetspaceFieldFiberBinding SignalY.SetspaceDivisorCharacter
open SignalY.SetspaceMasterFiberBundle SignalY.SetspaceMasterInfinite
open SignalY.SetspaceMasterTrace SignalY.SetspaceMasterComplete

noncomputable def decodedIndex (S : Finset ℕ) (r : ℕ) : ℕ :=
  (decode S (subsetMinimum S) r).getD 0

theorem decoded_index_exact (S : Finset ℕ) (a : ℕ) (ha : a ∈ S) :
    decodedIndex S (a % 3^(subsetMinimum S)) = a := by
  unfold decodedIndex
  rw [subset_minimum_decode S a ha]
  rfl

theorem decoded_character (n : ℕ) (z : ℂ) :
    (∑ d ∈ n.divisors, weight n
      (decodedIndex n.divisors (d % 3^(subsetMinimum n.divisors))) z) =
      character n z := by
  unfold character
  apply Finset.sum_congr rfl
  intro d hd
  rw [decoded_index_exact _ _ hd]

theorem decoded_observation (n d : ℕ) (hd : d ∈ depths n)
    (u v : ℝ) (z : ℂ) :
    observation n (decodedIndex (depths n) (d % 3^(subsetMinimum (depths n)))) u v z =
      observation n d u v z := by
  rw [decoded_index_exact _ _ hd]

noncomputable def decodedTerm (n : ℕ) (u v : ℝ) (w z : ℂ) : ℂ × ℂ × ℂ :=
  power (n+1) (-w) •
    (∑ d ∈ depths (n+1), observation (n+1)
      (decodedIndex (depths (n+1)) (d % 3^(subsetMinimum (depths (n+1))))) u v z)

theorem decoded_term_exact (n : ℕ) (u v : ℝ) (w z : ℂ) :
    decodedTerm n u v w z = term n u v w z := by
  have he : (∑ d ∈ depths (n+1), observation (n+1)
      (decodedIndex (depths (n+1)) (d % 3^(subsetMinimum (depths (n+1))))) u v z) =
      ∑ d ∈ depths (n+1), observation (n+1) d u v z :=
    Finset.sum_congr rfl (fun d hd => decoded_observation (n+1) d hd u v z)
  unfold decodedTerm term
  rw [he]

noncomputable def decodedMaster (u v : ℝ) (w z : ℂ) : ℂ × ℂ × ℂ :=
  ∑' n : ℕ, decodedTerm n u v w z

theorem decoded_master_exact (u v : ℝ) (w z : ℂ) :
    decodedMaster u v w z = master u v w z := by
  unfold decodedMaster master
  simp_rw [decoded_term_exact]

theorem decoded_master_summable (u v : ℝ) (hu : -1 ≤ u ∧ u ≤ 1)
    (w z : ℂ) (h : 1 + |z.re| < w.re) :
    Summable (fun n : ℕ => decodedTerm n u v w z) := by
  simp_rw [decoded_term_exact]
  exact master_summable u v hu w z h

#print axioms decoded_index_exact
#print axioms decoded_character
#print axioms decoded_observation
#print axioms decoded_term_exact
#print axioms decoded_master_exact
#print axioms decoded_master_summable
theorem decoded_master_identity (u v : ℝ) (hu : -1 ≤ u ∧ u ≤ 1)
    (w z : ℂ) (h : 1 + |z.re| < w.re) :
    decodedMaster u v w z =
      ((∑' n : ℕ, (field (n+1) u v : ℂ) * power (n+1) (-w)),
       riemannZeta w + ∑' d : ℕ, power (2^(d+1)-1) (-w),
       riemannZeta (w-z) * riemannZeta (w+z)) := by
  rw [decoded_master_exact]
  exact master_identity u v hu w z h

theorem decoded_invalid (S : Finset ℕ) (r : ℕ)
    (h : ¬ ∃ a ∈ S, a % 3^(subsetMinimum S) = r) :
    decode S (subsetMinimum S) r = none :=
  decode_absent S _ r h

#print axioms decoded_master_identity
#print axioms decoded_invalid
end SignalY.SetspaceResidueDecoded
import SetspaceResidueMinimum
import SetspaceResidueSubset

namespace SignalY.SetspaceResidueSubsetMinimum
open SignalY.SetspaceResidueSubset
open SignalY.SetspaceFieldFiberBinding

local instance (S : Finset ℕ) : DecidablePred (Separates S) :=
  fun k => by
    unfold Separates
    infer_instance

theorem subset_resolution_exists (S : Finset ℕ) : ∃ k, Separates S k := by
  classical
  let n := S.sup id
  refine ⟨SignalY.SetspaceResidueMinimum.minimum n, ?_⟩
  apply separates_of_bound S n
  · intro a ha
    exact Finset.le_sup (f := id) ha
  · exact SignalY.SetspaceResidueMinimum.minimum_sufficient n

noncomputable def subsetMinimum (S : Finset ℕ) : ℕ :=
  Nat.find (subset_resolution_exists S)

theorem subset_minimum_separates (S : Finset ℕ) :
    Separates S (subsetMinimum S) :=
  Nat.find_spec (subset_resolution_exists S)

theorem subset_minimum_le (S : Finset ℕ) (k : ℕ) (hk : Separates S k) :
    subsetMinimum S ≤ k :=
  Nat.find_min' (subset_resolution_exists S) hk

theorem subset_minimum_decode (S : Finset ℕ) (a : ℕ) (ha : a ∈ S) :
    decode S (subsetMinimum S) (a % 3^(subsetMinimum S)) = some a :=
  decode_exact S _ (subset_minimum_separates S) a ha

theorem divisor_minimum_bound (n : ℕ) (hn : 0 < n) :
    subsetMinimum n.divisors ≤ SignalY.SetspaceResidueMinimum.minimum n :=
  subset_minimum_le _ _ (divisor_separates n _ hn
    (SignalY.SetspaceResidueMinimum.minimum_sufficient n))

theorem depth_minimum_bound (n : ℕ) :
    subsetMinimum (depths n) ≤ SignalY.SetspaceResidueMinimum.minimum n :=
  subset_minimum_le _ _ (depth_separates n _
    (SignalY.SetspaceResidueMinimum.minimum_sufficient n))

theorem below_subset_minimum_collision (S : Finset ℕ) (k : ℕ)
    (hk : k < subsetMinimum S) :
    ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ a % 3^k = b % 3^k := by
  classical
  by_contra h
  have hs : Separates S k := by
    intro a ha b hb he
    by_contra hab
    exact h ⟨a,ha,b,hb,hab,he⟩
  have hm := subset_minimum_le S k hs
  omega

#print axioms subset_resolution_exists
#print axioms subset_minimum_separates
#print axioms subset_minimum_le
#print axioms subset_minimum_decode
#print axioms divisor_minimum_bound
#print axioms depth_minimum_bound
#print axioms below_subset_minimum_collision
end SignalY.SetspaceResidueSubsetMinimum
import SetspacePrimeBinding
import Mathlib.Algebra.BigOperators.Group.List.Basic
namespace SignalY.SetspacePrimeOrdered
open SignalY.SetspacePrimeBinding SignalY.SetspaceExponent
theorem ordered_length (n : ℕ) : (coordinates n).length = n.primeFactors.card := by
  simp [coordinates]
theorem ordered_eval (n : ℕ) (hn : n ≠ 0) : eval (coordinates n) = n := by
  rw [eval_product]
  simp only [coordinates,List.map_map,Function.comp_apply]
  change ((n.primeFactors.sort).map (fun p => p ^ n.factorization p)).prod = n
  rw [← Multiset.prod_coe, ← Multiset.map_coe, Finset.sort_eq]
  exact factorization_exact n hn
#print axioms ordered_length
#print axioms ordered_eval
end SignalY.SetspacePrimeOrdered

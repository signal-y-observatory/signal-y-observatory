import SetspacePrimeField
namespace SignalY.SetspacePrimitiveCard
open SignalY.SetspaceFieldFiberBinding SignalY.SetspacePrimeField
abbrev Fiber (n : ℕ) := {d : ℕ // d ∈ depths n}
abbrev Primitive (n : ℕ) :=
  Fiber n ⊕ ((Fiber n × Fin (count n)) ⊕ (Fin (count n) ⊕ Fiber n))
theorem primitive_card (n : ℕ) :
    Fintype.card (Primitive n) =
      2 * SetspaceMultiplicityTrace.multiplicity n +
      (SetspaceMultiplicityTrace.multiplicity n + 1) * n.primeFactors.card := by
  simp only [Primitive, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    Fiber, Fintype.card_coe, exact_card, count_exact]
  ring
#print axioms primitive_card
end SignalY.SetspacePrimitiveCard

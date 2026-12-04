import SetspaceResidueDictionaryGuard

namespace SignalY.SetspaceResidueDictionaryMaster
open SignalY.SetspaceResidueSubset SignalY.SetspaceResidueSubsetMinimum
open SignalY.SetspaceResidueMachine SignalY.SetspaceResidueDictionary
open SignalY.SetspaceResidueDecoded
open SignalY.SetspaceFieldFiberBinding SignalY.SetspaceDivisorCharacter
open SignalY.SetspaceMasterFiberBundle SignalY.SetspaceMasterInfinite
open SignalY.SetspaceMasterTrace SignalY.SetspaceMasterComplete

def dictionaryIndex (xs : List ℕ) (r : ℕ) : ℕ :=
  (machineDictionary xs r).getD 0

theorem dictionary_index_equiv (xs : List ℕ) (hx : U64Carrier xs) (r : ℕ) :
    dictionaryIndex xs r = decodedIndex xs.toFinset r := by
  unfold dictionaryIndex decodedIndex
  rw [machine_dictionary_exact xs hx]

theorem dictionary_index_exact (xs : List ℕ) (hx : U64Carrier xs)
    (a : ℕ) (ha : a ∈ xs) :
    dictionaryIndex xs (a % 3^(subsetMinimum xs.toFinset)) = a := by
  rw [dictionary_index_equiv xs hx]
  exact decoded_index_exact _ _ (by simpa using ha)

theorem dictionary_character (n : ℕ) (xs : List ℕ)
    (hx : U64Carrier xs) (hs : xs.toFinset = n.divisors) (z : ℂ) :
    (∑ d ∈ n.divisors, weight n
      (dictionaryIndex xs (d % 3^(subsetMinimum xs.toFinset))) z) =
      character n z := by
  unfold character
  apply Finset.sum_congr rfl
  intro d hd
  rw [dictionary_index_exact xs hx d (by
    have hm : d ∈ xs.toFinset := hs.symm ▸ hd
    simpa using hm)]

noncomputable def dictionaryTerm (xs : List ℕ) (n : ℕ)
    (u v : ℝ) (w z : ℂ) : ℂ × ℂ × ℂ :=
  power (n+1) (-w) •
    (∑ d ∈ depths (n+1), observation (n+1)
      (dictionaryIndex xs (d % 3^(subsetMinimum xs.toFinset))) u v z)

theorem dictionary_term_exact (xs : List ℕ) (hx : U64Carrier xs)
    (n : ℕ) (hs : xs.toFinset = depths (n+1))
    (u v : ℝ) (w z : ℂ) :
    dictionaryTerm xs n u v w z = term n u v w z := by
  have he : (∑ d ∈ depths (n+1), observation (n+1)
      (dictionaryIndex xs (d % 3^(subsetMinimum xs.toFinset))) u v z) =
      ∑ d ∈ depths (n+1), observation (n+1) d u v z := by
    apply Finset.sum_congr rfl
    intro d hd
    rw [dictionary_index_exact xs hx d (by
      have hm : d ∈ xs.toFinset := hs.symm ▸ hd
      simpa using hm)]
  unfold dictionaryTerm term
  rw [he]

theorem dictionary_finite_master (carriers : ℕ → List ℕ) (N : ℕ)
    (hx : ∀ n < N, U64Carrier (carriers n))
    (hs : ∀ n < N, (carriers n).toFinset = depths (n+1))
    (u v : ℝ) (w z : ℂ) :
    (∑ n ∈ Finset.range N, dictionaryTerm (carriers n) n u v w z) =
    ∑ n ∈ Finset.range N, term n u v w z := by
  apply Finset.sum_congr rfl
  intro n hn
  have h := Finset.mem_range.mp hn
  exact dictionary_term_exact _ (hx n h) n (hs n h) u v w z

#print axioms dictionary_index_equiv
#print axioms dictionary_index_exact
#print axioms dictionary_character
#print axioms dictionary_term_exact
#print axioms dictionary_finite_master
end SignalY.SetspaceResidueDictionaryMaster
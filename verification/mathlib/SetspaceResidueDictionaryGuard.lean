import SetspaceResidueDictionary

namespace SignalY.SetspaceResidueDictionaryGuard
open SignalY.SetspaceResidueSubset SignalY.SetspaceResidueSubsetMinimum
open SignalY.SetspaceResidueExecutable SignalY.SetspaceResidueMachine
open SignalY.SetspaceResidueDictionary

def guardedEncode (xs : List ℕ) (a : ℕ) : Option ℕ :=
  (machineMinimum xs).bind fun k =>
    let r := a % 3^k
    if lookup (dictionary xs k) r == some a then some r else none

theorem dictionary_lookup_member (xs : List ℕ) (k r a : ℕ)
    (h : lookup (dictionary xs k) r = some a) :
    a ∈ xs ∧ a % 3^k = r := by
  rw [lookup_dictionary] at h
  exact searchDecode_sound xs k r a h

theorem guarded_encode_exact (xs : List ℕ) (hx : U64Carrier xs)
    (a : ℕ) (ha : a ∈ xs) :
    guardedEncode xs a = some (a % 3^(subsetMinimum xs.toFinset)) := by
  unfold guardedEncode
  rw [machine_minimum_exact xs hx]
  change (if lookup (dictionary xs (subsetMinimum xs.toFinset))
    (a % 3^(subsetMinimum xs.toFinset)) == some a then
      some (a % 3^(subsetMinimum xs.toFinset)) else none) = _
  rw [lookup_dictionary, searchDecode_exact xs _ a ha (subset_minimum_separates _)]
  simp

theorem guarded_encode_nonmember (xs : List ℕ) (hx : U64Carrier xs)
    (a : ℕ) (ha : a ∉ xs) :
    guardedEncode xs a = none := by
  unfold guardedEncode
  rw [machine_minimum_exact xs hx]
  change (if lookup (dictionary xs (subsetMinimum xs.toFinset))
    (a % 3^(subsetMinimum xs.toFinset)) == some a then
      some (a % 3^(subsetMinimum xs.toFinset)) else none) = none
  have hn : lookup (dictionary xs (subsetMinimum xs.toFinset))
      (a % 3^(subsetMinimum xs.toFinset)) ≠ some a := by
    intro h
    exact ha (dictionary_lookup_member xs _ _ a h).1
  simp [hn]

theorem guarded_roundtrip (xs : List ℕ) (hx : U64Carrier xs)
    (a : ℕ) (ha : a ∈ xs) :
    (guardedEncode xs a).bind (machineDictionary xs) = some a := by
  rw [guarded_encode_exact xs hx a ha]
  change machineDictionary xs (a % 3^(subsetMinimum xs.toFinset)) = some a
  rw [machine_dictionary_equiv]
  exact machine_roundtrip xs hx a ha

#print axioms dictionary_lookup_member
#print axioms guarded_encode_exact
#print axioms guarded_encode_nonmember
#print axioms guarded_roundtrip
end SignalY.SetspaceResidueDictionaryGuard
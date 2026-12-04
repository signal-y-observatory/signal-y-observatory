import SetspaceResidueSearch
import SetspaceResidueDecoded

namespace SignalY.SetspaceResidueMachine
open SignalY.SetspaceResidueSubset SignalY.SetspaceResidueSubsetMinimum
open SignalY.SetspaceResidueExecutable SignalY.SetspaceResidueSearch

def U64Carrier (xs : List ℕ) : Prop := ∀ a ∈ xs, a < 2^64

theorem ternary_boundary : 3^40 < (2:ℕ)^64 ∧ (2:ℕ)^64 < 3^41 := by
  constructor <;> decide

theorem modulus_fits_u128 (k : ℕ) (hk : k ≤ 41) :
    (3:ℕ)^k < 2^128 := by
  calc
    (3:ℕ)^k ≤ 3^41 := Nat.pow_le_pow_right (by decide) hk
    _ < 2^128 := by decide

theorem residue_fits_u64 (a k : ℕ) (ha : a < 2^64) :
    a % 3^k < 2^64 :=
  lt_of_le_of_lt (Nat.mod_le _ _) ha

theorem machine_minimum_bound (xs : List ℕ) (hx : U64Carrier xs) :
    subsetMinimum xs.toFinset ≤ 41 := by
  apply subset_minimum_le
  apply separates_of_bound _ (2^64)
  · intro a ha
    exact Nat.le_of_lt (hx a (by simpa using ha))
  · exact ternary_boundary.2

def machineMinimum (xs : List ℕ) : Option ℕ :=
  minimumSearch xs 41

theorem machine_minimum_exact (xs : List ℕ) (hx : U64Carrier xs) :
    machineMinimum xs = some (subsetMinimum xs.toFinset) :=
  minimumSearch_exact xs 41 (machine_minimum_bound xs hx)

def machineDecode (xs : List ℕ) (r : ℕ) : Option ℕ :=
  (machineMinimum xs).bind (fun k => searchDecode xs k r)

theorem machine_decode_equiv (xs : List ℕ) (hx : U64Carrier xs) (r : ℕ) :
    machineDecode xs r = decode xs.toFinset (subsetMinimum xs.toFinset) r := by
  unfold machineDecode
  rw [machine_minimum_exact xs hx]
  change searchDecode xs (subsetMinimum xs.toFinset) r = _
  exact searchDecode_equiv xs _ r (subset_minimum_separates _)

theorem machine_roundtrip (xs : List ℕ) (hx : U64Carrier xs)
    (a : ℕ) (ha : a ∈ xs) :
    machineDecode xs (a % 3^(subsetMinimum xs.toFinset)) = some a := by
  rw [machine_decode_equiv xs hx]
  exact subset_minimum_decode _ a (by simpa using ha)

theorem machine_invalid (xs : List ℕ) (hx : U64Carrier xs) (r : ℕ)
    (hr : ¬ ∃ a ∈ xs, a % 3^(subsetMinimum xs.toFinset) = r) :
    machineDecode xs r = none := by
  rw [machine_decode_equiv xs hx]
  apply decode_absent
  intro ⟨a,ha,he⟩
  exact hr ⟨a,by simpa using ha,he⟩

#print axioms ternary_boundary
#print axioms modulus_fits_u128
#print axioms residue_fits_u64
#print axioms machine_minimum_bound
#print axioms machine_minimum_exact
#print axioms machine_decode_equiv
#print axioms machine_roundtrip
#print axioms machine_invalid
end SignalY.SetspaceResidueMachine
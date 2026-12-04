import SetspaceResidueExecutable

namespace SignalY.SetspaceResidueSearch
open SignalY.SetspaceResidueSubset SignalY.SetspaceResidueSubsetMinimum

def separatesBool (xs : List ℕ) (k : ℕ) : Bool :=
  xs.all (fun a => xs.all (fun b => (a % 3^k != b % 3^k) || (a == b)))

theorem separatesBool_spec (xs : List ℕ) (k : ℕ) :
    separatesBool xs k = true ↔ Separates xs.toFinset k := by
  simp [separatesBool, Separates, List.all_eq_true]
  constructor
  · intro h a ha b hb he
    have hh := h a ha b hb
    simpa [he] using hh
  · intro h a ha b hb
    by_cases he : a % 3^k = b % 3^k
    · simp [h a ha b hb he]
    · simp [he]

def minimumSearch (xs : List ℕ) (fuel : ℕ) : Option ℕ :=
  (List.range (fuel+1)).find? (separatesBool xs)

theorem minimumSearch_sound (xs : List ℕ) (fuel k : ℕ)
    (h : minimumSearch xs fuel = some k) :
    k ≤ fuel ∧ Separates xs.toFinset k := by
  have hm := List.mem_of_find?_eq_some h
  have hp := List.find?_some h
  exact ⟨by simpa using hm, (separatesBool_spec xs k).1 hp⟩

theorem minimumSearch_exact (xs : List ℕ) (fuel : ℕ)
    (hf : subsetMinimum xs.toFinset ≤ fuel) :
    minimumSearch xs fuel = some (subsetMinimum xs.toFinset) := by
  let m := subsetMinimum xs.toFinset
  have hs : separatesBool xs m = true :=
    (separatesBool_spec xs m).2 (subset_minimum_separates _)
  have hm : m ∈ List.range (fuel+1) := List.mem_range.mpr (by omega)
  have he : minimumSearch xs fuel ≠ none := by
    intro hn
    have hh := List.find?_eq_none.mp hn
    simpa [hs] using hh m hm
  cases hk : minimumSearch xs fuel with
  | none => exact False.elim (he hk)
  | some k =>
    have hmin := subset_minimum_le _ _ (minimumSearch_sound xs fuel k hk).2
    have hle : k ≤ m := by
      by_contra hn
      have hlt : m < k := by omega
      have hb := List.find?_eq_some_iff_getElem.mp hk
      obtain ⟨hp, i, hi, hv, hprev⟩ := hb
      have hik : i = k := by simpa using hv
      subst i
      have hfalse := hprev m (by omega)
      simpa [hs] using hfalse
    have heq : k = m := by omega
    simp [heq, m]

#print axioms separatesBool_spec
#print axioms minimumSearch_sound
#print axioms minimumSearch_exact
end SignalY.SetspaceResidueSearch
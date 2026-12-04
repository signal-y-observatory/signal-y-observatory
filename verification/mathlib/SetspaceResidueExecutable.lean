import SetspaceResidueSubsetMinimum

namespace SignalY.SetspaceResidueExecutable
open SignalY.SetspaceResidueSubset SignalY.SetspaceResidueSubsetMinimum

def searchDecode (xs : List ℕ) (k r : ℕ) : Option ℕ :=
  xs.find? (fun a => a % 3^k == r)

theorem searchDecode_sound (xs : List ℕ) (k r a : ℕ)
    (h : searchDecode xs k r = some a) :
    a ∈ xs ∧ a % 3^k = r := by
  induction xs with
  | nil => simp [searchDecode] at h
  | cons b bs ih =>
    simp only [searchDecode, List.find?_cons] at h
    split at h
    · rename_i hb
      have he : b = a := Option.some.inj h
      subst a
      exact ⟨by simp, by simpa using hb⟩
    · have hh := ih h
      exact ⟨by simp [hh.1], hh.2⟩

theorem searchDecode_none (xs : List ℕ) (k r : ℕ) :
    searchDecode xs k r = none ↔ ¬ ∃ a ∈ xs, a % 3^k = r := by
  induction xs with
  | nil => simp [searchDecode]
  | cons b bs ih =>
    by_cases hb : b % 3^k = r
    · simp [searchDecode, hb]
    · simp [searchDecode] at ih; simp [searchDecode, hb, ih]

theorem searchDecode_exact (xs : List ℕ) (k a : ℕ)
    (ha : a ∈ xs) (hk : Separates xs.toFinset k) :
    searchDecode xs k (a % 3^k) = some a := by
  cases he : searchDecode xs k (a % 3^k) with
  | none => exact False.elim ((searchDecode_none xs k _).1 he ⟨a,ha,rfl⟩)
  | some b =>
    obtain ⟨hb,hr⟩ := searchDecode_sound xs k _ b he
    have hab := hk b (by simpa using hb) a (by simpa using ha) hr
    simp [hab]

theorem searchDecode_equiv (xs : List ℕ) (k r : ℕ)
    (hk : Separates xs.toFinset k) :
    searchDecode xs k r = decode xs.toFinset k r := by
  cases he : searchDecode xs k r with
  | none =>
    symm
    apply decode_absent
    intro ⟨a,ha,hr⟩
    exact (searchDecode_none xs k r).1 he ⟨a,by simpa using ha,hr⟩
  | some a =>
    obtain ⟨ha,hr⟩ := searchDecode_sound xs k r a he
    rw [← hr, decode_exact _ k hk a (by simpa using ha)]

#print axioms searchDecode_sound
#print axioms searchDecode_none
#print axioms searchDecode_exact
#print axioms searchDecode_equiv
end SignalY.SetspaceResidueExecutable
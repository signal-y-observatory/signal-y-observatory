import SetspaceResidueMachine

namespace SignalY.SetspaceResidueDictionary
open SignalY.SetspaceResidueSubset SignalY.SetspaceResidueSubsetMinimum
open SignalY.SetspaceResidueExecutable SignalY.SetspaceResidueMachine

def dictionary (xs : List ℕ) (k : ℕ) : List (ℕ × ℕ) :=
  xs.map (fun a => (a % 3^k, a))

def lookup (ds : List (ℕ × ℕ)) (r : ℕ) : Option ℕ :=
  (ds.find? (fun p => p.1 == r)).map Prod.snd

theorem lookup_dictionary (xs : List ℕ) (k r : ℕ) :
    lookup (dictionary xs k) r = searchDecode xs k r := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    by_cases h : a % 3^k = r
    · simp [lookup, dictionary, searchDecode, h]
    · simp [lookup, dictionary, searchDecode, h] at ih ⊢
      exact ih

theorem dictionary_functional (xs : List ℕ) (k r a b : ℕ)
    (hk : Separates xs.toFinset k)
    (ha : (r,a) ∈ dictionary xs k)
    (hb : (r,b) ∈ dictionary xs k) : a = b := by
  obtain ⟨x,hx,he⟩ := List.mem_map.mp ha
  obtain ⟨y,hy,hf⟩ := List.mem_map.mp hb
  have hxa : x = a := congrArg Prod.snd he
  have hyb : y = b := congrArg Prod.snd hf
  subst x
  subst y
  exact hk a (by simpa using hx) b (by simpa using hy)
    ((congrArg Prod.fst he).trans (congrArg Prod.fst hf).symm)

theorem dictionary_exact (xs : List ℕ) (k r : ℕ)
    (hk : Separates xs.toFinset k) :
    lookup (dictionary xs k) r = decode xs.toFinset k r := by
  rw [lookup_dictionary, searchDecode_equiv xs k r hk]

def machineDictionary (xs : List ℕ) (r : ℕ) : Option ℕ :=
  (machineMinimum xs).bind (fun k => lookup (dictionary xs k) r)

theorem machine_dictionary_equiv (xs : List ℕ) (r : ℕ) :
    machineDictionary xs r = machineDecode xs r := by
  unfold machineDictionary machineDecode
  cases machineMinimum xs with
  | none => rfl
  | some k => exact lookup_dictionary xs k r

theorem machine_dictionary_exact (xs : List ℕ) (hx : U64Carrier xs) (r : ℕ) :
    machineDictionary xs r = decode xs.toFinset (subsetMinimum xs.toFinset) r := by
  rw [machine_dictionary_equiv, machine_decode_equiv xs hx]

#print axioms lookup_dictionary
#print axioms dictionary_functional
#print axioms dictionary_exact
#print axioms machine_dictionary_equiv
#print axioms machine_dictionary_exact
end SignalY.SetspaceResidueDictionary
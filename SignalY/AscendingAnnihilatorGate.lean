import Init

/- A coefficientwise ideal in the manuscript supplies these exact-stage
conditions on each row coefficient. This module does not assume a quotient
center theorem or identify a group commutator with a Lie commutator. -/
namespace SignalY.AscendingAnnihilatorGate

theorem elementary_return_positions {n : Nat} {i j u v : Fin n}
    (hij : i ≠ j) (hju : j = u) (_hvi : v = i) :
    (i, v) ≠ (u, j) := by
  intro h
  exact hij ((congrArg Prod.fst h).trans hju.symm)

def coefficient {ι : Type} [DecidableEq ι] (slot : ι) (x : Int) (k : ι) : Int :=
  if k = slot then x else 0

theorem isolated_products_iff {ι : Type} [DecidableEq ι]
    (P : ι → Int → Prop) (hzero : ∀ k, P k 0)
    (hneg : ∀ k x, P k (-x) ↔ P k x)
    (left right : ι) (hsep : left ≠ right) (x y : Int) :
    (∀ k, P k (coefficient left x k - coefficient right y k)) ↔
    (P left x ∧ P right y) := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · simpa [coefficient, hsep] using h left
    · have hr : P right (-y) := by
        simpa [coefficient, Ne.symm hsep] using h right
      exact (hneg right y).mp hr
  · intro h k
    by_cases hl : k = left
    · subst k
      simpa [coefficient, hsep] using h.1
    · by_cases hr : k = right
      · subst k
        simpa [coefficient, hl] using (hneg right y).mpr h.2
      · simpa [coefficient, hl, hr] using hzero k

theorem isolated_elementary_return_iff {n : Nat}
    (P : (Fin n × Fin n) → Int → Prop)
    (hzero : ∀ k, P k 0)
    (hneg : ∀ k x, P k (-x) ↔ P k x)
    (i j : Fin n) (hij : i ≠ j) (x y : Int) :
    (∀ k, P k (coefficient (i,i) x k - coefficient (j,j) y k)) ↔
    (P (i,i) x ∧ P (j,j) y) :=
  isolated_products_iff P hzero hneg (i,i) (j,j)
    (elementary_return_positions hij rfl rfl) x y

/- The three possible nonzero-support configurations for an elementary
product pair: left only, right only, or disjoint return slots.
'none/none' is the zero pair. -/
def admit {ι : Type} (P : ι → Int → Prop) : Option (ι × Int) → Prop
  | none => True
  | some (k,x) => P k x

def eval {ι : Type} [DecidableEq ι] : Option (ι × Int) → ι → Int
  | none => fun _ => 0
  | some (k,x) => coefficient k x

def disjoint {ι : Type} (l r : Option (ι × Int)) : Prop :=
  ∀ a x b y, l = some (a,x) → r = some (b,y) → a ≠ b

theorem offdiag_exact_test_iff {ι : Type} [DecidableEq ι]
    (P : ι → Int → Prop) (hzero : ∀ k, P k 0)
    (hneg : ∀ k x, P k (-x) ↔ P k x)
    (l r : Option (ι × Int)) (hd : disjoint l r) :
    (∀ k, P k (eval l k - eval r k)) ↔ (admit P l ∧ admit P r) := by
  cases l with
  | none =>
    cases r with
    | none => simp [eval, admit, hzero]
    | some p =>
      rcases p with ⟨j,y⟩
      constructor
      · intro h
        refine ⟨trivial, (hneg j y).mp ?_⟩
        simpa [eval, coefficient] using h j
      · intro h k
        by_cases hk : k = j
        · subst k
          simpa [eval, coefficient] using (hneg j y).mpr h.2
        · simpa [eval, coefficient, hk] using hzero k
  | some p =>
    rcases p with ⟨i,x⟩
    cases r with
    | none =>
      constructor
      · intro h
        refine ⟨?_, trivial⟩
        simpa [eval, coefficient, admit] using h i
      · intro h k
        by_cases hk : k = i
        · subst k
          simpa [eval, coefficient, admit] using h.1
        · simpa [eval, coefficient, hk] using hzero k
    | some p =>
      rcases p with ⟨j,y⟩
      exact isolated_products_iff P hzero hneg i j (hd i x j y rfl rfl) x y

theorem family_offdiag_exact_test_iff {ι τ : Type} [DecidableEq ι]
    (P : ι → Int → Prop) (hzero : ∀ k, P k 0)
    (hneg : ∀ k x, P k (-x) ↔ P k x)
    (L R : τ → Option (ι × Int)) (hd : ∀ t, disjoint (L t) (R t)) :
    (∀ t k, P k (eval (L t) k - eval (R t) k)) ↔
    (∀ t, admit P (L t) ∧ admit P (R t)) := by
  constructor
  · intro h t
    exact (offdiag_exact_test_iff P hzero hneg _ _ (hd t)).mp (h t)
  · intro h t
    exact (offdiag_exact_test_iff P hzero hneg _ _ (hd t)).mpr (h t)

#print axioms elementary_return_positions
#print axioms isolated_elementary_return_iff
#print axioms offdiag_exact_test_iff
#print axioms family_offdiag_exact_test_iff
end SignalY.AscendingAnnihilatorGate

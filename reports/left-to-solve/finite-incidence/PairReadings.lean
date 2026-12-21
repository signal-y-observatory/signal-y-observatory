import Mathlib.Logic.Function.Basic

namespace SignalY.FiniteIncidence

def RowColumnReading {α ι : Type*} (L : ι → α → α → α) :
    Option (Option ι) → α × α → α
  | none, p => p.1
  | some none, p => p.2
  | some (some k), p => L k p.1 p.2

def PairRecovers {α κ : Type*} (read : κ → α × α → α) : Prop :=
  ∀ i j, i ≠ j → Function.Injective fun p => (read i p, read j p)

def IsLatinReading {α : Type*} (L : α → α → α) : Prop :=
  (∀ x, Function.Injective (L x)) ∧
  (∀ y, Function.Injective fun x => L x y)

private theorem swap_recovers {α : Type*} (f g : α × α → α)
    (h : Function.Injective fun p => (f p,g p)) :
    Function.Injective fun p => (g p,f p) := by
  intro p q hp
  apply h
  exact congrArg Prod.swap hp

/-- Keep row and column as explicit readings. No finite-field, cardinality,
or full-plane hypothesis is used in this equivalence. -/
theorem pairRecovers_iff {α ι : Type*} (L : ι → α → α → α) :
    PairRecovers (RowColumnReading L) ↔
      (∀ k, IsLatinReading (L k)) ∧
      (∀ i j, i ≠ j → Function.Injective fun p : α × α => (L i p.1 p.2,L j p.1 p.2)) := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro k
      constructor
      · intro x y z e
        have hr := h none (some (some k)) (by simp)
        exact congrArg Prod.snd (@hr (x,y) (x,z) (Prod.ext rfl e))
      · intro y x z e
        have hr := h (some none) (some (some k)) (by simp)
        exact congrArg Prod.fst (@hr (x,y) (z,y) (Prod.ext rfl e))
    · intro i j e
      exact h (some (some i)) (some (some j)) (by simpa using e)
  · rintro ⟨hL,hP⟩
    have hr (k : ι) : Function.Injective fun p : α × α => (p.1,L k p.1 p.2) := by
      rintro ⟨x,y⟩ ⟨z,v⟩ e
      have hx : x = z := congrArg Prod.fst e
      subst z
      have hy : y = v := (hL k).1 x (congrArg Prod.snd e)
      subst v
      rfl
    have hc (k : ι) : Function.Injective fun p : α × α => (p.2,L k p.1 p.2) := by
      rintro ⟨x,y⟩ ⟨z,v⟩ e
      have hy : y = v := congrArg Prod.fst e
      subst v
      have hx : x = z := (hL k).2 y (congrArg Prod.snd e)
      subst z
      rfl
    intro i j he
    cases i with
    | none =>
      cases j with
      | none => exact (he rfl).elim
      | some j =>
        cases j with
        | none => exact fun _ _ hp => hp
        | some k => exact hr k
    | some i =>
      cases i with
      | none =>
        cases j with
        | none => exact fun _ _ hp => congrArg Prod.swap hp
        | some j =>
          cases j with
          | none => exact (he rfl).elim
          | some k => exact hc k
      | some k =>
        cases j with
        | none => exact swap_recovers _ _ (hr k)
        | some j =>
          cases j with
          | none => exact swap_recovers _ _ (hc k)
          | some l => exact hP k l (fun h => he (congrArg (fun i : ι => some (some i)) h))

/-- The three-square goal is the same recovery condition with exactly
three square readings in addition to row and column. This is not existence. -/
theorem threeSquareReadings_iff :
    (∃ L : Fin 3 → Fin 10 → Fin 10 → Fin 10, PairRecovers (RowColumnReading L)) ↔
      ∃ L : Fin 3 → Fin 10 → Fin 10 → Fin 10,
      (∀ k, IsLatinReading (L k)) ∧
      ∀ i j, i ≠ j → Function.Injective fun p : Fin 10 × Fin 10 =>
        (L i p.1 p.2,L j p.1 p.2) := by
  constructor
  · rintro ⟨L,h⟩
    exact ⟨L,(pairRecovers_iff L).mp h⟩
  · rintro ⟨L,h⟩
    exact ⟨L,(pairRecovers_iff L).mpr h⟩

#print axioms pairRecovers_iff
#print axioms threeSquareReadings_iff

end SignalY.FiniteIncidence

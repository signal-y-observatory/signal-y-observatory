
import Lean
namespace DomainStructure
universe u v
structure Relation (α : Type u) where
  a : α
  b : α
  r : Nat
def Relation.map {α : Type u} {β : Type v} (f : α → β) (x : Relation α) : Relation β :=
  ⟨f x.a, f x.b, x.r⟩
theorem map_injective {α : Type u} {β : Type v} (f : α → β)
    (hf : ∀ a b, f a = f b → a = b) (x y : Relation α)
    (h : x.map f = y.map f) : x = y := by
  cases x with
  | mk a b r =>
    cases y with
    | mk c d s =>
      have ha : a = c := hf a c (congrArg Relation.a h)
      have hb : b = d := hf b d (congrArg Relation.b h)
      have hr : r = s := congrArg Relation.r h
      cases ha
      cases hb
      cases hr
      rfl
def Element := Fin 118
def atomicNumber (e : Element) : Nat := e.val + 1
theorem atomicNumber_bounds (e : Element) :
    1 ≤ atomicNumber e ∧ atomicNumber e ≤ 118 := by
  have h := e.isLt
  unfold atomicNumber
  omega
theorem atomicNumber_unique (a b : Element)
    (h : atomicNumber a = atomicNumber b) : a = b := by
  apply Fin.ext
  unfold atomicNumber at h
  omega
def embed (e : Element) : Fin 119 := ⟨e.val, by have h := e.isLt; omega⟩
theorem embed_unique (a b : Element) (h : embed a = embed b) : a = b := by
  apply Fin.ext
  exact congrArg (fun x : Fin 119 => x.val) h
theorem oldRelationsPreserved (a b : Relation Element)
    (h : a.map embed = b.map embed) : a = b :=
  map_injective embed embed_unique a b h
end DomainStructure

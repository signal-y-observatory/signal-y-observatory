import AuditOccurrenceTriple
namespace SignalY.Audit.Occurrence

inductive Shape where
  | empty
  | anchored (a : Int) (ds : List Int)
  deriving DecidableEq, Repr

def encodeShape : Occurrence → Shape
  | [] => .empty
  | a::xs => .anchored a (differences a xs)

def decodeShape : Shape → Occurrence
  | .empty => []
  | .anchored a ds => a::reconstructTail a ds

theorem shape_roundtrip (o : Occurrence) :
    decodeShape (encodeShape o)=o := by
  cases o with
  | nil => rfl
  | cons a xs => simp [encodeShape,decodeShape,reconstruct_differences]

theorem shape_inverse (s : Shape) :
    encodeShape (decodeShape s)=s := by
  cases s with
  | empty => rfl
  | anchored a ds => simp [encodeShape,decodeShape,differences_reconstruct]

theorem shape_injective : Function.Injective encodeShape := by
  intro x y e
  have h := congrArg decodeShape e
  simpa only [shape_roundtrip] using h

def encodeCarrier (h : Carrier) : List Shape := h.map encodeShape
def decodeCarrier (h : List Shape) : Carrier := h.map decodeShape

theorem carrier_roundtrip (h : Carrier) :
    decodeCarrier (encodeCarrier h)=h := by
  induction h with
  | nil => rfl
  | cons x xs ih =>
    change decodeShape (encodeShape x)::decodeCarrier (encodeCarrier xs)=x::xs
    rw [shape_roundtrip,ih]

theorem carrier_inverse (h : List Shape) :
    encodeCarrier (decodeCarrier h)=h := by
  induction h with
  | nil => rfl
  | cons x xs ih =>
    change encodeShape (decodeShape x)::encodeCarrier (decodeCarrier xs)=x::xs
    rw [shape_inverse,ih]

def shapeMultiplicity (s : Shape) : List Shape → Nat
  | [] => 0
  | x::xs => (if x=s then 1 else 0)+shapeMultiplicity s xs

theorem shape_multiplicity (o : Occurrence) (h : Carrier) :
    shapeMultiplicity (encodeShape o) (encodeCarrier h)=multiplicity o h := by
  induction h with
  | nil => rfl
  | cons x xs ih =>
    change (if encodeShape x=encodeShape o then 1 else 0)+shapeMultiplicity (encodeShape o) (encodeCarrier xs) =
      (if x=o then 1 else 0)+multiplicity o xs
    have e : encodeShape x=encodeShape o ↔ x=o :=
      ⟨fun h => shape_injective h,fun h => congrArg encodeShape h⟩
    rw [ih]
    simp [e]

theorem carrier_injective : Function.Injective encodeCarrier := by
  intro x y e
  have h := congrArg decodeCarrier e
  simpa only [carrier_roundtrip] using h

#print axioms shape_roundtrip
#print axioms shape_inverse
#print axioms carrier_roundtrip
#print axioms carrier_inverse
#print axioms shape_multiplicity
#print axioms carrier_injective
end SignalY.Audit.Occurrence
import Std

/-! Exact overlap witness from §2.3 of Devadoss, Harvey and Richter, arXiv:2608.30285v1.
The full ridge chain comes from the paper; this file checks its two endpoint readings. -/
namespace SignalY.Cell24Overlap

structure V3 where
  x : Int
  y : Int
  z : Int
  deriving Repr, DecidableEq

structure V4 where
  x : Int
  y : Int
  z : Int
  w : Int
  deriving Repr, DecidableEq

def sub3 (b a : V3) : V3 := ⟨b.x-a.x, b.y-a.y, b.z-a.z⟩
def sub4 (b a : V4) : V4 := ⟨b.x-a.x, b.y-a.y, b.z-a.z, b.w-a.w⟩
def add4 (a b : V4) : V4 := ⟨a.x+b.x, a.y+b.y, a.z+b.z, a.w+b.w⟩
def smul4 (k : Int) (a : V4) : V4 := ⟨k*a.x, k*a.y, k*a.z, k*a.w⟩
def smul3 (k : Int) (a : V3) : V3 := ⟨k*a.x, k*a.y, k*a.z⟩

def firstFacet : List V4 :=
  [⟨2,2,0,0⟩, ⟨-2,2,0,0⟩, ⟨0,2,2,0⟩,
   ⟨0,2,-2,0⟩, ⟨0,2,0,2⟩, ⟨0,2,0,-2⟩]

def firstChart (p : V4) : V3 :=
  ⟨-6*p.x-48*p.z-24*p.w, -48*p.x-6*p.z+24*p.w,
    24*p.x+216*p.y-24*p.z+42*p.w⟩

def weights : List Int := [1,108,14,6,113,1]
def denominator : Int := 243

def interiorNumerator : V4 :=
  (List.zipWith smul4 weights firstFacet).foldl add4 ⟨0,0,0,0⟩

def lastImages : List V3 :=
  [⟨41,20,140⟩, ⟨16,-8,133⟩, ⟨32,11,104⟩,
   ⟨4,25,148⟩, ⟨20,44,119⟩, ⟨-5,16,112⟩].map (smul3 4)

def reportedPoint : V3 := ⟨-20,64,448⟩

theorem endpoint_counts : firstFacet.length = 6 ∧ lastImages.length = 6 := by decide
theorem positive_weights : (weights.all fun x => decide (0 < x)) = true ∧
    weights.foldl Int.add 0 = denominator := by decide

theorem first_chart_keeps_transported_difference (a b : V4) :
    sub3 (firstChart b) (firstChart a) = firstChart (sub4 b a) := by
  cases a
  cases b
  simp [sub3, sub4, firstChart, V3.mk.injEq] <;> omega

theorem first_source_numerator : interiorNumerator = ⟨-214,486,16,224⟩ := by decide

/-- In x₂ = 2, the first facet's interior satisfies |x₁|+|x₃|+|x₄| < 2. -/
theorem strictly_inside_first_facet_scaled :
    interiorNumerator.y = 2*denominator ∧
    interiorNumerator.x.natAbs + interiorNumerator.z.natAbs + interiorNumerator.w.natAbs
      < 2*denominator.toNat := by decide

theorem exact_overlap :
    firstChart interiorNumerator = smul3 denominator reportedPoint ∧
    lastImages[5]? = some reportedPoint := by decide

inductive Source where
  | firstInterior | lastVertex
  deriving Repr, DecidableEq

def reading (s : Source) : V3 :=
  match s with
  | .firstInterior => firstChart interiorNumerator
  | .lastVertex => smul3 denominator (lastImages[5]?.getD ⟨0,0,0⟩)

def witness (s : Source) : Bool :=
  match s with
  | .firstInterior => false
  | .lastVertex => true

def recover (tag : Bool) : Source := if tag then .lastVertex else .firstInterior

theorem shared_reading : Source.firstInterior ≠ Source.lastVertex ∧
    reading .firstInterior = reading .lastVertex := by decide

theorem witness_recovers (s : Source) : recover (witness s) = s := by
  cases s <;> rfl

#print axioms first_chart_keeps_transported_difference
#print axioms strictly_inside_first_facet_scaled
#print axioms exact_overlap
#print axioms shared_reading
#print axioms witness_recovers

end SignalY.Cell24Overlap
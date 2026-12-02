import SignalY.SetspaceDivisor
namespace SignalY.SetspaceCentered
open SignalY.SetspaceExponent
def center (A a : Nat) : Int := 2 * (a : Int) - (A : Int)
def reflect (A a : Nat) := A-a
theorem center_injective (A a b : Nat) (h : center A a = center A b) : a=b := by
  unfold center at h
  omega
theorem center_bounds (A a : Nat) (h : a ≤ A) :
    -(A : Int) ≤ center A a ∧ center A a ≤ (A : Int) := by
  unfold center
  omega
theorem reflection (A a : Nat) (h : a ≤ A) :
    center A (reflect A a) = -center A a := by
  unfold center reflect
  omega
theorem reflect_twice (A a : Nat) (h : a ≤ A) :
    reflect A (reflect A a) = a := by
  unfold reflect
  omega
theorem recover (A a : Nat) : (center A a + (A : Int))/2 = (a : Int) := by
  unfold center
  omega
theorem center_movement (A a b : Nat) :
    center A b - center A a = 2*((b : Int)-(a : Int)) := by
  unfold center
  omega
theorem heap_center (A a b c : Nat) :
    SignalY.AffineHeap.movement (center A a) (center A b) (center A c) =
      2*((a : Int)-(b : Int)+(c : Int))-(A : Int) := by
  unfold center SignalY.AffineHeap.movement
  omega
theorem complement_product (p A a : Nat) (h : a ≤ A) :
    p^a * p^(reflect A a) = p^A := by
  rw [← Nat.pow_add]
  congr 1
  unfold reflect
  omega
#print axioms center_injective
#print axioms center_bounds
#print axioms reflection
#print axioms reflect_twice
#print axioms recover
#print axioms center_movement
#print axioms heap_center
#print axioms complement_product
end SignalY.SetspaceCentered

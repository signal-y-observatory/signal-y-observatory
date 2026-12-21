import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

namespace SignalY.AffineConfigurations

def Progression {K : Type*} [Ring K] (x y z : K) : Prop := x + z = y + y

def MidpointTriangle {K : Type*} [Ring K] (x y z a b c : K) : Prop :=
  x + y = a + a ∧ x + z = b + b ∧ y + z = c + c

/-- The inverse formulas retain the labels on the midpoint readings. -/
theorem midpointTriangle_recover {K : Type*} [Field K] (h₂ : (2 : K) ≠ 0)
    {x y z a b c : K} (h : MidpointTriangle x y z a b c) :
    x = a + b - c ∧ y = a + c - b ∧ z = b + c - a := by
  have hx : (2 : K) * x = 2 * (a + b - c) := calc
    2 * x = (x + y) + (x + z) - (y + z) := by ring
    _ = (a+a) + (b+b) - (c+c) := by rw [h.1,h.2.1,h.2.2]
    _ = 2 * (a + b - c) := by ring
  have hy : (2 : K) * y = 2 * (a + c - b) := calc
    2 * y = (x + y) + (y + z) - (x + z) := by ring
    _ = (a+a) + (c+c) - (b+b) := by rw [h.1,h.2.1,h.2.2]
    _ = 2 * (a + c - b) := by ring
  have hz : (2 : K) * z = 2 * (b + c - a) := calc
    2 * z = (x + z) + (y + z) - (x + y) := by ring
    _ = (b+b) + (c+c) - (a+a) := by rw [h.1,h.2.1,h.2.2]
    _ = 2 * (b + c - a) := by ring
  exact ⟨mul_left_cancel₀ h₂ hx, mul_left_cancel₀ h₂ hy, mul_left_cancel₀ h₂ hz⟩

private theorem translatePair_iff {K : Type*} [Ring K] (x y a u : K) :
    x + y = a + a ↔ (x+u) + (y+u) = (a+u) + (a+u) := by
  constructor
  · intro h
    calc
      (x+u) + (y+u) = (x+y) + (u+u) := by abel
      _ = (a+a) + (u+u) := by rw [h]
      _ = (a+u) + (a+u) := by abel
  · intro h
    have he : (x+y) + (u+u) = (a+a) + (u+u) := calc
      (x+y) + (u+u) = (x+u) + (y+u) := by abel
      _ = (a+u) + (a+u) := h
      _ = (a+a) + (u+u) := by abel
    exact add_right_cancel he

theorem translates_preserve_progression {K : Type*} [Ring K] (x y z u : K) :
    Progression x y z ↔ Progression (x+u) (y+u) (z+u) :=
  translatePair_iff x z y u

theorem translates_preserve_midpointTriangle {K : Type*} [Ring K] (x y z a b c u : K) :
    MidpointTriangle x y z a b c ↔
    MidpointTriangle (x+u) (y+u) (z+u) (a+u) (b+u) (c+u) := by
  unfold MidpointTriangle
  rw [←translatePair_iff x y a u, ←translatePair_iff x z b u, ←translatePair_iff y z c u]

#print axioms midpointTriangle_recover
#print axioms translates_preserve_progression
#print axioms translates_preserve_midpointTriangle

end SignalY.AffineConfigurations

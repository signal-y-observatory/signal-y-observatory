import Std

namespace SignalY.RadialInversion

structure Point where
  w : Rat
  x : Rat
  y : Rat
  z : Rat
  deriving Repr, DecidableEq, BEq

def sqNorm (p : Point) : Rat :=
  p.w*p.w + p.x*p.x + p.y*p.y + p.z*p.z

def scale (k : Rat) (p : Point) : Point :=
  ⟨k*p.w, k*p.x, k*p.y, k*p.z⟩

def displacement (a b : Point) : Point :=
  ⟨b.w-a.w, b.x-a.x, b.y-a.y, b.z-a.z⟩

/-- Euclidean inversion in the unit sphere, used only on nonzero points. -/
def invert (p : Point) : Point := scale (1 / sqNorm p) p

def signs : List Rat := [-1, 1]

def axisUnits : List Point :=
  signs.flatMap fun s => [⟨s,0,0,0⟩, ⟨0,s,0,0⟩, ⟨0,0,s,0⟩, ⟨0,0,0,s⟩]

def halfUnits : List Point :=
  signs.flatMap fun a => signs.flatMap fun b => signs.flatMap fun c =>
    signs.map fun d => ⟨a/2,b/2,c/2,d/2⟩

def units : List Point := axisUnits ++ halfUnits
def outer : List Point := units.map (scale 2)
def inner : List Point := outer.map invert

/-- On this checked radius-two shell this is the unit direction. -/
def direction (p : Point) : Point := scale (1 / 2) p

def recover (d : Point) : Point := scale 2 d

def a : Point := ⟨2,0,0,0⟩
def b : Point := ⟨0,2,0,0⟩
def otherRadius : Point := ⟨4,0,0,0⟩

set_option maxRecDepth 4096
set_option maxHeartbeats 8000000

theorem shell_counts :
    axisUnits.length = 8 ∧ halfUnits.length = 16 ∧
    outer.eraseDups.length = 24 ∧ inner.eraseDups.length = 24 := by
  decide +kernel

theorem one_radial_reading :
    (outer.all fun p => sqNorm p == 4) = true ∧
    (inner.map sqNorm).eraseDups = [1 / 4] := by
  decide +kernel

theorem inversion_and_witness_recover :
    (outer.all fun p =>
      (invert p == scale (1 / 4) p) &&
      (invert (invert p) == p) &&
      (sqNorm (direction p) == 1) &&
      (recover (direction p) == p)) = true := by
  decide +kernel

theorem distinct_sources_same_radial_reading :
    a ≠ b ∧ sqNorm (invert a) = sqNorm (invert b) ∧
    direction a ≠ direction b ∧
    recover (direction a) = a ∧ recover (direction b) = b := by
  decide +kernel

theorem same_shell_displacement_transport :
    (outer.all fun p => outer.all fun q =>
      displacement (invert p) (invert q) == scale (1 / 4) (displacement p q)) = true := by
  decide +kernel

theorem different_radii_do_not_share_shell_scale :
    displacement (invert a) (invert otherRadius) = ⟨-(1 / 4),0,0,0⟩ ∧
    displacement (invert a) (invert otherRadius) ≠ scale (1 / 4) (displacement a otherRadius) := by
  decide +kernel

#print axioms shell_counts
#print axioms one_radial_reading
#print axioms inversion_and_witness_recover
#print axioms distinct_sources_same_radial_reading
#print axioms same_shell_displacement_transport
#print axioms different_radii_do_not_share_shell_scale

end SignalY.RadialInversion

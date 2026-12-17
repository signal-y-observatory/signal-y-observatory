import Std

/-! Exact coordinates here are labels for carbon graphs, not molecular geometries. -/
namespace SignalY.StrainedCages

structure Point where
  x : Int
  y : Int
  z : Int
  deriving Repr, DecidableEq, BEq

def dropHeight (p : Point) : Int × Int := (p.x,p.y)
def reflect (p : Point) : Point := ⟨p.x,p.y,-p.z⟩
def recover (q : Int × Int) (height : Int) : Point := ⟨q.1,q.2,height⟩
def delta (a b : Point) : Point := ⟨b.x-a.x,b.y-a.y,b.z-a.z⟩
def shift (p t : Point) : Point := ⟨p.x+t.x,p.y+t.y,p.z+t.z⟩

theorem reflect_keeps_reading (p : Point) : dropHeight (reflect p) = dropHeight p := rfl

theorem recover_exact_point (p : Point) : recover (dropHeight p) p.z = p := by
  cases p
  rfl

theorem common_shift_keeps_displacement (a b t : Point) :
    delta (shift a t) (shift b t) = delta a b := by
  cases a
  cases b
  cases t
  simp [shift, delta, Point.mk.injEq] <;> omega

theorem projection_transports_difference (a b : Point) :
    dropHeight (delta a b) = ((dropHeight b).1-(dropHeight a).1,
                                (dropHeight b).2-(dropHeight a).2) := rfl

abbrev Edge := Nat × Nat

def pointAt (ps : List Point) (i : Nat) : Point := ps[i-1]?.getD ⟨0,0,0⟩

def edge (a b : Nat) : Edge := (min a b,max a b)

def checkEdges (size : Nat) (es : List Edge) : Bool :=
  es.all fun (a,b) => decide (0 < a ∧ a < b ∧ b ≤ size)

def checkReflection (ps : List Point) (es : List Edge) (σ : Nat → Nat) : Bool :=
  ((List.range ps.length).all fun n =>
    let a := n+1
    pointAt ps (σ a) == reflect (pointAt ps a) && σ (σ a) == a) &&
  (es.all fun (a,b) => es.contains (edge (σ a) (σ b)))

def checkFibers (ps : List Point) : Bool :=
  ps.all fun a => ps.all fun b =>
    if dropHeight a == dropHeight b then a == b || reflect a == b else true

def cubenePoints : List Point :=
  [⟨0,0,-1⟩, ⟨0,0,1⟩, ⟨0,1,-1⟩, ⟨0,1,1⟩,
   ⟨1,0,-1⟩, ⟨1,0,1⟩, ⟨1,1,-1⟩, ⟨1,1,1⟩]

def cubeneEdges : List Edge :=
  [(1,2),(3,4),(5,6),(7,8),(1,3),(2,4),(5,7),(6,8),(1,5),(2,6),(3,7),(4,8)]

def cubeneMirror : Nat → Nat
  | 1 => 2 | 2 => 1 | 3 => 4 | 4 => 3
  | 5 => 6 | 6 => 5 | 7 => 8 | 8 => 7 | n => n

/-- Numbering from tetracyclo[3.2.0.0²,⁷.0⁴,⁶]hept-1(7)-ene. -/
def quadricyclenePoints : List Point :=
  [⟨0,0,-1⟩, ⟨0,1,0⟩, ⟨1,1,0⟩, ⟨2,1,0⟩,
   ⟨1,0,-1⟩, ⟨1,0,1⟩, ⟨0,0,1⟩]

def quadricycleneEdges : List Edge :=
  [(1,2),(2,3),(3,4),(4,5),(5,6),(6,7),(1,7),(1,5),(2,7),(4,6)]

def quadricycleneMirror : Nat → Nat
  | 1 => 7 | 7 => 1 | 5 => 6 | 6 => 5 | n => n

theorem cubene_counts :
    cubenePoints.length = 8 ∧ cubenePoints.eraseDups.length = 8 ∧
    cubeneEdges.eraseDups.length = 12 ∧ checkEdges 8 cubeneEdges = true ∧
    (cubenePoints.map dropHeight).eraseDups.length = 4 ∧
    (cubenePoints.filter fun p => p.z == 0).length = 0 := by decide +kernel

theorem quadricyclene_counts :
    quadricyclenePoints.length = 7 ∧ quadricyclenePoints.eraseDups.length = 7 ∧
    quadricycleneEdges.eraseDups.length = 10 ∧ checkEdges 7 quadricycleneEdges = true ∧
    (quadricyclenePoints.map dropHeight).eraseDups.length = 5 ∧
    (quadricyclenePoints.filter fun p => p.z == 0).length = 3 := by decide +kernel

theorem cubene_reflection_and_fibers :
    checkReflection cubenePoints cubeneEdges cubeneMirror = true ∧
    checkFibers cubenePoints = true := by decide +kernel

theorem quadricyclene_reflection_and_fibers :
    checkReflection quadricyclenePoints quadricycleneEdges quadricycleneMirror = true ∧
    checkFibers quadricyclenePoints = true := by decide +kernel

def markedPair (ps : List Point) (es : List Edge) (a b : Nat) : Prop :=
  let p := pointAt ps a
  let q := pointAt ps b
  es.contains (edge a b) = true ∧ p ≠ q ∧ dropHeight p = dropHeight q ∧
  delta p q = ⟨0,0,2⟩ ∧ p.z = -1 ∧ q.z = 1 ∧
  recover (dropHeight p) (-1) = p ∧ recover (dropHeight p) 1 = q

theorem marked_cubene_pair : markedPair cubenePoints cubeneEdges 1 2 := by
  unfold markedPair
  decide +kernel

theorem marked_quadricyclene_pair :
    markedPair quadricyclenePoints quadricycleneEdges 1 7 := by
  unfold markedPair
  decide +kernel

#print axioms common_shift_keeps_displacement
#print axioms projection_transports_difference
#print axioms recover_exact_point
#print axioms cubene_counts
#print axioms quadricyclene_counts
#print axioms cubene_reflection_and_fibers
#print axioms quadricyclene_reflection_and_fibers
#print axioms marked_cubene_pair
#print axioms marked_quadricyclene_pair

end SignalY.StrainedCages

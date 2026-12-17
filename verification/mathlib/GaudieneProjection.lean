import Std

namespace SignalY.Gaudiene

structure Vertex where
  x : Int
  y : Int
  z : Int
  deriving Repr, DecidableEq, BEq

def vadd (p q : Vertex) : Vertex := ⟨p.x + q.x, p.y + q.y, p.z + q.z⟩
def vsub (p q : Vertex) : Vertex := ⟨p.x - q.x, p.y - q.y, p.z - q.z⟩
def scale (k : Int) (p : Vertex) : Vertex := ⟨k * p.x, k * p.y, k * p.z⟩
def lenSq (p : Vertex) : Int := p.x*p.x + p.y*p.y + p.z*p.z

private def signs : List Int := [-1,1]

/-- Signed permutations of (0,1,2). -/
def corners : List Vertex := signs.flatMap fun s => signs.flatMap fun t =>
  [⟨0,s,2*t⟩, ⟨0,2*t,s⟩, ⟨s,0,2*t⟩, ⟨s,2*t,0⟩, ⟨2*t,0,s⟩, ⟨2*t,s,0⟩]

def parentEdges : List (Vertex × Vertex) :=
  corners.zipIdx.flatMap fun (a,i) =>
    (corners.drop (i+1)).filterMap fun b =>
      if lenSq (vsub a b) == 2 then some (a,b) else none

def sameSquare (a b : Vertex) : Bool :=
  ((a.x == b.x) && (a.x.natAbs == 2)) ||
  ((a.y == b.y) && (a.y.natAbs == 2)) ||
  ((a.z == b.z) && (a.z.natAbs == 2))

def cuts : List (Vertex × Vertex) := parentEdges.filter fun (a,b) => sameSquare a b

/-- Coordinates are tripled so the two sites at 1/3 and 2/3 are integers. -/
def sites : List Vertex :=
  (corners.map (scale 3)) ++ (cuts.flatMap fun (a,b) => [vadd (scale 2 a) b, vadd a (scale 2 b)])

structure Bond where
  a : Vertex
  b : Vertex
  order : Nat
  deriving Repr, DecidableEq

def bonds : List Bond :=
  parentEdges.flatMap fun (a,b) =>
    if sameSquare a b then
      let u := vadd (scale 2 a) b
      let v := vadd a (scale 2 b)
      [⟨scale 3 a,u,1⟩,⟨u,v,3⟩,⟨v,scale 3 b,1⟩]
    else [⟨scale 3 a,scale 3 b,2⟩]

def degree (p : Vertex) : Nat :=
  (bonds.filter fun e => e.a == p || e.b == p).length

def proj (p : Vertex) : Int × Int := (p.x,p.y)
def negative (p : Vertex) : Bool := decide (p.z < 0)
def reading (p : Vertex) : (Int × Int) × Bool := (proj p, negative p)
def recover (r : (Int × Int) × Bool) : Option Vertex :=
  sites.find? fun p => reading p == r

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem cage_counts :
    corners.length = 24 ∧ parentEdges.length = 36 ∧ cuts.length = 24 ∧
    sites.eraseDups.length = 72 ∧ sites.length = 72 ∧ bonds.length = 84 := by
  decide +kernel

theorem bonding_counts :
    (bonds.filter fun b => b.order == 1).length = 48 ∧
    (bonds.filter fun b => b.order == 2).length = 12 ∧
    (bonds.filter fun b => b.order == 3).length = 24 ∧
    (sites.filter fun p => degree p == 2).length = 48 ∧
    (sites.filter fun p => degree p == 3).length = 24 := by
  decide +kernel

def squarePlanes : List Vertex :=
  signs.flatMap fun s => [⟨s,0,0⟩,⟨0,s,0⟩,⟨0,0,s⟩]
def hexPlanes : List Vertex :=
  signs.flatMap fun x => signs.flatMap fun y => signs.map fun z => ⟨x,y,z⟩
def dot (p q : Vertex) : Int := p.x*q.x+p.y*q.y+p.z*q.z
def faceBonds (n : Vertex) (k : Int) : List Bond :=
  bonds.filter fun b => dot n b.a == k && dot n b.b == k
def faceCounts (bs : List Bond) : Nat × Nat × Nat :=
  ((bs.filter fun b => b.order == 1).length,
   (bs.filter fun b => b.order == 2).length,
   (bs.filter fun b => b.order == 3).length)

theorem face_counts :
    squarePlanes.length = 6 ∧ hexPlanes.length = 8 ∧
    (squarePlanes.all fun n => faceCounts (faceBonds n 6) == (8,0,4)) = true ∧
    (hexPlanes.all fun n => faceCounts (faceBonds n 9) == (6,3,3)) = true := by
  decide +kernel

theorem projection_counts :
    (sites.map proj).eraseDups.length = 40 ∧
    (sites.filter fun p => p.z == 0).length = 8 ∧
    (sites.map reading).eraseDups.length = 72 := by
  decide +kernel

theorem sign_recovers_each_site :
    (sites.all fun p => recover (reading p) == some p) = true := by
  decide +kernel

theorem transported_displacement (a b : Vertex) :
    proj (vsub b a) = ((proj b).1 - (proj a).1, (proj b).2 - (proj a).2) := rfl

theorem common_shift (a b t : Vertex) :
    vsub (vadd b t) (vadd a t) = vsub b a := by
  cases a
  cases b
  cases t
  simp [vsub, vadd, Vertex.mk.injEq] <;> omega

def upper : Vertex := ⟨6,2,1⟩
def lower : Vertex := ⟨6,2,-1⟩

theorem inserted_site_collision :
    sites.contains upper = true ∧ sites.contains lower = true ∧ upper ≠ lower ∧
    vsub lower upper = ⟨0,0,-2⟩ ∧ proj upper = proj lower ∧
    recover (reading upper) = some upper ∧ recover (reading lower) = some lower := by
  decide +kernel

#print axioms cage_counts
#print axioms bonding_counts
#print axioms face_counts
#print axioms projection_counts
#print axioms sign_recovers_each_site
#print axioms transported_displacement
#print axioms common_shift
#print axioms inserted_site_collision

end SignalY.Gaudiene

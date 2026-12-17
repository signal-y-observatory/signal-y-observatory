import Std

/-! One exact E8 to H4 projection and its separate shell-normalization fold. -/
namespace SignalY.H4DirectionFold

abbrev ZPhi := Int × Int
abbrev Vec := List ZPhi

-- (a,b) represents a + b*phi, with phi^2 = phi + 1.
def add (x y : ZPhi) : ZPhi := (x.1 + y.1, x.2 + y.2)
def scale (i : Int) (x : ZPhi) : ZPhi := (i*x.1, i*x.2)
def mul (x y : ZPhi) : ZPhi :=
  (x.1*y.1 + x.2*y.2, x.1*y.2 + x.2*y.1 + x.2*y.2)
def phi (x : ZPhi) : ZPhi := (x.2, x.1+x.2)
def invPhi (x : ZPhi) : ZPhi := (x.2-x.1, x.1)

def normSq (p : Vec) : ZPhi := (p.map fun x => mul x x).foldl add (0,0)

private def signs : List Int := [-1,1]
private def signWords : Nat → List (List Int)
  | 0 => [[]]
  | n+1 => (signWords n).flatMap fun w => signs.map fun s => s :: w

def e8 : List (List Int) :=
  ((List.range 8).flatMap fun i =>
    (List.range 8).flatMap fun j =>
      if i < j then signs.flatMap fun s => signs.map fun t =>
        (List.range 8).map fun k => if k=i then 2*s else if k=j then 2*t else 0
      else []) ++
  ((signWords 8).filter fun w => (w.filter (· == (-1 : Int))).length % 2 == 0)

-- First four rows of Moxness, arXiv:2311.01486v2, equation (1).
-- The common nonzero scalar factor is omitted.
def matrix : List Vec :=
  [[(1,-1),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(-1,-1)],
   [(0,0),(-1,0),(0,1),(0,0),(0,0),(0,1),(1,0),(0,0)],
   [(0,0),(0,1),(0,0),(1,0),(-1,0),(0,0),(0,1),(0,0)],
   [(0,0),(0,0),(-1,0),(0,1),(0,1),(1,0),(0,0),(0,0)]]

def project (v : List Int) : Vec :=
  matrix.map fun row => (List.zipWith (fun q i => scale i q) row v).foldl add (0,0)

private def oddPerms : List (List Nat) :=
  [[0,1,3,2],[0,2,1,3],[0,3,2,1],[1,0,2,3],[1,2,3,0],[1,3,0,2],
   [2,0,3,1],[2,1,0,3],[2,3,1,0],[3,0,1,2],[3,1,2,0],[3,2,0,1]]

-- Four times the unit 600-cell coordinates, in the reflected parity convention.
def h4 : List Vec :=
  ((List.range 4).flatMap fun i => signs.map fun s =>
    (List.range 4).map fun j => if j=i then (4*s,(0 : Int)) else (0,0)) ++
  ((signWords 4).map fun w => w.map fun s => (2*s,(0 : Int))) ++
  (oddPerms.flatMap fun ix => (signWords 3).map fun w =>
    let v := [(0,0),scale w[0]! (-2,2),scale w[1]! (2,0),scale w[2]! (0,2)]
    ix.map fun j => v[j]!)

def isOuter (p : Vec) : Bool := normSq p == (16,16)
def foldDir (p : Vec) : Vec := if isOuter p then p.map invPhi else p

def retain (p : Vec) : Vec × Bool := (foldDir p, isOuter p)

def recoverImage (r : Vec × Bool) : Vec := if r.2 then r.1.map phi else r.1

def images : List Vec := e8.map project
def inner : List Vec := images.filter fun p => normSq p == (16,0)
def outer : List Vec := images.filter isOuter

set_option maxRecDepth 6000
set_option maxHeartbeats 10000000

theorem source_and_shell_counts :
    e8.eraseDups.length = 240 ∧ images.eraseDups.length = 240 ∧
    inner.length = 120 ∧ outer.length = 120 := by
  decide +kernel

theorem two_exact_600_cells :
    h4.eraseDups.length = 120 ∧
    (h4.all fun p => inner.contains p) = true ∧
    (h4.all fun p => outer.contains (p.map phi)) = true := by
  decide +kernel

theorem directions_and_witness :
    (images.map foldDir).eraseDups.length = 120 ∧
    (images.map retain).eraseDups.length = 240 ∧
    (images.all fun p => recoverImage (retain p) == p) = true := by
  decide +kernel

def recoverRoot (r : Vec × Bool) : Option (List Int) :=
  e8.find? fun v => project v == recoverImage r

def a : List Int := [2,0,0,0,0,0,0,-2]
def b : List Int := [-2,0,0,0,0,0,0,-2]
def displacement (a b : List Int) : List Int := List.zipWith Int.sub b a
def imageDisplacement (a b : Vec) : Vec :=
  List.zipWith (fun x y => add x (scale (-1) y)) b a

theorem explicit_pair :
    e8.contains a = true ∧ e8.contains b = true ∧ a ≠ b ∧
    project a = [(4,0),(0,0),(0,0),(0,0)] ∧
    project b = [(0,4),(0,0),(0,0),(0,0)] ∧
    displacement a b = [-4,0,0,0,0,0,0,0] ∧
    project (displacement a b) = imageDisplacement (project a) (project b) ∧
    project (displacement a b) = [(-4,4),(0,0),(0,0),(0,0)] ∧
    foldDir (project a) = foldDir (project b) ∧
    isOuter (project a) = false ∧ isOuter (project b) = true ∧
    recoverRoot (retain (project a)) = some a ∧
    recoverRoot (retain (project b)) = some b := by
  decide +kernel

#print axioms source_and_shell_counts
#print axioms two_exact_600_cells
#print axioms directions_and_witness
#print axioms explicit_pair

end SignalY.H4DirectionFold
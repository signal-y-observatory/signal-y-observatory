import Std

/-! Exact dodecahedral model of the C20 cage. No molecular energy model is used. -/
namespace SignalY.C20Fold

/-- The pair (a,b) represents a + b*φ, with φ² = 1 + φ. -/
structure QPhi where
  a : Int
  b : Int
  deriving Repr, DecidableEq, BEq

def addQ (p q : QPhi) : QPhi := ⟨p.a+q.a,p.b+q.b⟩
def subQ (p q : QPhi) : QPhi := ⟨p.a-q.a,p.b-q.b⟩
def negQ (p : QPhi) : QPhi := ⟨-p.a,-p.b⟩
def mulQ (p q : QPhi) : QPhi :=
  ⟨p.a*q.a+p.b*q.b,p.a*q.b+p.b*q.a+p.b*q.b⟩

structure V where
  x : QPhi
  y : QPhi
  z : QPhi
  deriving Repr, DecidableEq, BEq

def addV (p q : V) : V := ⟨addQ p.x q.x, addQ p.y q.y, addQ p.z q.z⟩
def subV (p q : V) : V := ⟨subQ p.x q.x, subQ p.y q.y, subQ p.z q.z⟩
def dot (p q : V) : QPhi :=
  addQ (addQ (mulQ p.x q.x) (mulQ p.y q.y)) (mulQ p.z q.z)

def signed (q : QPhi) : List QPhi := [q,negQ q]
def zeroQ : QPhi := ⟨0,0⟩
def unitQ : QPhi := ⟨1,0⟩
def phi : QPhi := ⟨0,1⟩
def invPhi : QPhi := ⟨-1,1⟩

def vertices : List V :=
  ((signed unitQ).flatMap fun x =>
    (signed unitQ).flatMap fun y =>
      (signed unitQ).map fun z => ⟨x,y,z⟩) ++
  ((signed invPhi).flatMap fun a =>
    (signed phi).flatMap fun b =>
      [⟨zeroQ,a,b⟩,⟨a,b,zeroQ⟩,⟨b,zeroQ,a⟩])

def normals : List V :=
  (signed phi).flatMap fun a =>
    (signed unitQ).flatMap fun b =>
      [⟨zeroQ,a,b⟩,⟨a,b,zeroQ⟩,⟨b,zeroQ,a⟩]

def bond (p q : V) : Bool :=
  let d := subV p q
  dot d d == ⟨8,-4⟩

def face (normal : V) : List V :=
  vertices.filter fun v => dot normal v == ⟨1,1⟩

def reflect (p : V) : V := ⟨p.x,p.y,negQ p.z⟩
def project (p : V) : QPhi × QPhi := (p.x,p.y)

/- This sign test agrees with the sign of the real height on the listed vertices:
   z belongs to {0, ±1, ±φ, ±(φ−1)}. -/
def negativeHeight (p : V) : Bool := decide (p.z.b < 0 ∨ p.z.b = 0 ∧ p.z.a < 0)
def readWithSide (p : V) := (project p, negativeHeight p)

set_option maxRecDepth 2048
set_option maxHeartbeats 2000000

theorem cage_counts :
    vertices.length = 20 ∧ vertices.eraseDups.length = 20 ∧
    (vertices.all fun p => (vertices.filter (bond p)).length == 3) = true ∧
    ((vertices.flatMap (fun p => vertices.filter (bond p))).length / 2 = 30) := by
  decide +kernel

theorem pentagonal_face_counts :
    (normals.map face).length = 12 ∧ (normals.map face).eraseDups.length = 12 ∧
    (normals.all fun n =>
      let f := face n
      f.length == 5 && f.all (fun p => (f.filter (bond p)).length == 2)) = true := by
  decide +kernel

theorem height_fold_counts :
    (vertices.all fun v => vertices.contains (reflect v)) = true ∧
    (vertices.filter fun v => v.z == zeroQ).length = 4 ∧
    (vertices.filter negativeHeight).length = 8 ∧
    (vertices.map project).eraseDups.length = 12 ∧
    (vertices.map readWithSide).eraseDups.length = 20 := by
  decide +kernel

private def upper : V := ⟨unitQ,unitQ,unitQ⟩
private def lower : V := reflect upper

theorem explicit_collision :
    upper ≠ lower ∧ project upper = project lower ∧
    project (subV lower upper) = (zeroQ,zeroQ) ∧
    subV lower upper = ⟨zeroQ,zeroQ,⟨-2,0⟩⟩ ∧
    readWithSide upper ≠ readWithSide lower := by
  decide +kernel

private theorem common_q_shift (a b t : QPhi) :
    subQ (addQ b t) (addQ a t) = subQ b a := by
  cases a
  cases b
  cases t
  simp [addQ,subQ,QPhi.mk.injEq] <;> omega

theorem common_shift_keeps_displacement (a b t : V) :
    subV (addV b t) (addV a t) = subV b a := by
  simp [subV,addV,common_q_shift]

#print axioms cage_counts
#print axioms pentagonal_face_counts
#print axioms height_fold_counts
#print axioms explicit_collision
#print axioms common_shift_keeps_displacement

end SignalY.C20Fold
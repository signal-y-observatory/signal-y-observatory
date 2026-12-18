import Lean

namespace SignalY.Cell24ChainRecovery

/- Coordinates in the developed space are the paper's coordinates divided by four.
   A chart has a center and three paired half-axes. Its closed octahedron
   consists of center + sum tᵢ axisᵢ with sum |tᵢ| ≤ 1. -/
abbrev Vec := List Int
def add (u v : Vec) := List.zipWith (· + ·) u v
def sub (u v : Vec) := List.zipWith (· - ·) u v
def scale (a : Int) (v : Vec) := v.map (a * ·)
def dot (u v : Vec) := (List.zipWith (· * ·) u v).sum
def zero (n : Nat) : Vec := List.replicate n 0
def combine (n : Nat) (ks : Vec) (axes : List Vec) :=
  (List.zipWith scale ks axes).foldl add (zero n)
def cross (u v : Vec) : Vec :=
  [u[1]! * v[2]! - u[2]! * v[1]!,
   u[2]! * v[0]! - u[0]! * v[2]!,
   u[0]! * v[1]! - u[1]! * v[0]!]
structure Chart where
  src : Vec
  dst : Vec
  srcAxes : List Vec
  dstAxes : List Vec

def chain : List Chart := [
  ⟨[0, 2, 0, 0], [0, 0, 108], [[-2, 0, 0, 0], [0, 0, -2, 0], [0, 0, 0, -2]], [[3, 24, -12], [24, 3, 12], [12, -12, -21]]⟩,
  ⟨[-1, 1, 1, -1], [-6, 6, 78], [[-1, -1, -1, -1], [-1, -1, 1, 1], [-1, 1, -1, 1]], [[18, 9, -18], [-18, 18, -9], [9, 18, 18]]⟩,
  ⟨[-1, -1, 1, -1], [-12, 12, 48], [[-1, -1, -1, 1], [-1, 1, -1, -1], [-1, 1, 1, 1]], [[3, 24, -12], [24, 3, 12], [-12, 12, 21]]⟩,
  ⟨[0, -2, 0, 0], [-18, 18, 18], [[-2, 0, 0, 0], [0, 0, -2, 0], [0, 0, 0, -2]], [[9, 18, 18], [18, 9, -18], [18, -18, 9]]⟩,
  ⟨[1, -1, -1, -1], [0, 0, 0], [[-1, -1, -1, 1], [-1, -1, 1, -1], [-1, 1, -1, -1]], [[0, 27, 0], [0, 0, 27], [27, 0, 0]]⟩,
  ⟨[-1, -1, -1, -1], [18, 18, 18], [[-1, -1, 1, 1], [-1, 1, -1, 1], [-1, 1, 1, -1]], [[-9, 18, 18], [18, 18, -9], [18, -9, 18]]⟩,
  ⟨[-2, 0, 0, 0], [36, 36, 36], [[0, -2, 0, 0], [0, 0, -2, 0], [0, 0, 0, -2]], [[-27, 0, 0], [0, 0, -27], [0, -27, 0]]⟩,
  ⟨[-1, 1, 1, 1], [54, 54, 54], [[-1, -1, -1, 1], [-1, -1, 1, -1], [-1, 1, -1, -1]], [[-18, 9, -18], [-18, -18, 9], [9, -18, -18]]⟩,
  ⟨[1, 1, 1, 1], [72, 72, 72], [[-1, -1, 1, 1], [-1, 1, -1, 1], [-1, 1, 1, -1]], [[-27, 0, 0], [0, 0, -27], [0, -27, 0]]⟩,
  ⟨[2, 0, 0, 0], [90, 90, 90], [[0, -2, 0, 0], [0, 0, -2, 0], [0, 0, 0, -2]], [[-9, 18, 18], [18, 18, -9], [18, -9, 18]]⟩,
  ⟨[1, 1, 1, -1], [96, 60, 96], [[-1, -1, 1, -1], [-1, 1, -1, -1], [-1, 1, 1, 1]], [[-3, -12, 24], [24, -12, -3], [-12, -21, -12]]⟩,
  ⟨[0, 0, 2, 0], [70, 46, 106], [[-2, 0, 0, 0], [0, -2, 0, 0], [0, 0, 0, -2]], [[-2, -26, 7], [-14, 7, 22], [23, 2, 14]]⟩,
  ⟨[-1, -1, 1, 1], [44, 32, 116], [[-1, -1, -1, -1], [-1, 1, -1, 1], [-1, 1, 1, -1]], [[-3, -12, 24], [-12, -21, -12], [24, -12, -3]]⟩,
  ⟨[-1, -1, -1, 1], [18, 18, 126], [[-1, -1, 1, -1], [-1, 1, -1, -1], [-1, 1, 1, 1]], [[23, 2, 14], [-2, -26, 7], [14, -7, -22]]⟩]
def alternate : List Chart := [
  ⟨[0, 2, 0, 0], [0, 0, 108], [[-2, 0, 0, 0], [0, 0, -2, 0], [0, 0, 0, -2]], [[3, 24, -12], [24, 3, 12], [12, -12, -21]]⟩,
  ⟨[-1, 1, 1, -1], [-6, 6, 78], [[-1, -1, -1, -1], [-1, -1, 1, 1], [-1, 1, -1, 1]], [[18, 9, -18], [-18, 18, -9], [9, 18, 18]]⟩,
  ⟨[-1, 1, -1, -1], [24, 12, 84], [[-1, -1, -1, 1], [-1, -1, 1, -1], [-1, 1, 1, 1]], [[12, 24, -3], [-12, 3, -24], [-21, 12, 12]]⟩,
  ⟨[0, 0, 0, -2], [22, -10, 62], [[-2, 0, 0, 0], [0, -2, 0, 0], [0, 0, -2, 0]], [[-10, 25, -2], [10, 2, -25], [23, 10, 10]]⟩,
  ⟨[1, -1, 1, -1], [20, -32, 40], [[-1, -1, -1, -1], [-1, -1, 1, 1], [-1, 1, 1, -1]], [[12, 24, -3], [-12, 3, -24], [-21, 12, 12]]⟩,
  ⟨[2, 0, 0, 0], [34, -58, 50], [[0, -2, 0, 0], [0, 0, -2, 0], [0, 0, 0, -2]], [[7, 14, -22], [26, -2, 7], [-2, 23, 14]]⟩,
  ⟨[1, 1, -1, 1], [48, -84, 60], [[-1, -1, -1, 1], [-1, 1, -1, -1], [-1, 1, 1, 1]], [[21, -12, -12], [12, -3, 24], [-12, -24, 3]]⟩,
  ⟨[1, 1, 1, 1], [18, -90, 54], [[-1, -1, 1, 1], [-1, 1, -1, 1], [-1, 1, 1, -1]], [[-9, -18, -18], [18, -18, 9], [-18, -9, 18]]⟩,
  ⟨[1, 1, 1, -1], [0, -72, 72], [[-1, -1, 1, -1], [-1, 1, -1, -1], [-1, 1, 1, 1]], [[-27, 0, 0], [0, 0, 27], [0, -27, 0]]⟩,
  ⟨[1, 1, -1, -1], [18, -54, 90], [[-1, -1, -1, -1], [-1, 1, -1, 1], [-1, 1, 1, -1]], [[-9, 18, 18], [18, -9, 18], [-18, -18, 9]]⟩,
  ⟨[1, -1, -1, -1], [12, -24, 84], [[-1, -1, -1, 1], [-1, -1, 1, -1], [-1, 1, -1, -1]], [[12, 21, 12], [-24, 12, 3], [-3, -12, 24]]⟩,
  ⟨[-1, -1, -1, -1], [2, -10, 110], [[-1, -1, 1, 1], [-1, 1, -1, 1], [-1, 1, 1, -1]], [[-7, 26, 2], [14, 2, 23], [-22, -7, 14]]⟩,
  ⟨[-2, 0, 0, 0], [-8, 4, 136], [[0, -2, 0, 0], [0, 0, -2, 0], [0, 0, 0, -2]], [[3, 12, -24], [24, -12, -3], [-12, -21, -12]]⟩,
  ⟨[-1, -1, -1, 1], [18, 18, 126], [[-1, -1, 1, -1], [-1, 1, -1, -1], [-1, 1, 1, 1]], [[-23, -2, -14], [-2, -26, 7], [-14, 7, 22]]⟩]

def signs : List Int := [1,-1]
def signedVertices (c : Vec) (axes : List Vec) :=
  axes.flatMap (fun v => signs.map (fun s => add c (scale s v)))
def vertices4 : List Vec :=
  ([-2,0,2] : List Int).flatMap fun x =>
  ([-2,0,2] : List Int).flatMap fun y =>
  ([-2,0,2] : List Int).flatMap fun z =>
  (([-2,0,2] : List Int).map fun w => [x,y,z,w]).filter (fun v => dot v v == 8)
def sameSet (a b : List Vec) : Bool :=
  a.all (b.contains ·) && b.all (a.contains ·)
def paired (c : Chart) : List (Vec × Vec) :=
  (signedVertices c.src c.srcAxes).zip (signedVertices c.dst c.dstAxes)
def gram (vs : List Vec) (a : Int) : Bool :=
  vs.length == 3 && vs.zipIdx.all (fun (u,i) =>
    vs.zipIdx.all fun (v,j) => dot u v == (if i == j then a else 0))
def goodChart (c : Chart) : Bool :=
  c.src.length == 4 && c.dst.length == 3 &&
  c.srcAxes.all (fun v => v.length == 4) && c.dstAxes.all (fun v => v.length == 3) &&
  dot c.src c.src == 4 && gram c.srcAxes 4 && gram c.dstAxes 729 &&
  sameSet (signedVertices c.src c.srcAxes) (vertices4.filter (fun v => dot c.src v == 4))
def reflection (p n x y : Vec) : Bool :=
  scale (dot n n) (sub y x) == scale (-2 * dot n (sub x p)) n
def hinge (a b : Chart) : Bool :=
  let common := (paired a).filter fun (v,_) => (signedVertices b.src b.srcAxes).contains v
  match common with
  | [(i,p),(j,q),(k,r)] =>
    let n := cross (sub q p) (sub r p)
    dot a.src b.src == 2 &&
    dot (sub i j) (sub i j) == 8 &&
    dot (sub i k) (sub i k) == 8 &&
    dot (sub j k) (sub j k) == 8 &&
    dot n n > 0 &&
    ([(i,p),(j,q),(k,r)] : List (Vec × Vec)).all ((paired b).contains ·) &&
    (signedVertices a.dst a.dstAxes).all (fun x =>
      (signedVertices b.dst b.dstAxes).any (fun y => reflection p n x y))
  | _ => false
def pathCheck (cs : List Chart) : Bool :=
  cs.length == 14 && (cs.map Chart.src).eraseDups.length == 14 &&
  cs.all goodChart && (cs.zip cs.tail).all (fun (a,b) => hinge a b)

theorem all_charts_and_hinges : pathCheck chain = true := by decide
theorem alternate_charts_and_hinges : pathCheck alternate = true := by decide

def readings (c : Chart) := signedVertices c.dst c.dstAxes
def firstRef : List Vec :=
  [[-3,-24,120],[3,24,96],[-24,-3,96],[24,3,120],[-12,12,129],[12,-12,87]]
def secondRef : List Vec :=
  [[3,24,96],[-24,24,69],[12,15,60],[-24,-3,96],[12,-12,87],[-15,-12,60]]
def lastRef : List Vec :=
  [[41,20,140],[16,-8,133],[32,11,104],[4,25,148],[20,44,119],[-5,16,112]]
def matchPaper (cs : List Chart) : Bool :=
  match cs[0]?, cs[1]?, cs[4]?, cs[13]? with
  | some a, some b, some m, some z =>
    sameSet (readings a) firstRef && sameSet (readings b) secondRef &&
    m.dst == [0,0,0] && sameSet (readings z) lastRef
  | _,_,_,_ => false
theorem published_placements_and_center : matchPaper chain = true := by decide

def pin : Vec := [-5,16,112]
def coefficients (c : Chart) (y : Vec) : Vec :=
  c.dstAxes.map fun a => dot (sub y c.dst) a
def inverseNum (c : Chart) (y : Vec) : Vec :=
  add (scale 729 c.src) (combine 4 (coefficients c y) c.srcAxes)
def l1 (u : Vec) : Nat := (u.map Int.natAbs).sum
def sourceTable (cs : List Chart) (y : Vec) : List (Nat × Vec) :=
  cs.zipIdx.filterMap fun (c,i) =>
    if l1 (coefficients c y) ≤ 729 then some (i+1, inverseNum c y) else none

theorem inverse_reconstructs_reading_in_every_chart :
    chain.all (fun c =>
      add (scale 729 c.dst) (combine 3 (coefficients c pin) c.dstAxes) == scale 729 pin) = true := by
  decide

theorem all_candidate_norms :
    chain.map (fun c => l1 (coefficients c pin)) =
     [681,1449,2907,4365,3591,4455,3699,3483,4671,3969,5103,3645,2187,729] := by
  decide

theorem complete_candidate_table :
    sourceTable chain pin = [(1,[-642,1458,48,672]), (14,[0,0,-1458,1458])] := by
  decide

-- Endpoint placements alone admit a different valid chain.
theorem same_three_visible_placements :
    [0,1,13].all (fun i =>
      match chain[i]?, alternate[i]? with
      | some a, some b => sameSet (readings a) (readings b)
      | _,_ => false) = true := by decide
theorem alternate_candidate_table :
    sourceTable alternate pin =
     [(1,[-642,1458,48,672]), (12,[-1458,-1458,0,0]),
      (13,[-1458,-1458,0,0]), (14,[-1458,-1458,0,0])] := by
  decide

#print axioms all_charts_and_hinges
#print axioms published_placements_and_center
#print axioms complete_candidate_table
#print axioms alternate_charts_and_hinges
#print axioms alternate_candidate_table

section Symbolic
def atChart (i : Fin 14) := chain[i.val]?.getD ⟨[],[],[],[]⟩
def qdot (v : Vec) (a b c : Rat) : Rat :=
  (Rat.ofInt v[0]!)*a + (Rat.ofInt v[1]!)*b + (Rat.ofInt v[2]!)*c
def point (ch : Chart) (a b c : Rat) : Rat × Rat × Rat :=
  let f (k : Nat) := (Rat.ofInt ch.dst[k]!) + qdot (ch.dstAxes.map (·[k]!)) a b c
  (f 0, f 1, f 2)
def closedMember (a b c : Rat) : Prop := a.abs + b.abs + c.abs ≤ 1
theorem exact_inverse (i : Fin 14) (a b c : Rat) :
    point (atChart i) a b c = (-5,16,112) ↔
       (a,b,c) = (match i.val with
       | 0 => (321/729, -24/729, -336/729)
       | 1 => (-504/729, -144/729, 801/729)
       | 2 => (-651/729, 948/729, 1308/729)
       | 3 => (1773/729, -1476/729, 1116/729)
       | 4 => (432/729, 3024/729, -135/729)
       | 5 => (1863/729, -1296/729, 1296/729)
       | 6 => (1107/729, -2052/729, 540/729)
       | 7 => (-324/729, 2268/729, -891/729)
       | 8 => (2079/729, -1080/729, 1512/729)
       | 9 => (-81/729, -3240/729, -648/729)
       | 10 => (1215/729, -1944/729, 1944/729)
       | 11 => (972/729, 972/729, -1701/729)
       | 12 => (243/729, 972/729, -972/729)
       | 13 => (-729/729, 0/729, 0/729)
       | _ => (0,0,0)) := by
  rcases i with ⟨i,hi⟩
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change (0 + ((3)*a + (24)*b + (12)*c), 0 + ((24)*a + (3)*b + (-12)*c), 108 + ((-12)*a + (12)*b + (-21)*c)) = (-5,16,112) ↔ (a,b,c) = (321/729, -24/729, -336/729)
    constructor
    · intro h; simp only [Prod.mk.injEq] at h ⊢; exact ⟨by grind,by grind,by grind⟩
    · intro h; simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl,rfl,rfl⟩; simp only [Prod.mk.injEq]; exact ⟨by grind,by grind,by grind⟩
  · change (-6 + ((18)*a + (-18)*b + (9)*c), 6 + ((9)*a + (18)*b + (18)*c), 78 + ((-18)*a + (-9)*b + (18)*c)) = (-5,16,112) ↔ (a,b,c) = (-504/729, -144/729, 801/729)
    constructor
    · intro h; simp only [Prod.mk.injEq] at h ⊢; exact ⟨by grind,by grind,by grind⟩
    · intro h; simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl,rfl,rfl⟩; simp only [Prod.mk.injEq]; exact ⟨by grind,by grind,by grind⟩
  · change (-12 + ((3)*a + (24)*b + (-12)*c), 12 + ((24)*a + (3)*b + (12)*c), 48 + ((-12)*a + (12)*b + (21)*c)) = (-5,16,112) ↔ (a,b,c) = (-651/729, 948/729, 1308/729)
    constructor
    · intro h; simp only [Prod.mk.injEq] at h ⊢; exact ⟨by grind,by grind,by grind⟩
    · intro h; simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl,rfl,rfl⟩; simp only [Prod.mk.injEq]; exact ⟨by grind,by grind,by grind⟩
  · change (-18 + ((9)*a + (18)*b + (18)*c), 18 + ((18)*a + (9)*b + (-18)*c), 18 + ((18)*a + (-18)*b + (9)*c)) = (-5,16,112) ↔ (a,b,c) = (1773/729, -1476/729, 1116/729)
    constructor
    · intro h; simp only [Prod.mk.injEq] at h ⊢; exact ⟨by grind,by grind,by grind⟩
    · intro h; simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl,rfl,rfl⟩; simp only [Prod.mk.injEq]; exact ⟨by grind,by grind,by grind⟩
  · change (0 + ((0)*a + (0)*b + (27)*c), 0 + ((27)*a + (0)*b + (0)*c), 0 + ((0)*a + (27)*b + (0)*c)) = (-5,16,112) ↔ (a,b,c) = (432/729, 3024/729, -135/729)
    constructor
    · intro h; simp only [Prod.mk.injEq] at h ⊢; exact ⟨by grind,by grind,by grind⟩
    · intro h; simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl,rfl,rfl⟩; simp only [Prod.mk.injEq]; exact ⟨by grind,by grind,by grind⟩
  · change (18 + ((-9)*a + (18)*b + (18)*c), 18 + ((18)*a + (18)*b + (-9)*c), 18 + ((18)*a + (-9)*b + (18)*c)) = (-5,16,112) ↔ (a,b,c) = (1863/729, -1296/729, 1296/729)
    constructor
    · intro h; simp only [Prod.mk.injEq] at h ⊢; exact ⟨by grind,by grind,by grind⟩
    · intro h; simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl,rfl,rfl⟩; simp only [Prod.mk.injEq]; exact ⟨by grind,by grind,by grind⟩
  · change (36 + ((-27)*a + (0)*b + (0)*c), 36 + ((0)*a + (0)*b + (-27)*c), 36 + ((0)*a + (-27)*b + (0)*c)) = (-5,16,112) ↔ (a,b,c) = (1107/729, -2052/729, 540/729)
    constructor
    · intro h; simp only [Prod.mk.injEq] at h ⊢; exact ⟨by grind,by grind,by grind⟩
    · intro h; simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl,rfl,rfl⟩; simp only [Prod.mk.injEq]; exact ⟨by grind,by grind,by grind⟩
  · change (54 + ((-18)*a + (-18)*b + (9)*c), 54 + ((9)*a + (-18)*b + (-18)*c), 54 + ((-18)*a + (9)*b + (-18)*c)) = (-5,16,112) ↔ (a,b,c) = (-324/729, 2268/729, -891/729)
    constructor
    · intro h; simp only [Prod.mk.injEq] at h ⊢; exact ⟨by grind,by grind,by grind⟩
    · intro h; simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl,rfl,rfl⟩; simp only [Prod.mk.injEq]; exact ⟨by grind,by grind,by grind⟩
  · change (72 + ((-27)*a + (0)*b + (0)*c), 72 + ((0)*a + (0)*b + (-27)*c), 72 + ((0)*a + (-27)*b + (0)*c)) = (-5,16,112) ↔ (a,b,c) = (2079/729, -1080/729, 1512/729)
    constructor
    · intro h; simp only [Prod.mk.injEq] at h ⊢; exact ⟨by grind,by grind,by grind⟩
    · intro h; simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl,rfl,rfl⟩; simp only [Prod.mk.injEq]; exact ⟨by grind,by grind,by grind⟩
  · change (90 + ((-9)*a + (18)*b + (18)*c), 90 + ((18)*a + (18)*b + (-9)*c), 90 + ((18)*a + (-9)*b + (18)*c)) = (-5,16,112) ↔ (a,b,c) = (-81/729, -3240/729, -648/729)
    constructor
    · intro h; simp only [Prod.mk.injEq] at h ⊢; exact ⟨by grind,by grind,by grind⟩
    · intro h; simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl,rfl,rfl⟩; simp only [Prod.mk.injEq]; exact ⟨by grind,by grind,by grind⟩
  · change (96 + ((-3)*a + (24)*b + (-12)*c), 60 + ((-12)*a + (-12)*b + (-21)*c), 96 + ((24)*a + (-3)*b + (-12)*c)) = (-5,16,112) ↔ (a,b,c) = (1215/729, -1944/729, 1944/729)
    constructor
    · intro h; simp only [Prod.mk.injEq] at h ⊢; exact ⟨by grind,by grind,by grind⟩
    · intro h; simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl,rfl,rfl⟩; simp only [Prod.mk.injEq]; exact ⟨by grind,by grind,by grind⟩
  · change (70 + ((-2)*a + (-14)*b + (23)*c), 46 + ((-26)*a + (7)*b + (2)*c), 106 + ((7)*a + (22)*b + (14)*c)) = (-5,16,112) ↔ (a,b,c) = (972/729, 972/729, -1701/729)
    constructor
    · intro h; simp only [Prod.mk.injEq] at h ⊢; exact ⟨by grind,by grind,by grind⟩
    · intro h; simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl,rfl,rfl⟩; simp only [Prod.mk.injEq]; exact ⟨by grind,by grind,by grind⟩
  · change (44 + ((-3)*a + (-12)*b + (24)*c), 32 + ((-12)*a + (-21)*b + (-12)*c), 116 + ((24)*a + (-12)*b + (-3)*c)) = (-5,16,112) ↔ (a,b,c) = (243/729, 972/729, -972/729)
    constructor
    · intro h; simp only [Prod.mk.injEq] at h ⊢; exact ⟨by grind,by grind,by grind⟩
    · intro h; simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl,rfl,rfl⟩; simp only [Prod.mk.injEq]; exact ⟨by grind,by grind,by grind⟩
  · change (18 + ((23)*a + (-2)*b + (14)*c), 18 + ((2)*a + (-26)*b + (-7)*c), 126 + ((14)*a + (7)*b + (-22)*c)) = (-5,16,112) ↔ (a,b,c) = (-729/729, 0/729, 0/729)
    constructor
    · intro h; simp only [Prod.mk.injEq] at h ⊢; exact ⟨by grind,by grind,by grind⟩
    · intro h; simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl,rfl,rfl⟩; simp only [Prod.mk.injEq]; exact ⟨by grind,by grind,by grind⟩

-- The image pin has a source in exactly two tagged closed octahedra.
theorem closed_facet_iff (i : Fin 14) :
    (∃ a b c : Rat, closedMember a b c ∧ point (atChart i) a b c = (-5,16,112)) ↔
    i.val = 0 ∨ i.val = 13 := by
  rcases i with ⟨i,hi⟩
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [exact_inverse, Prod.mk.injEq]
    unfold closedMember
    constructor
    · rintro ⟨a,b,c,h,rfl,rfl,rfl⟩
      revert h
      decide +kernel
    · intro h
      first | (exact ⟨_,_,_,by decide +kernel,rfl,rfl,rfl⟩) | (exfalso; exact (by decide : ¬ (_ ∨ _)) h)

def sourcePoint (ch : Chart) (a b c : Rat) : List Rat :=
  [0,1,2,3].map fun k => Rat.ofInt ch.src[k]! + qdot (ch.srcAxes.map (·[k]!)) a b c
def chartReading (i : Fin 14) (x : List Rat) : Prop :=
  ∃ a b c : Rat, closedMember a b c ∧ point (atChart i) a b c = (-5,16,112) ∧
    x = sourcePoint (atChart i) a b c

theorem tagged_source_iff (i : Fin 14) (x : List Rat) :
    chartReading i x ↔
    (i.val = 0 ∧ x = [-214/243, 2, 16/243, 224/243]) ∨
    (i.val = 13 ∧ x = [0,0,-2,2]) := by
  constructor
  · rintro ⟨a,b,c,hm,hp,rfl⟩
    have hi := (closed_facet_iff i).mp ⟨a,b,c,hm,hp⟩
    rcases i with ⟨i, hib⟩
    rcases hi with (hi | hi) <;> change i = _ at hi <;> subst i
    · have hp' := (exact_inverse ⟨0,by decide⟩ a b c).mp hp
      simp only [Prod.mk.injEq] at hp'
      rcases hp' with ⟨rfl,rfl,rfl⟩
      exact Or.inl ⟨rfl,by change sourcePoint (atChart ⟨0,by decide⟩) _ _ _ = _; decide +kernel⟩
    · have hp' := (exact_inverse ⟨13,by decide⟩ a b c).mp hp
      simp only [Prod.mk.injEq] at hp'
      rcases hp' with ⟨rfl,rfl,rfl⟩
      exact Or.inr ⟨rfl,by change sourcePoint (atChart ⟨13,by decide⟩) _ _ _ = _; decide +kernel⟩
  · intro hs
    rcases i with ⟨i, hib⟩
    rcases hs with (⟨hi,rfl⟩ | ⟨hi,rfl⟩) <;> change i = _ at hi <;> subst i
    · exact ⟨321/729,-24/729,-336/729,by unfold closedMember; decide +kernel, (exact_inverse ⟨0,by decide⟩ _ _ _).mpr rfl, by change _ = sourcePoint (atChart ⟨0,by decide⟩) _ _ _; decide +kernel⟩
    · exact ⟨-729/729,0/729,0/729,by unfold closedMember; decide +kernel, (exact_inverse ⟨13,by decide⟩ _ _ _).mpr rfl, by change _ = sourcePoint (atChart ⟨13,by decide⟩) _ _ _; decide +kernel⟩

#print axioms tagged_source_iff

end Symbolic
#print axioms exact_inverse
#print axioms closed_facet_iff
end SignalY.Cell24ChainRecovery

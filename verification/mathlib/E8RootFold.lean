import Std

/-! One reflection of the standard E8 roots. All coordinates are doubled. -/
namespace SignalY.E8RootFold

structure Root where
  x : Int
  y : Int
  tail : List Int
  deriving Repr, DecidableEq, BEq

structure Shadow where
  sum : Int
  tail : List Int
  deriving Repr, DecidableEq, BEq

def reflect (p : Root) : Root := ⟨p.y, p.x, p.tail⟩
def shadow (p : Root) : Shadow := ⟨p.x + p.y, p.tail⟩
def normal (p : Root) : Int := p.x - p.y

def fold (p : Root) : Root := if p.x ≤ p.y then p else reflect p

def side (p : Root) : Bool := decide (p.y < p.x)

def recover (p : Root) (wasReflected : Bool) : Root :=
  if wasReflected then reflect p else p

theorem reflect_twice (p : Root) : reflect (reflect p) = p := by
  cases p
  rfl

theorem same_shadow (p : Root) : shadow (reflect p) = shadow p := by
  cases p
  simp [shadow, reflect, Int.add_comm]

theorem fold_recovers (p : Root) : recover (fold p) (side p) = p := by
  by_cases h : p.x ≤ p.y
  · have hn : ¬ p.y < p.x := by omega
    simp [fold, recover, side, h, hn]
  · have hp : p.y < p.x := by omega
    simp [fold, recover, side, h, hp, reflect_twice]

theorem shadow_and_normal_recover (p q : Root)
    (hs : shadow p = shadow q) (hn : normal p = normal q) : p = q := by
  cases p with
  | mk x y t =>
    cases q with
    | mk u v w =>
      have hsum := congrArg Shadow.sum hs
      have ht := congrArg Shadow.tail hs
      change x + y = u + v at hsum
      change x - y = u - v at hn
      change t = w at ht
      have hx : x = u := by omega
      have hy : y = v := by omega
      cases hx
      cases hy
      cases ht
      rfl

def delta (a b : Root) : Root :=
  ⟨b.x - a.x, b.y - a.y, List.zipWith Int.sub b.tail a.tail⟩

def shift (p t : Root) : Root :=
  ⟨p.x + t.x, p.y + t.y, List.zipWith Int.add p.tail t.tail⟩

def shadowDelta (a b : Shadow) : Shadow :=
  ⟨b.sum - a.sum, List.zipWith Int.sub b.tail a.tail⟩

theorem displacement_projects (a b : Root) :
    shadow (delta a b) = shadowDelta (shadow a) (shadow b) := by
  have h : (b.x - a.x) + (b.y - a.y) = (b.x + b.y) - (a.x + a.y) := by omega
  simp [shadow, delta, shadowDelta, h]


private theorem tail_shift_cancel (a b t : List Int)
    (ha : a.length = t.length) (hb : b.length = t.length) :
    List.zipWith Int.sub (List.zipWith Int.add b t) (List.zipWith Int.add a t) =
      List.zipWith Int.sub b a := by
  induction t generalizing a b with
  | nil =>
      cases a <;> cases b <;> simp_all [List.zipWith]
  | cons z t ih =>
      cases a with
      | nil => simp at ha
      | cons x a =>
          cases b with
          | nil => simp at hb
          | cons y b =>
              have ha' : a.length = t.length := by simpa using ha
              have hb' : b.length = t.length := by simpa using hb
              have h : Int.sub (y + z) (x + z) = Int.sub y x := by
                change (y + z) - (x + z) = y - x
                omega
              simp [List.zipWith, h, ih a b ha' hb']

theorem common_shift_keeps_delta (a b t : Root)
    (ha : a.tail.length = t.tail.length) (hb : b.tail.length = t.tail.length) :
    delta (shift a t) (shift b t) = delta a b := by
  have hx : (b.x + t.x) - (a.x + t.x) = b.x - a.x := by omega
  have hy : (b.y + t.y) - (a.y + t.y) = b.y - a.y := by omega
  simp [delta, shift, hx, hy, tail_shift_cancel a.tail b.tail t.tail ha hb]

private def signs : List Int := [-1, 1]

def integralRoots : List Root :=
  (List.range 8).flatMap fun i =>
    (List.range 8).flatMap fun j =>
      if i < j then signs.flatMap fun s => signs.map fun t =>
        let f := fun k => if k = i then 2*s else if k = j then 2*t else 0
        ⟨f 0, f 1, ((List.range 8).drop 2).map f⟩
      else []

private def signWords : Nat → List (List Int)
  | 0 => [[]]
  | n+1 => (signWords n).flatMap fun w => signs.map fun s => s :: w

def halfRoots : List Root := (signWords 8).filterMap fun w =>
  match w with
  | x :: y :: tail =>
      if (w.filter (· == (-1 : Int))).length % 2 == 0 then some ⟨x,y,tail⟩ else none
  | _ => none

def roots : List Root := integralRoots ++ halfRoots

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem root_counts :
    integralRoots.length = 112 ∧ halfRoots.length = 128 ∧ roots.length = 240 := by
  decide +kernel

theorem distinct_roots : roots.eraseDups.length = 240 := by
  decide +kernel

theorem reflection_closes :
    (roots.all fun p => roots.contains (reflect p)) = true := by
  decide +kernel

theorem fold_counts :
    (roots.filter fun p => p.x == p.y).length = 126 ∧
    (roots.filter side).length = 57 ∧
    (roots.map fold).eraseDups.length = 183 ∧
    (roots.map shadow).eraseDups.length = 183 := by
  decide +kernel

def alpha : Root := ⟨2,-2,[0,0,0,0,0,0]⟩
def witnessPair : Root × Root := (alpha, reflect alpha)

theorem projected_pair_collision :
    witnessPair.1 ≠ witnessPair.2 ∧
    shadow witnessPair.1 = shadow witnessPair.2 ∧
    normal witnessPair.1 = 4 ∧ normal witnessPair.2 = -4 := by
  decide +kernel

#print axioms fold_recovers
#print axioms shadow_and_normal_recover
#print axioms displacement_projects
#print axioms common_shift_keeps_delta
#print axioms root_counts
#print axioms distinct_roots
#print axioms reflection_closes
#print axioms fold_counts
#print axioms projected_pair_collision

end SignalY.E8RootFold

import SignalY.AffineEuclideanRecovery
namespace SignalY.NiemeierGlue
open EuclideanFamilies
 def g : List (List Int) := gram basisE6
 def p : List Int := [4,5,6,3,4,2]
 def dot6 (a b : List Int) : Int := (a.zip b).foldl (fun s (x,y) => s+x*y) 0
 theorem dual_pair : g.map (dot6 p) = [0,0,0,0,3,0] := by decide
 theorem dual_norm : dot6 p (g.map (dot6 p)) = 12 := by decide
 theorem base_det : determinant 6 g = 3 := detE6
 theorem glue_index_arithmetic : (3:Int)^4 = 9^2 := by decide
end SignalY.NiemeierGlue
namespace SignalY.NiemeierGlue
open EuclideanFamilies
-- Replace the first coefficient of blocks zero and one by glue generators.
-- Use p reduced by three times the first basis vector, so its pivot is one.
def q : List Int := [1,5,6,3,4,2]
def unit (i : Nat) : List Int := (List.range 24).map (fun j => if i=j then 3 else 0)
def glueRow (a b : Int) : List Int := q.map (a*.) ++ q.map (b*.) ++ q.map ((a+b)*.) ++ q.map ((a+2*b)*.)
def rows : List (List Int) := (List.range 24).map (fun i => if i=0 then glueRow 1 0 else if i=6 then glueRow 0 1 else unit i)
def pair24 (a b : List Int) : Int := (List.range 4).foldl (fun s j => s + dot6 (a.drop (6*j) |>.take 6) (g.map (dot6 (b.drop (6*j) |>.take 6)))) 0
def gram24 : List (List Int) := rows.map (fun a => rows.map (fun b => pair24 a b / 9))
theorem integral_gram : rows.all (fun a => rows.all (fun b => pair24 a b % 9 == 0)) = true := by decide
theorem even_basis : rows.all (fun a => pair24 a a % 18 == 0) = true := by decide
theorem pivot_index : (3:Int)^22 * 9 = 3^24 := by decide
#print axioms integral_gram
#print axioms even_basis
end SignalY.NiemeierGlue
namespace SignalY.NiemeierGlue
-- Fraction-free elimination, with explicit exact-division checks.
def entry (m : List (List Int)) (i j : Nat) : Int := (m[i]?.getD [])[j]?.getD 0
def bareiss : Nat -> Int -> List (List Int) -> Option Int
| 0, _, _ => some 1
| 1, _, m => some (entry m 0 0)
| n+2, d, m => do
  let p := entry m 0 0
  if p = 0 || d = 0 then none else
  let numer := (List.range (n+1)).map (fun i => (List.range (n+1)).map (fun j => p * entry m (i+1) (j+1) - entry m (i+1) 0 * entry m 0 (j+1)))
  if numer.all (fun r => r.all (fun x => x % d == 0)) then bareiss (n+1) p (numer.map (List.map (fun x => x/d))) else none
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem gram24_elimination : bareiss 24 1 gram24 = some 1 := by native_decide
#print axioms gram24_elimination
end SignalY.NiemeierGlue
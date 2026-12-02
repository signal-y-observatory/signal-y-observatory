import SignalY
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000
namespace ExternalAudit007
open SignalY.Recovery
 def square : List (List Nat) := [[0,1,2],[3,4,5],[6,7,8],[0,3,6],[1,4,7],[2,5,8]]
 def pentagram : List (List Nat) := [[0,1,2,6],[0,4,5,7],[3,1,5,8],[3,4,2,9],[6,7,8,9]]
 def response (a : Nat) (c : List Nat) (neg : Bool) : Bool := c.foldl (fun b i => b != a.testBit i) neg
 def violations (cs : List (List Nat)) (a : Nat) : Nat := ((cs.zipIdx).filter (fun (c,i) => response a c (i+1 == cs.length))).length
 theorem square_min : (List.range 512).all (fun a => 1 <= violations square a) = true := by decide
 theorem pentagram_min : (List.range 1024).all (fun a => 1 <= violations pentagram a) = true := by decide
 theorem square_witness : violations square 0 = 1 := by decide
 theorem pentagram_witness : violations pentagram 0 = 1 := by decide
 theorem square_recover : encode 6 (decode 6 511) = 511 := reconstruct 6 511 (by decide)
 theorem pentagram_recover : encode 7 (decode 7 1023) = 1023 := reconstruct 7 1023 (by decide)
#print axioms square_min
#print axioms pentagram_min
#print axioms square_witness
#print axioms pentagram_witness
#print axioms square_recover
#print axioms pentagram_recover
end ExternalAudit007


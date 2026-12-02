import SignalY
namespace ExternalAudit009
 def compose (a b : Int × Int) : Int × Int := (a.1*b.1+a.2*b.2,a.1*b.2+a.2*b.1)
 theorem balance_comp (a b : Int × Int) : (compose a b).1 - (compose a b).2 = (a.1-a.2)*(b.1-b.2) := by
  simp [compose, Int.sub_mul, Int.mul_sub]; omega
 theorem total_comp (a b : Int × Int) : (compose a b).1 + (compose a b).2 = (a.1+a.2)*(b.1+b.2) := by
  simp [compose, Int.add_mul, Int.mul_add]; omega
 def square : List (List Nat) := [[0,1,2],[3,4,5],[6,7,8],[0,3,6],[1,4,7],[2,5,8]]
 def pentagram : List (List Nat) := [[0,1,2,6],[0,4,5,7],[3,1,5,8],[3,4,2,9],[6,7,8,9]]
 def response (a : Nat) (c : List Nat) (neg : Bool) : Bool := c.foldl (fun b i => b != a.testBit i) neg
 def violations (cs : List (List Nat)) (a : Nat) : Nat := ((cs.zipIdx).filter (fun (c,i) => response a c (i+1 == cs.length))).length
 set_option maxRecDepth 12000 in
 set_option maxHeartbeats 2000000 in
 theorem square_balance : (List.range 512).all (fun a => let b : Int := 7-2*(violations square a : Int); decide (-5 <= b /\ b <= 5)) = true := by decide
 set_option maxRecDepth 12000 in
 set_option maxHeartbeats 2000000 in
 theorem pentagram_balance : (List.range 1024).all (fun a => let b : Int := 6-2*(violations pentagram a : Int); decide (-4 <= b /\ b <= 4)) = true := by decide
#print axioms balance_comp
#print axioms total_comp
#print axioms square_balance
#print axioms pentagram_balance
end ExternalAudit009
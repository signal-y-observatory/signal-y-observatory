import SignalY
namespace ExternalAudit008
 def compose (a b : Int × Int) : Int × Int := (a.1*b.1+a.2*b.2,a.1*b.2+a.2*b.1)
 def copies (a : Int × Int) : Nat -> Int × Int
 | 0 => (1,0)
 | k+1 => compose (copies a k) a
 theorem total (a : Int × Int) (k : Nat) : (copies a k).1 + (copies a k).2 = (a.1+a.2)^k := by
  induction k with
  | zero => simp [copies]
  | succ k ih => simp only [copies, compose, Int.pow_succ]; rw [← ih]; simp [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub] <;> omega
 theorem balance (a : Int × Int) (k : Nat) : (copies a k).1 - (copies a k).2 = (a.1-a.2)^k := by
  induction k with
  | zero => simp [copies]
  | succ k ih => simp only [copies, compose, Int.pow_succ]; rw [← ih]; simp [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub] <;> omega
 theorem negative_count (a : Int × Int) (k : Nat) : 2*(copies a k).2 = (a.1+a.2)^k-(a.1-a.2)^k := by
  rw [← total a k, ← balance a k]; omega
 theorem square (k : Nat) : 2*(copies (6,1) k).2 = 7^k-5^k := by simpa using negative_count (6,1) k
 theorem pentagram (k : Nat) : 2*(copies (5,1) k).2 = 6^k-4^k := by simpa using negative_count (5,1) k
#print axioms square
#print axioms pentagram
end ExternalAudit008

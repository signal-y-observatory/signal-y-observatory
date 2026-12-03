import SetspaceMultiplicityTrace
namespace SignalY.SetspaceMersenneTrace
open SignalY.SetspaceMasterTrace SignalY.SetspaceMultiplicityTrace
def boundaryIndex (d : ℕ) : ℕ := 2^(d+1)-2
theorem boundaryIndex_add (d : ℕ) : boundaryIndex d + 1 = 2^(d+1)-1 := by
  unfold boundaryIndex
  have h : 2 ≤ (2:ℕ)^(d+1) := by
    rw [pow_succ]
    have hp : 0 < (2:ℕ)^d := by positivity
    omega
  omega
theorem boundaryIndex_injective : Function.Injective boundaryIndex := by
  intro a b h
  have hh := congrArg (fun x : ℕ => x+1) h
  rw [boundaryIndex_add, boundaryIndex_add] at hh
  have ha : 0 < (2:ℕ)^(a+1) := by positivity
  have hb : 0 < (2:ℕ)^(b+1) := by positivity
  have he : (2:ℕ)^(a+1) = 2^(b+1) := by omega
  have := Nat.pow_right_injective (by decide : 1 < (2:ℕ)) he
  omega
theorem boundary_range (n : ℕ) : boundary (n+1) ↔ n ∈ Set.range boundaryIndex := by
  constructor
  · rintro ⟨d,hd⟩
    exact ⟨d, by have h := boundaryIndex_add d; omega⟩
  · rintro ⟨d,rfl⟩
    exact ⟨d,boundaryIndex_add d⟩
theorem mersenne_term (s : ℂ) (d : ℕ) :
    correction s (boundaryIndex d) = power (2^(d+1)-1) (-s) := by
  classical
  have h : boundary (boundaryIndex d+1) := ⟨d,boundaryIndex_add d⟩
  unfold correction
  rw [if_pos h, boundaryIndex_add]
#print axioms boundaryIndex_add
#print axioms boundaryIndex_injective
#print axioms boundary_range
#print axioms mersenne_term
end SignalY.SetspaceMersenneTrace

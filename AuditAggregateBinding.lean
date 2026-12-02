import SignalY
namespace ExternalAudit011
 def compose (a b : Int × Int) : Int × Int := (a.1*b.1+a.2*b.2,a.1*b.2+a.2*b.1)
 def aggregate : List (Int × Int) -> Int × Int
 | [] => (1,0)
 | x::xs => compose x (aggregate xs)
 theorem invariants (xs : List (Int × Int)) (t b : Nat) (ht : forall x, x ∈ xs -> x.1+x.2 = (t : Int)) (hb : forall x, x ∈ xs -> (x.1-x.2).natAbs <= b) : (aggregate xs).1+(aggregate xs).2 = (t : Int)^xs.length ∧ ((aggregate xs).1-(aggregate xs).2).natAbs <= b^xs.length := by
  induction xs with
  | nil => simp [aggregate]
  | cons x xs ih =>
    have hx := ht x (by simp)
    have hy := hb x (by simp)
    obtain ⟨it,ib⟩ := ih (fun y hy => ht y (by simp [hy])) (fun y hy => hb y (by simp [hy]))
    constructor
    · have e : (compose x (aggregate xs)).1+(compose x (aggregate xs)).2 = (x.1+x.2)*((aggregate xs).1+(aggregate xs).2) := by simp [compose, Int.add_mul, Int.mul_add]; omega
      simp only [aggregate, List.length_cons]; rw [e,hx,it,Int.pow_succ,Int.mul_comm]
    · have e : (compose x (aggregate xs)).1-(compose x (aggregate xs)).2 = (x.1-x.2)*((aggregate xs).1-(aggregate xs).2) := by simp [compose, Int.sub_mul, Int.mul_sub]; omega
      simp only [aggregate,List.length_cons]; rw [e,Int.natAbs_mul,Nat.pow_succ,Nat.mul_comm (b^xs.length) b]; exact Nat.mul_le_mul hy ib
#print axioms invariants
end ExternalAudit011
namespace ExternalAudit011
 theorem prefix_invariants (xs : List (Int × Int)) (n t b : Nat)
    (ht : ∀ x, x ∈ xs → x.1+x.2 = (t : Int))
    (hb : ∀ x, x ∈ xs → (x.1-x.2).natAbs ≤ b) :
    (aggregate (xs.take n)).1+(aggregate (xs.take n)).2 = (t : Int)^(xs.take n).length ∧
    ((aggregate (xs.take n)).1-(aggregate (xs.take n)).2).natAbs ≤ b^(xs.take n).length := by
  apply invariants
  · intro x hx; exact ht x (List.mem_of_mem_take hx)
  · intro x hx; exact hb x (List.mem_of_mem_take hx)
#print axioms prefix_invariants
end ExternalAudit011
namespace ExternalAudit011
open SignalY.Recovery SignalY.ThreeLatticeSequence
 def orderedRoot (xs : List (Int × Int)) : Tracework.Rel Nat (Int × Int) := fun i x => xs[i]? = some x
 theorem locked_prefix {n k : Nat} (xs : List (Int × Int))
    (s : LockedState Nat (Int × Int) (orderedRoot xs) (k+n)) (i : Nat) (x : Int × Int) :
    (advance s).relation i x ↔ xs[i]? = some x := by
  rw [advance_locked s]
  rfl
 theorem locked_aggregate {n k : Nat} (xs : List (Int × Int))
    (s : LockedState Nat (Int × Int) (orderedRoot xs) (k+n)) (p : Word n) :
    (advance s).relation = orderedRoot xs ∧
    ((advance s).carrier p ↔ SignalY.RecursiveAffine.Hull (SignalY.AffineProjection.Image n k s.carrier) p) :=
  ⟨advance_locked s, advance_alignment s p⟩
#print axioms locked_prefix
#print axioms locked_aggregate
end ExternalAudit011
namespace ExternalAudit011
 def endpointRoot (xs : List (Int × Int)) : Tracework.Rel Nat Int := fun j v => ∃ i x, xs[i]? = some x ∧ ((j = 2*i ∧ v = x.1) ∨ (j = 2*i+1 ∧ v = x.2))
 theorem endpoint_pair (xs : List (Int × Int)) (i : Nat) (a b : Int) :
    xs[i]? = some (a,b) ↔ endpointRoot xs (2*i) a ∧ endpointRoot xs (2*i+1) b := by
  constructor
  · intro h
    exact ⟨⟨i,(a,b),h,Or.inl ⟨rfl,rfl⟩⟩,⟨i,(a,b),h,Or.inr ⟨rfl,rfl⟩⟩⟩
  · rintro ⟨⟨j,x,hx,hj⟩,⟨k,y,hy,hk⟩⟩
    rcases hj with ⟨hj,ha⟩ | ⟨hj,ha⟩ <;> rcases hk with ⟨hk,hb⟩ | ⟨hk,hb⟩
    · omega
    · have e : j = i := by omega
      have f : k = i := by omega
      subst j; subst k
      have g : x = y := Option.some.inj (hx.symm.trans hy)
      subst y
      cases x
      simp_all
    · omega
    · omega
#print axioms endpoint_pair
end ExternalAudit011
namespace ExternalAudit011
open SignalY.Recovery SignalY.ThreeLatticeSequence
 theorem moving_endpoint_pair {n k : Nat} (xs : List (Int × Int))
    (s : LockedState Nat Int (endpointRoot xs) (k+n)) (i : Nat) (a b : Int) :
    xs[i]? = some (a,b) ↔ (advance s).relation (2*i) a ∧ (advance s).relation (2*i+1) b := by
  rw [advance_locked s]
  exact endpoint_pair xs i a b
#print axioms moving_endpoint_pair
end ExternalAudit011
namespace ExternalAudit011
 theorem endpoint_capacity (x : Nat) (h : x < 2^64) : x < 3^41 := by omega
 theorem endpoint_residue (x : Nat) (h : x < 2^64) : x % 3^41 = x := Nat.mod_eq_of_lt (endpoint_capacity x h)
#print axioms endpoint_capacity
#print axioms endpoint_residue
end ExternalAudit011
namespace ExternalAudit011
 def signedEncode (x : Int) : Int := if x < 0 then x + 2^64 else x
 def signedDecode (x : Int) : Int := if x < 2^63 then x else x - 2^64
 theorem signed_roundtrip (x : Int) (lo : -(2^63) ≤ x) (hi : x < 2^63) : signedDecode (signedEncode x) = x := by
  unfold signedDecode signedEncode
  split <;> (try split) <;> omega
 theorem signed_capacity (x : Int) (lo : -(2^63) ≤ x) (hi : x < 2^63) : 0 ≤ signedEncode x ∧ signedEncode x < 2^64 := by
  unfold signedEncode
  split <;> omega
#print axioms signed_roundtrip
#print axioms signed_capacity
end ExternalAudit011
import SetspaceDivisorCarrier
import SetspaceDivisorBijection
namespace SignalY.SetspaceDivisorEquiv
abbrev D (n : ℕ) := {d : ℕ // d ∈ n.divisors}
def encode (m n : ℕ) (x : D m × D n) : D (m*n) :=
  ⟨x.1.val*x.2.val, SetspaceDivisorCarrier.combine m n _ _ x.1.property x.2.property⟩
def decode (m n : ℕ) (hm : m ≠ 0) (hn : n ≠ 0) (d : D (m*n)) : D m × D n :=
  (⟨d.val.gcd m, Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _,hm⟩⟩,
   ⟨d.val.gcd n, Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _,hn⟩⟩)
theorem left_inverse (m n : ℕ) (hc : m.Coprime n) (hm : m ≠ 0) (hn : n ≠ 0)
    (x : D m × D n) : decode m n hm hn (encode m n x) = x := by
  apply Prod.ext
  · apply Subtype.ext
    exact SetspaceDivisorBijection.recover_left m n _ _ hc
      (Nat.mem_divisors.mp x.1.property).1 (Nat.mem_divisors.mp x.2.property).1
  · apply Subtype.ext
    exact SetspaceDivisorBijection.recover_right m n _ _ hc
      (Nat.mem_divisors.mp x.1.property).1 (Nat.mem_divisors.mp x.2.property).1
theorem right_inverse (m n : ℕ) (hc : m.Coprime n) (hm : m ≠ 0) (hn : n ≠ 0)
    (d : D (m*n)) : encode m n (decode m n hm hn d) = d := by
  apply Subtype.ext
  exact SetspaceDivisorCarrier.recover m n d.val hc (Nat.mem_divisors.mp d.property).1
def equiv (m n : ℕ) (hc : m.Coprime n) (hm : m ≠ 0) (hn : n ≠ 0) :
    (D m × D n) ≃ D (m*n) where
  toFun := encode m n
  invFun := decode m n hm hn
  left_inv := left_inverse m n hc hm hn
  right_inv := right_inverse m n hc hm hn
#print axioms left_inverse
#print axioms right_inverse
#print axioms equiv
end SignalY.SetspaceDivisorEquiv

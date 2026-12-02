import SignalY.AffineLinearReconstruction
namespace SignalY.AffineRankCertificate
open SignalY.AffineLinearCarrier SignalY.AffineLinearReconstruction

def scaledInverse {n m : Nat} (f : Carrier n → Carrier m) (g : Carrier m → Carrier n) (d : Int) : Prop :=
  ∀ x i, g (f x) i = d * x i

theorem scaled_exact {n m : Nat} (f : Carrier n → Carrier m) (g : Carrier m → Carrier n)
    (d : Int) (hd : d ≠ 0) (h : scaledInverse f g d) : Function.Injective f := by
  intro a b e
  funext i
  have he := congrArg (fun x => g x i) e
  rw [h a i, h b i] at he
  exact Int.eq_of_mul_eq_mul_left hd he

theorem scaled_trivial_kernel {n m : Nat} (f : Carrier n → Carrier m) (g : Carrier m → Carrier n)
    (hf : Preserves f) (d : Int) (hd : d ≠ 0) (h : scaledInverse f g d) :
    ∀ v, f v = f (zero n) → v = zero n :=
  (exact_iff_trivial_kernel f hf).1 (scaled_exact f g d hd h)

theorem doubling_injective : Function.Injective (fun x : Int => 2*x) := by
  intro a b h
  change (2 : Int)*a = 2*b at h
  exact Int.eq_of_mul_eq_mul_left (by decide : (2 : Int) ≠ 0) h

theorem doubling_no_integer_linear_inverse : ¬ ∃ k : Int, ∀ x : Int, k * (2*x) = x := by
  rintro ⟨k,h⟩
  have e := h 1
  simp at e
  omega

#print axioms scaled_exact
#print axioms scaled_trivial_kernel
#print axioms doubling_injective
#print axioms doubling_no_integer_linear_inverse
end SignalY.AffineRankCertificate

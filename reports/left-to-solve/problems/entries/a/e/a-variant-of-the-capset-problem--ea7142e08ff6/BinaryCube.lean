import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-! The binary cube in ternary space refutes the dimension-independent reading
of https://mathoverflow.net/questions/362228/a-variant-of-the-capset-problem. -/

namespace MidpointTriangle

def bit (b : Bool) : ZMod 3 := if b then 1 else 0

def encode (n : ℕ) : (Fin n → Bool) ↪ (Fin n → ZMod 3) where
  toFun b i := bit (b i)
  inj' := by
    intro a b h
    funext i
    have hi : bit (a i) = bit (b i) := congrFun h i
    cases ha : a i <;> cases hb : b i <;> simp [ha, hb, bit] at hi ⊢

def cube (n : ℕ) : Finset (Fin n → ZMod 3) :=
  Finset.univ.map (encode n)

theorem cube_card (n : ℕ) : (cube n).card = 2 ^ n := by
  simp [cube]

private theorem bit_midpoint :
    ∀ x y a : Bool, bit x + bit y = 2 • bit a → x = y := by
  decide

theorem cube_midpoint {n : ℕ} {x y a : Fin n → ZMod 3}
    (hx : x ∈ cube n) (hy : y ∈ cube n) (ha : a ∈ cube n)
    (h : x + y = 2 • a) : x = y := by
  obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨v, _, rfl⟩ := Finset.mem_map.mp hy
  obtain ⟨w, _, rfl⟩ := Finset.mem_map.mp ha
  funext i
  have hi : bit (u i) + bit (v i) = 2 • bit (w i) := congrFun h i
  change bit (u i) = bit (v i)
  exact congrArg bit (bit_midpoint (u i) (v i) (w i) hi)

/-- The midpoint-triangle restriction of the pinned statement at p = 3. -/
def OnlyDegenerate (n : ℕ) (A : Finset (Fin n → ZMod 3)) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A,
    x + y = 2 • a → x + z = 2 • b → y + z = 2 • c → x = y ∨ x = z ∨ y = z

theorem cube_onlyDegenerate (n : ℕ) : OnlyDegenerate n (cube n) := by
  intro x hx y hy z _ a ha b _ c _ h _ _
  exact Or.inl (cube_midpoint hx hy ha h)

/-- No real constant bounds the cube cardinalities in all dimensions. -/
theorem cube_beats_bound (B : ℝ) :
    ∃ n : ℕ, B < ((cube n).card : ℝ) := by
  obtain ⟨n, hn⟩ := exists_nat_gt B
  refine ⟨n, hn.trans ?_⟩
  rw [cube_card]
  exact_mod_cast (Nat.lt_two_pow_self : n < 2 ^ n)

theorem printed_bound_false :
    ¬ ∃ θ : ℝ, θ < 3 ∧ ∀ n : ℕ, ∀ A : Finset (Fin n → ZMod 3),
      OnlyDegenerate n A → (A.card : ℝ) ≤ θ ^ (3 : ℕ) := by
  rintro ⟨θ, _, h⟩
  obtain ⟨n, hn⟩ := cube_beats_bound (θ ^ (3 : ℕ))
  exact (not_lt_of_ge (h n (cube n) (cube_onlyDegenerate n))) hn

end MidpointTriangle

#print axioms MidpointTriangle.cube_card
#print axioms MidpointTriangle.cube_onlyDegenerate
#print axioms MidpointTriangle.printed_bound_false

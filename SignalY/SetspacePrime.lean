import SignalY.SetspaceSaturation
namespace SignalY.SetspacePrime
def Closed (M : Nat → Prop) : Prop :=
  M 1 ∧ ∀ a b, M a → M b → M (a*b)
def LeastMissing (M : Nat → Prop) (p : Nat) : Prop :=
  1 < p ∧ ¬ M p ∧ ∀ n, 1 < n → n < p → M n
def Irreducible (p : Nat) : Prop :=
  1 < p ∧ ∀ a b, 1 < a → 1 < b → a*b ≠ p
theorem least_irreducible (M : Nat → Prop) (p : Nat)
    (hc : Closed M) (hp : LeastMissing M p) : Irreducible p := by
  refine ⟨hp.1, ?_⟩
  intro a b ha hb he
  have hpa : a < p := by
    have h := Nat.mul_le_mul_left a (show 2 ≤ b by omega)
    omega
  have hpb : b < p := by
    have h := Nat.mul_le_mul_right b (show 2 ≤ a by omega)
    omega
  have hma := hp.2.2 a ha hpa
  have hmb := hp.2.2 b hb hpb
  have hm := hc.2 a b hma hmb
  rw [he] at hm
  exact hp.2.1 hm
def extend (M : Nat → Prop) (p : Nat) (n : Nat) : Prop :=
  ∃ m e : Nat, M m ∧ n = m*p^e
theorem extend_retains (M : Nat → Prop) (p n : Nat) (h : M n) :
    extend M p n := ⟨n,0,h,by simp⟩
theorem extend_admits (M : Nat → Prop) (p : Nat) (h : Closed M) :
    extend M p p := ⟨1,1,h.1,by simp⟩
theorem extend_closed (M : Nat → Prop) (p : Nat) (h : Closed M) :
    Closed (extend M p) := by
  refine ⟨extend_retains M p 1 h.1, ?_⟩
  intro a b ha hb
  obtain ⟨m,e,hm,he⟩ := ha
  obtain ⟨n,f,hn,hf⟩ := hb
  refine ⟨m*n,e+f,h.2 m n hm hn,?_⟩
  rw [he,hf,Nat.pow_add]
  ac_rfl
theorem exhaustion_progress (M : Nat → Prop) (p n : Nat)
    (hc : Closed M) (hp : LeastMissing M p) (hn : 0 < n) (h : n ≤ p) :
    extend M p n := by
  by_cases he : n = p
  · rw [he]; exact extend_admits M p hc
  · apply extend_retains
    by_cases h1 : n = 1
    · rw [h1]; exact hc.1
    · exact hp.2.2 n (by omega) (by omega)
#print axioms least_irreducible
#print axioms extend_retains
#print axioms extend_admits
#print axioms extend_closed
#print axioms exhaustion_progress
end SignalY.SetspacePrime

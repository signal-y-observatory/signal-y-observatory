import SignalY.SetspaceExponent
import Init.Data.Nat.Coprime
namespace SignalY.SetspaceExponentUnique
open SignalY.SetspaceExponent
def separated : List Nat → Prop
  | [] => True
  | p::ps => 1 < p ∧ (∀ q, q ∈ ps → Nat.Coprime p q) ∧ separated ps
theorem coprime_eval (p : Nat) (xs : List (Nat × Nat))
    (h : ∀ q, q ∈ bases xs → Nat.Coprime p q) : Nat.Coprime p (eval xs) := by
  induction xs with
  | nil => exact Nat.coprime_one_right p
  | cons x xs ih =>
    rcases x with ⟨q,e⟩
    have hq : Nat.Coprime p q := h q (by simp [bases])
    have ht : ∀ t, t ∈ bases xs → Nat.Coprime p t := by
      intro t ht
      exact h t (by simp [bases] at ht ⊢; exact Or.inr ht)
    exact (hq.pow_right e).mul_right (ih ht)
theorem head_le (p a b m n : Nat) (hp : 1 < p)
    (hc : Nat.Coprime p n) (h : p^a*m ∣ p^b*n) : a ≤ b := by
  have hd : p^a ∣ p^b*n := Nat.dvd_trans (Nat.dvd_mul_right _ _) h
  have hh : p^a ∣ p^b := (hc.pow_left a).dvd_of_dvd_mul_right hd
  exact (Nat.pow_dvd_pow_iff_le_right hp).mp hh
theorem head_unique (p a b m n : Nat) (hp : 1 < p)
    (hm : Nat.Coprime p m) (hn : Nat.Coprime p n)
    (h : p^a*m = p^b*n) : a=b ∧ m=n := by
  have h1 : p^a*m ∣ p^b*n := by rw [h]; exact Nat.dvd_refl _
  have h2 : p^b*n ∣ p^a*m := by rw [← h]; exact Nat.dvd_refl _
  have he : a=b := Nat.le_antisymm (head_le p a b m n hp hn h1)
    (head_le p b a n m hp hm h2)
  subst b
  exact ⟨rfl, Nat.mul_left_cancel (Nat.pow_pos (by omega)) h⟩
theorem eval_unique (xs ys : List (Nat × Nat)) (hb : bases xs = bases ys)
    (hs : separated (bases xs)) (he : eval xs = eval ys) : xs=ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys => simp [bases] at hb
  | cons x xs ih =>
    rcases x with ⟨p,a⟩
    cases ys with
    | nil => simp [bases] at hb
    | cons y ys =>
      rcases y with ⟨q,b⟩
      change p :: bases xs = q :: bases ys at hb
      have hq := (List.cons.inj hb).1
      have ht := (List.cons.inj hb).2
      subst q
      change separated (p :: bases xs) at hs
      change p^a * eval xs = p^b * eval ys at he
      have hm := coprime_eval p xs hs.2.1
      have hn := coprime_eval p ys (by rw [← ht]; exact hs.2.1)
      obtain ⟨hab,hev⟩ := head_unique p a b (eval xs) (eval ys) hs.1 hm hn he
      subst b
      rw [ih ys ht hs.2.2 hev]
#print axioms coprime_eval
#print axioms head_le
#print axioms head_unique
#print axioms eval_unique
end SignalY.SetspaceExponentUnique

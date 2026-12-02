import SignalY.SetspaceExponentUnique
namespace SignalY.SetspaceDivisor
open SignalY.SetspaceExponent SignalY.SetspaceExponentUnique
def bounded : List (Nat × Nat) → List (Nat × Nat) → Prop
  | [], [] => True
  | (p,a)::xs, (q,b)::ys => p=q ∧ a≤b ∧ bounded xs ys
  | _, _ => False
theorem eval_dvd (xs ys : List (Nat × Nat)) (h : bounded xs ys) :
    eval xs ∣ eval ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact Nat.dvd_refl 1
    | cons y ys => exact False.elim h
  | cons x xs ih =>
    rcases x with ⟨p,a⟩
    cases ys with
    | nil => exact False.elim h
    | cons y ys =>
      rcases y with ⟨q,b⟩
      obtain ⟨he,hab,ht⟩ := h
      subst q
      exact Nat.mul_dvd_mul (Nat.pow_dvd_pow p hab) (ih ys ht)
theorem eval_pos (xs : List (Nat × Nat)) (hs : separated (bases xs)) : 0 < eval xs := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    rcases x with ⟨p,a⟩
    change separated (p::bases xs) at hs
    exact Nat.mul_pos (Nat.pow_pos (by have h := hs.1; omega)) (ih hs.2.2)
theorem tail_dvd (p a b m n : Nat) (hp : 1 < p)
    (hm : Nat.Coprime p m) (hn : Nat.Coprime p n)
    (h : p^a*m ∣ p^b*n) : m ∣ n := by
  have hd : m ∣ p^b*n := Nat.dvd_trans (Nat.dvd_mul_left _ _) h
  exact ((hm.symm).pow_right b).dvd_of_dvd_mul_left hd
theorem dvd_bounded (xs ys : List (Nat × Nat)) (hb : bases xs = bases ys)
    (hs : separated (bases xs)) (hd : eval xs ∣ eval ys) : bounded xs ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => trivial
    | cons y ys => simp [bases] at hb
  | cons x xs ih =>
    rcases x with ⟨p,a⟩
    cases ys with
    | nil => simp [bases] at hb
    | cons y ys =>
      rcases y with ⟨q,b⟩
      change p::bases xs = q::bases ys at hb
      have hq := (List.cons.inj hb).1
      have ht := (List.cons.inj hb).2
      subst q
      change separated (p::bases xs) at hs
      change p^a * eval xs ∣ p^b * eval ys at hd
      have hm := coprime_eval p xs hs.2.1
      have hn := coprime_eval p ys (by rw [← ht]; exact hs.2.1)
      exact ⟨rfl, head_le p a b _ _ hs.1 hn hd,
        ih ys ht hs.2.2 (tail_dvd p a b _ _ hs.1 hm hn hd)⟩
theorem divisor_iff (xs ys : List (Nat × Nat)) (hb : bases xs = bases ys)
    (hs : separated (bases xs)) : eval xs ∣ eval ys ↔ bounded xs ys :=
  ⟨dvd_bounded xs ys hb hs, eval_dvd xs ys⟩
#print axioms eval_dvd
#print axioms eval_pos
#print axioms tail_dvd
#print axioms dvd_bounded
#print axioms divisor_iff
end SignalY.SetspaceDivisor

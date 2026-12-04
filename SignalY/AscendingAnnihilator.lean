import Init

namespace SignalY.AscendingAnnihilator

/-- Precisely the (not necessarily unital) ring laws used below. -/
structure Ops (R : Type) where
  zero : R
  sub : R → R → R
  mul : R → R → R
  sub_zero_zero : sub zero zero = zero
  zero_mul : ∀ a, mul zero a = zero
  mul_zero : ∀ a, mul a zero = zero
  sub_mul : ∀ a b c, mul (sub a b) c = sub (mul a c) (mul b c)
  mul_sub : ∀ a b c, mul a (sub b c) = sub (mul a b) (mul a c)
  assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)

variable {R : Type} (o : Ops R)

/-- Zero, subtraction closure, and both multiplication closures. -/
structure Ideal (s : R → Prop) : Prop where
  zero : s o.zero
  sub : ∀ a b, s a → s b → s (o.sub a b)
  left : ∀ a b, s b → s (o.mul a b)
  right : ∀ a b, s a → s (o.mul a b)

def preAnn (s : R → Prop) (x : R) : Prop :=
  ∀ y, s (o.mul x y) ∧ s (o.mul y x)

def J : Nat → R → Prop
  | 0 => fun x => x = o.zero
  | k+1 => preAnn o (J k)

def L : Nat → R → Prop
  | 0 => fun x => x = o.zero
  | k+1 => fun x => ∀ y, L k (o.sub (o.mul x y) (o.mul y x))

theorem preAnn_ideal {s : R → Prop} (h : Ideal o s) :
    Ideal o (preAnn o s) := by
  constructor
  · intro y
    rw [o.zero_mul, o.mul_zero]
    exact ⟨h.zero,h.zero⟩
  · intro a b ha hb y
    rw [o.sub_mul, o.mul_sub]
    exact ⟨h.sub _ _ (ha y).1 (hb y).1, h.sub _ _ (ha y).2 (hb y).2⟩
  · intro a b hb y
    rw [o.assoc, ← o.assoc y a b]
    exact ⟨h.left _ _ (hb y).1, (hb (o.mul y a)).2⟩
  · intro a b ha y
    rw [o.assoc, ← o.assoc y a b]
    exact ⟨(ha (o.mul b y)).1, h.right _ _ (ha y).2⟩

theorem ascending_annihilator_ideal (k : Nat) : Ideal o (J o k) := by
  induction k with
  | zero =>
    constructor
    · rfl
    · intro a b ha hb
      change a = o.zero at ha
      change b = o.zero at hb
      change o.sub a b = o.zero
      rw [ha,hb,o.sub_zero_zero]
    · intro a b hb
      change b = o.zero at hb
      change o.mul a b = o.zero
      rw [hb,o.mul_zero]
    · intro a b ha
      change a = o.zero at ha
      change o.mul a b = o.zero
      rw [ha,o.zero_mul]
  | succ k ih => exact preAnn_ideal o ih

theorem ascending_inclusion (k : Nat) : ∀ x, J o k x → J o (k+1) x := by
  induction k with
  | zero =>
    intro x h
    change x = o.zero at h
    rw [h]
    exact (ascending_annihilator_ideal o 1).zero
  | succ k ih =>
    intro x hx y
    exact ⟨ih _ (hx y).1, ih _ (hx y).2⟩

theorem annihilator_upper_center_subset (k : Nat) : ∀ x, J o k x → L o k x := by
  induction k with
  | zero => exact fun _ h => h
  | succ k ih =>
    intro x hx y
    have h := hx y
    exact ih _ ((ascending_annihilator_ideal o k).sub _ _ h.1 h.2)

#print axioms preAnn_ideal
#print axioms ascending_annihilator_ideal
#print axioms ascending_inclusion
#print axioms annihilator_upper_center_subset
end SignalY.AscendingAnnihilator

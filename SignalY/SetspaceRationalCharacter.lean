import SignalY.SetspaceRationalComplex
namespace SignalY.SetspaceRationalCharacter
open SignalY.SetspaceRationalComplex
open SignalY.SetspaceSpectral
def add (a b : C) : C := (a.1+b.1,a.2+b.2)
def sub (a b : C) : C := (a.1-b.1,a.2-b.2)
def ringCarrier : Carrier C where
  zero := (0,0)
  one := (1,0)
  add := add
  mul := mul
  sub := sub
  zero_mul := by intro a; apply Prod.ext <;> simp [mul,Rat.sub_eq_add_neg,Rat.add_zero,Rat.zero_add]
  mul_zero := by intro a; apply Prod.ext <;> simp [mul,Rat.sub_eq_add_neg,Rat.add_zero,Rat.zero_add]
  mul_one := by intro a; apply Prod.ext <;> simp [mul,Rat.sub_eq_add_neg,Rat.add_zero,Rat.zero_add]
  assoc := by
    intro a b c
    apply Prod.ext <;> simp only [mul,Rat.sub_eq_add_neg,Rat.mul_add,Rat.add_mul,Rat.neg_mul,Rat.mul_neg,Rat.mul_assoc]
    all_goals grind [Rat.add_assoc,Rat.add_comm,Rat.neg_add,Rat.neg_neg]
  distribute := by
    intro a b c
    apply Prod.ext <;> simp only [add,mul,Rat.sub_eq_add_neg,Rat.mul_add,Rat.neg_add]
    all_goals grind [Rat.add_assoc,Rat.add_comm]
  self_sub := by apply Prod.ext <;> simp [sub,Rat.sub_self]
  telescope_step := by
    intro x q
    apply Prod.ext <;> simp [add,mul,sub,Rat.sub_eq_add_neg,Rat.add_mul,Rat.mul_add,Rat.neg_mul,Rat.mul_neg,Rat.add_zero,Rat.zero_add]
    all_goals grind [Rat.add_assoc,Rat.add_comm,Rat.add_neg_cancel,Rat.neg_add,Rat.neg_neg,Rat.zero_add,Rat.add_zero]
  sub_zero := by
    intro x h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    change x.1 - 1 = 0 at h1
    change x.2 - 0 = 0 at h2
    apply Prod.ext
    · have he := Rat.sub_add_cancel (a:=x.1) (b:=1)
      rw [h1,Rat.zero_add] at he
      exact he.symm
    · have he := Rat.sub_add_cancel (a:=x.2) (b:=0)
      rw [h2,Rat.zero_add] at he
      exact he.symm
theorem power_bridge (q : C) (n : Nat) : power ringCarrier q n = pow q n := by
  induction n with
  | zero => rfl
  | succ n ih => change mul (power ringCarrier q n) q = mul (pow q n) q; rw [ih]
theorem finite_root (q : C) (n : Nat) (hn : 0 < n)
    (h : series ringCarrier q n = (0,0)) : norm q = 1 := by
  have hp := root_power ringCarrier q n h
  rw [power_bridge] at hp
  exact SignalY.SetspaceRationalComplex.root_unit q n hn hp
#print axioms power_bridge
#print axioms finite_root
end SignalY.SetspaceRationalCharacter

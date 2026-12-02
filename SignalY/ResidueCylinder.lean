import Lean
import SignalY.CompressedTransport
namespace Tracework.ResidueGrowth
 theorem projection (n m r : Nat) (h : n ≤ m) : (r % 3^m) % 3^n = r % 3^n := Nat.mod_mod_of_dvd r (Nat.pow_dvd_pow 3 h)
 def neighborhood (n r x : Nat) : Prop := x % 3^n = r
 theorem preserve (n m r x : Nat) (h : n ≤ m) : neighborhood n r (x % 3^m) ↔ neighborhood n r x := by unfold neighborhood; rw [projection n m x h]
 theorem exact_union (n m x : Nat) (h : n ≤ m) (s : Nat → Prop) : s ((x % 3^m) % 3^n) ↔ s (x % 3^n) := by rw [projection n m x h]
open SignalY.CompressedTransport

theorem residueTransport (n m r a b : Nat) (h : n <= m) :
    transport (fun x y => (x % 3^m) % 3^n = r /\ y = r) (pack a) (pack b) <-> a % 3^n = r /\ b = r := by
  rw [relation_recovery, projection n m a h]
#print axioms residueTransport
end Tracework.ResidueGrowth
namespace Tracework.ResidueGrowth
def cylinder (n : Nat) (s : Nat → Prop) : Nat → Prop := fun x => s (x % 3^n)
theorem cylinder_meet (n : Nat) (s t : Nat → Prop) :
    cylinder n (fun r => s r ∧ t r) = (fun x => cylinder n s x ∧ cylinder n t x) := rfl
theorem cylinder_join (n : Nat) (s t : Nat → Prop) :
    cylinder n (fun r => s r ∨ t r) = (fun x => cylinder n s x ∨ cylinder n t x) := rfl
theorem cylinder_repeat (n m : Nat) (h : n ≤ m) (s : Nat → Prop) :
    cylinder m (cylinder n s) = cylinder n s := by
  funext x
  unfold cylinder
  rw [projection n m x h]
theorem cylinder_recover (n r : Nat) (h : r < 3^n) (s : Nat → Prop) :
    cylinder n s r ↔ s r := by
  unfold cylinder
  rw [Nat.mod_eq_of_lt h]
theorem cylinder_order_reflect (n : Nat) (s t : Nat → Prop)
    (h : ∀ x, cylinder n s x → cylinder n t x) :
    ∀ r, r < 3^n → s r → t r := by
  intro r hr hs
  exact (cylinder_recover n r hr t).mp (h r ((cylinder_recover n r hr s).mpr hs))
end Tracework.ResidueGrowth

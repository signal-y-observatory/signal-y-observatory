import SignalY.SetspaceOrbit
import SignalY.ResidueCylinder
namespace SignalY.SetspaceBinary
open SignalY.SetspaceHorizon SignalY.SetspaceOrbit
def residue (d n : Nat) := n % 2^d
def cylinder (d : Nat) (S : Nat → Prop) (n : Nat) := S (residue d n)
theorem horizon_modulus (d : Nat) : horizon d + 1 = 2^d := by
  unfold horizon
  have hp : 0 < 2^d := Nat.pow_pos (by decide)
  omega
theorem projection (a b n : Nat) (h : a ≤ b) :
    residue a (residue b n) = residue a n := by
  unfold residue
  exact Nat.mod_mod_of_dvd n (Nat.pow_dvd_pow 2 h)
theorem exact_recover (d n : Nat) (h : n ≤ horizon d) :
    residue d n = n := by
  unfold residue
  have hm := horizon_modulus d
  exact Nat.mod_eq_of_lt (by omega)
theorem cylinder_repeat (a b : Nat) (h : a ≤ b) (S : Nat → Prop) :
    cylinder b (cylinder a S) = cylinder a S := by
  funext n
  unfold cylinder
  rw [projection a b n h]
theorem cylinder_meet (d : Nat) (S T : Nat → Prop) (n : Nat) :
    cylinder d (fun r => S r ∧ T r) n ↔ cylinder d S n ∧ cylinder d T n := Iff.rfl
theorem cylinder_join (d : Nat) (S T : Nat → Prop) (n : Nat) :
    cylinder d (fun r => S r ∨ T r) n ↔ cylinder d S n ∨ cylinder d T n := Iff.rfl
theorem state_recover (n k : Nat) (h : valid n k) :
    orbit (residue (k+1) n + k) = (n,k) := by
  have hr := exact_recover (k+1) n h.2
  rw [hr]
  exact orbit_recover n k h
#print axioms horizon_modulus
#print axioms projection
#print axioms exact_recover
#print axioms cylinder_repeat
#print axioms cylinder_meet
#print axioms cylinder_join
#print axioms state_recover
end SignalY.SetspaceBinary

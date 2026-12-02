import SignalY.Occupancy
namespace SignalY.ElectronCounting
open SignalY.AtomicConstitution SignalY.ElectronShell
 def count (f : Nat -> Bool) : Nat -> Nat
  | 0 => 0
  | n+1 => count f n + if f n then 1 else 0
 theorem count_bound (f : Nat -> Bool) (n : Nat) : count f n <= n := by
  induction n with
  | zero => simp [count]
  | succ n ih =>
    simp only [count]
    split <;> omega
 theorem full_count (n : Nat) : count (fun _ => true) n = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [count,ih]
 def population (l : Nat) (f : Nat -> Bool) : Nat := count f (subshellCapacity l)
 theorem population_bound (l : Nat) (f : Nat -> Bool) : population l f <= subshellCapacity l := count_bound f _
 def Compatible (a : Atom) (l : Nat) (f : Nat -> Bool) : Prop := a.electrons = population l f
 theorem compatible_bound (a : Atom) (l : Nat) (f : Nat -> Bool) (h : Compatible a l f) : a.electrons <= subshellCapacity l := by
  unfold Compatible at h
  rw [h]
  exact population_bound l f
end SignalY.ElectronCounting
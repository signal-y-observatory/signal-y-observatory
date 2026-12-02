import SignalY.ElectronCounting
namespace SignalY.NestedPopulation
open SignalY.ElectronCounting SignalY.ElectronShell SignalY.AtomicConstitution
 def shellPopulation (f : Nat -> Nat -> Bool) : Nat -> Nat
  | 0 => 0
  | n+1 => shellPopulation f n + population n (f n)
 theorem shell_population_bound (f : Nat -> Nat -> Bool) (n : Nat) : shellPopulation f n <= shellCapacity n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    simp only [shellPopulation, shellCapacity]
    have h := population_bound n (f n)
    omega
 theorem nested_population (f : Nat -> Nat -> Bool) (n : Nat) : shellPopulation f (n+1) = shellPopulation f n + population n (f n) := rfl
 theorem shell_square_bound (f : Nat -> Nat -> Bool) (n : Nat) : shellPopulation f n <= 2*n*n := by
  rw [← shell_formula]
  exact shell_population_bound f n
 def total (f : Nat -> Nat -> Nat -> Bool) : Nat -> Nat
  | 0 => 0
  | n+1 => total f n + shellPopulation (f n) (n+1)
 def capacity : Nat -> Nat
  | 0 => 0
  | n+1 => capacity n + shellCapacity (n+1)
 theorem total_bound (f : Nat -> Nat -> Nat -> Bool) (n : Nat) : total f n <= capacity n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    simp only [total, capacity]
    have h := shell_population_bound (f n) (n+1)
    omega
 theorem configuration_compatible (a : Atom) (f : Nat -> Nat -> Nat -> Bool) (n : Nat) (h : a.electrons = total f n) : a.electrons <= capacity n := by
  rw [h]
  exact total_bound f n
end SignalY.NestedPopulation
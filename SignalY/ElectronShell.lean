import SignalY.AtomicMovement
namespace SignalY.ElectronShell
 def subshellCapacity (l : Nat) : Nat := 2 * (2*l+1)
 def shellCapacity : Nat -> Nat
  | 0 => 0
  | n+1 => shellCapacity n + subshellCapacity n
 theorem shell_formula (n : Nat) : shellCapacity n = 2*n*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [shellCapacity, ih, subshellCapacity, Nat.succ_eq_add_one, Nat.add_mul, Nat.mul_add]
    omega
 theorem shell_growth (n : Nat) : shellCapacity (n+1) = shellCapacity n + subshellCapacity n := rfl
 theorem shell_strict (n : Nat) : shellCapacity n < shellCapacity (n+1) := by
  rw [shell_growth]
  unfold subshellCapacity
  omega
 theorem subshell_positive (l : Nat) : 0 < subshellCapacity l := by
  unfold subshellCapacity
  omega
end SignalY.ElectronShell
import SignalY.ElectronShell
namespace SignalY.Orbital
open SignalY.ElectronShell
 def State (l : Nat) := Fin (2*l+1) × Fin 2
 def encode {l : Nat} (s : State l) : Nat := 2*s.1.val+s.2.val
 theorem bounded {l : Nat} (s : State l) : encode s < subshellCapacity l := by
  have h := s.1.isLt
  have h2 := s.2.isLt
  unfold encode subshellCapacity
  omega
 theorem magnetic_recovery {l : Nat} (s : State l) : encode s / 2 = s.1.val := by
  have h := s.2.isLt
  unfold encode
  omega
 theorem spin_recovery {l : Nat} (s : State l) : encode s % 2 = s.2.val := by
  have h := s.2.isLt
  unfold encode
  omega
 theorem identity {l : Nat} (a b : State l) (h : encode a = encode b) : a = b := by
  apply Prod.ext
  . apply Fin.ext
    rw [← magnetic_recovery a, ← magnetic_recovery b, h]
  . apply Fin.ext
    rw [← spin_recovery a, ← spin_recovery b, h]
end SignalY.Orbital
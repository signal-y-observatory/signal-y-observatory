import SignalY.ExtendedSequence
namespace SignalY.GeneratedSequence
open SignalY.PeriodicFilling SignalY.PeriodicSequence SignalY.ExtendedSequence SignalY.ElectronAllocation
 def diagonal (k : Nat) : List Subshell := (List.range (k+1)).filterMap fun n => if h : k-n < n then some ⟨n,k-n,h⟩ else none
 def generate : Nat -> List Subshell
  | 0 => []
  | k+1 => generate k ++ diagonal (k+1)
 theorem prefix_nine : generate 9 = extended := by rfl
 theorem generated_capacity (k : Nat) (e : Nat) (h : e ≤ ((generate k).map capacity).sum) : (configuration e (generate k)).sum = e := by
  have hc := configuration_conservation e (generate k)
  rw [allocation_complete _ _ h, Nat.add_zero] at hc
  exact hc
 theorem growth (k : Nat) : generate (k+1) = generate k ++ diagonal (k+1) := rfl
end SignalY.GeneratedSequence
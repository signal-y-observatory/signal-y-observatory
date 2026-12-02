import SignalY.AtomicConfiguration
namespace SignalY.ExtendedSequence
open SignalY.PeriodicFilling SignalY.PeriodicSequence SignalY.ElectronAllocation
 def extended : List Subshell := sequence ++ [⟨5,4,by decide⟩,⟨6,3,by decide⟩,⟨7,2,by decide⟩,⟨8,1,by decide⟩,⟨9,0,by decide⟩]
 theorem extended_order : ordered extended = true := by decide
 theorem extended_capacity : (extended.map capacity).sum = 170 := by decide
 theorem allocation_complete (cs : List Nat) (e : Nat) (h : e ≤ cs.sum) : leftover e cs = 0 := by
  induction cs generalizing e with
  | nil => simp [leftover] at *; omega
  | cons c cs ih =>
    simp only [List.sum_cons] at h
    simp only [leftover]
    apply ih
    unfold remaining allocate
    omega
 theorem extended_allocated (z : Fin 171) : leftover z.val (extended.map capacity) = 0 := by
  apply allocation_complete
  rw [extended_capacity]
  have h := z.isLt
  omega
 theorem extended_population (z : Fin 171) : (configuration z.val extended).sum = z.val := by
  have h := configuration_conservation z.val extended
  rw [extended_allocated z, Nat.add_zero] at h
  exact h
end SignalY.ExtendedSequence
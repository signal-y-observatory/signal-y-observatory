import SignalY.PeriodicFilling
namespace SignalY.PeriodicSequence
open SignalY.PeriodicFilling SignalY.ElectronAllocation
 def sequence : List Subshell := [⟨1,0,by decide⟩,⟨2,0,by decide⟩,⟨2,1,by decide⟩,⟨3,0,by decide⟩,⟨3,1,by decide⟩,⟨4,0,by decide⟩,⟨3,2,by decide⟩,⟨4,1,by decide⟩,⟨5,0,by decide⟩,⟨4,2,by decide⟩,⟨5,1,by decide⟩,⟨6,0,by decide⟩,⟨4,3,by decide⟩,⟨5,2,by decide⟩,⟨6,1,by decide⟩,⟨7,0,by decide⟩,⟨5,3,by decide⟩,⟨6,2,by decide⟩,⟨7,1,by decide⟩,⟨8,0,by decide⟩]
 def ordered : List Subshell -> Bool
  | a::b::cs => (decide (a.n+a.l < b.n+b.l ∨ (a.n+a.l = b.n+b.l ∧ a.n < b.n))) && ordered (b::cs)
  | _ => true
 theorem order_verified : ordered sequence = true := by decide
 theorem total_capacity : (sequence.map capacity).sum = 120 := by decide
 theorem all_allocated (z : Fin 121) : leftover z.val (sequence.map capacity) = 0 := by revert z; decide
 theorem population (z : Fin 121) : (configuration z.val sequence).sum = z.val := by
  have h := configuration_conservation z.val sequence
  rw [all_allocated z, Nat.add_zero] at h
  exact h
end SignalY.PeriodicSequence
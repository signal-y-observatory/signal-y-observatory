import SignalY.Orbital
namespace SignalY.Occupancy
open SignalY.Orbital
 def Configuration (l : Nat) := State l -> Bool
 def Transport {l : Nat} (c : Configuration l) (i : Nat) : Prop := Exists (fun s : State l => c s = true ∧ encode s = i)
 theorem membership {l : Nat} (c : Configuration l) (s : State l) : Transport c (encode s) <-> c s = true := by
  constructor
  . rintro ⟨t,ht,he⟩
    have h := identity t s he
    subst t
    exact ht
  . intro h; exact ⟨s,h,rfl⟩
 theorem occupied_bounded {l : Nat} (c : Configuration l) (i : Nat) (h : Transport c i) : i < SignalY.ElectronShell.subshellCapacity l := by
  obtain ⟨s,_,he⟩ := h
  rw [← he]
  exact bounded s
 theorem unique_slot {l : Nat} (a b : State l) (h : encode a = encode b) : a = b := identity a b h
 theorem configuration_recovery {l : Nat} (c d : Configuration l) (h : forall i, Transport c i <-> Transport d i) : c = d := by
  funext s
  have hs := (membership c s).symm.trans ((h (encode s)).trans (membership d s))
  cases hc : c s <;> cases hd : d s <;> simp_all
end SignalY.Occupancy
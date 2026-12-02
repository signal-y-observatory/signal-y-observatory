import SignalY.AtomicInteraction
namespace SignalY.AtomicHistory
open AtomicInteraction SignalY.CompressedTransport
def packHistory (ks : List Nat) : List Packed := ks.map pack
def recoverHistory (ps : List Packed) : List Nat := ps.map unpack
theorem history_recovery (ks : List Nat) : recoverHistory (packHistory ks) = ks := by
  induction ks with
  | nil => rfl
  | cons k ks ih => simp [recoverHistory,packHistory,roundtrip] at *; exact ih
theorem replay_recovery (p : Pair) (ks : List Nat) : replay p (recoverHistory (packHistory ks)) = replay p ks := by rw [history_recovery]
theorem history_charge (p : Pair) (ks : List Nat) : totalCharge (replay p (recoverHistory (packHistory ks))) = totalCharge p := by rw [replay_recovery]; exact replay_charge p ks
theorem history_faithful (ks js : List Nat) (h : packHistory ks = packHistory js) : ks = js := by
  have e := congrArg recoverHistory h
  simpa only [history_recovery] using e
#print axioms history_recovery
#print axioms replay_recovery
#print axioms history_charge
#print axioms history_faithful
end SignalY.AtomicHistory
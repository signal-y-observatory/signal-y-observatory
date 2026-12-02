import SignalY.SetspaceRecovery
namespace SignalY.SetspaceHorizon
open SignalY.SetspaceRecovery
def horizon (d : Nat) : Nat := 2^d - 1
def valid (n k : Nat) : Prop := horizon k ≤ n ∧ n ≤ horizon (k+1)
def next (n k : Nat) : Nat × Nat :=
  if n = horizon (k+1) then (n,k+1) else (n+1,k)
theorem horizon_strict (k : Nat) : horizon k < horizon (k+1) := by
  unfold horizon
  rw [Nat.pow_succ]
  have hp : 0 < 2^k := Nat.pow_pos (by decide)
  omega
theorem next_valid (n k : Nat) (h : valid n k) :
    valid (next n k).1 (next n k).2 := by
  unfold next
  split
  · rename_i e
    change horizon (k+1) ≤ n ∧ n ≤ horizon (k+1+1)
    rw [e]
    exact ⟨Nat.le_refl _, Nat.le_of_lt (horizon_strict (k+1))⟩
  · rename_i e
    change horizon k ≤ n+1 ∧ n+1 ≤ horizon (k+1)
    unfold valid at h
    omega
def embed (n k : Nat) : State := (Int.ofNat n, Int.ofNat k + 1)
theorem next_bridge (n k : Nat) :
    embed (next n k).1 (next n k).2 =
      step (embed n k) (Int.ofNat (horizon (k+1))) := by
  unfold next step embed
  by_cases h : n = horizon (k+1)
  · simp [h]
  · have hn : (↑n : Int) ≠ ↑(horizon (k+1)) := by intro he; apply h; exact Int.ofNat.inj he
    simp [h, hn]
theorem next_phase (n k : Nat) :
    phase (embed (next n k).1 (next n k).2) = phase (embed n k) + 1 := by
  rw [next_bridge, phase_step]
def prev (n k : Nat) : Nat × Nat :=
  if n = horizon k then (n,k-1) else (n-1,k)
theorem prev_next (n k : Nat) (h : valid n k) :
    prev (next n k).1 (next n k).2 = (n,k) := by
  unfold next
  split
  · rename_i e
    simp [prev,e]
  · rename_i e
    have hn : n+1 ≠ horizon k := by unfold valid at h; omega
    simp [prev,hn]
#print axioms horizon_strict
#print axioms next_valid
#print axioms next_bridge
#print axioms next_phase
#print axioms prev_next
end SignalY.SetspaceHorizon

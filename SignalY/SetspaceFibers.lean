import SignalY.SetspaceHorizon
namespace SignalY.SetspaceFibers
open SignalY.SetspaceHorizon
theorem horizon_mono (a b : Nat) (h : a ≤ b) : horizon a ≤ horizon b := by
  induction b with
  | zero =>
    have e : a = 0 := by omega
    rw [e]
    exact Nat.le_refl _
  | succ b ih =>
    by_cases e : a = b+1
    · rw [e]
      exact Nat.le_refl _
    · exact Nat.le_trans (ih (by omega)) (Nat.le_of_lt (horizon_strict b))
theorem fiber_overlap (n a b : Nat) (ha : valid n a) (hb : valid n b) (h : a < b) :
    b = a+1 ∧ n = horizon b := by
  unfold valid at ha hb
  have hm := horizon_mono (a+1) b (by omega)
  have he : n = horizon b := by omega
  have hnot : ¬ a+1 < b := by
    intro hh
    have hs := horizon_strict (a+1)
    have ht := horizon_mono (a+1+1) b (by omega)
    omega
  exact ⟨by omega, he⟩
theorem boundary_double (k : Nat) :
    valid (horizon (k+1)) k ∧ valid (horizon (k+1)) (k+1) := by
  exact ⟨⟨Nat.le_of_lt (horizon_strict k), Nat.le_refl _⟩,
    ⟨Nat.le_refl _, Nat.le_of_lt (horizon_strict (k+1))⟩⟩
theorem no_triple (n a b c : Nat) (ha : valid n a) (hb : valid n b)
    (hc : valid n c) (hab : a < b) (hbc : b < c) : False := by
  have h := fiber_overlap n a c ha hc (by omega)
  omega
theorem horizon_ge (k : Nat) : k ≤ horizon k := by
  induction k with
  | zero => decide
  | succ k ih => have h := horizon_strict k; omega
theorem fiber_exists (n : Nat) : ∃ k, valid n k := by
  induction n with
  | zero => exact ⟨0, by unfold valid horizon; decide⟩
  | succ n ih =>
    obtain ⟨k,hk⟩ := ih
    unfold valid at hk
    by_cases e : n = horizon (k+1)
    · refine ⟨k+1, ?_⟩
      unfold valid
      have hs := horizon_strict (k+1)
      omega
    · exact ⟨k, by unfold valid; omega⟩
#print axioms fiber_overlap
#print axioms boundary_double
#print axioms no_triple
#print axioms fiber_exists
end SignalY.SetspaceFibers

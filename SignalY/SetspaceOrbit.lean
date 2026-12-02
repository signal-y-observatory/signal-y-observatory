import SignalY.SetspaceFibers
namespace SignalY.SetspaceOrbit
open SignalY.SetspaceHorizon SignalY.SetspaceFibers
def rank (s : Nat × Nat) : Nat := s.1 + s.2
def advance (s : Nat × Nat) : Nat × Nat := next s.1 s.2
def orbit : Nat → Nat × Nat
  | 0 => (0,0)
  | t+1 => advance (orbit t)
theorem rank_next (n k : Nat) : rank (next n k) = n+k+1 := by
  unfold next rank
  split <;> simp <;> omega
theorem rank_injective (n k m j : Nat) (h : valid n k) (g : valid m j)
    (e : n+k = m+j) : n=m ∧ k=j := by
  unfold valid at h g
  by_cases hk : k < j
  · have hm := horizon_mono (k+1) j (by omega)
    omega
  · by_cases hj : j < k
    · have hm := horizon_mono (j+1) k (by omega)
      omega
    · omega
theorem orbit_valid (t : Nat) : valid (orbit t).1 (orbit t).2 := by
  induction t with
  | zero => unfold orbit valid horizon; decide
  | succ t ih =>
    exact next_valid (orbit t).1 (orbit t).2 ih
theorem orbit_rank (t : Nat) : rank (orbit t) = t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change rank (next (orbit t).1 (orbit t).2) = t+1
    rw [rank_next]
    change (orbit t).1 + (orbit t).2 = t at ih
    omega
theorem orbit_recover (n k : Nat) (h : valid n k) :
    orbit (n+k) = (n,k) := by
  have hv := orbit_valid (n+k)
  have hr := orbit_rank (n+k)
  change (orbit (n+k)).1 + (orbit (n+k)).2 = n+k at hr
  obtain ⟨hn,hk⟩ := rank_injective _ _ n k hv h hr
  exact Prod.ext hn hk
theorem orbit_injective (s t : Nat) (h : orbit s = orbit t) : s=t := by
  have hs := orbit_rank s
  have ht := orbit_rank t
  rw [h] at hs
  omega
#print axioms rank_next
#print axioms rank_injective
#print axioms orbit_valid
#print axioms orbit_rank
#print axioms orbit_recover
#print axioms orbit_injective
end SignalY.SetspaceOrbit

import SetspaceResidueComplete

namespace SignalY.SetspaceResidueMinimum
open SignalY.SetspaceResidueBinding SignalY.SetspaceResidueComplete

theorem resolution_exists (n : ℕ) : ∃ k : ℕ, n < 3^k := by
  cases n with
  | zero => exact ⟨0, by decide⟩
  | succ n =>
    obtain ⟨k,hk⟩ := admissible_exists
    exact ⟨k (n+1), hk n⟩

noncomputable def minimum (n : ℕ) : ℕ := Nat.find (resolution_exists n)

theorem minimum_sufficient (n : ℕ) : n < 3^(minimum n) :=
  Nat.find_spec (resolution_exists n)

theorem minimum_le (n k : ℕ) (h : n < 3^k) : minimum n ≤ k :=
  Nat.find_min' (resolution_exists n) h

theorem minimum_admissible : Admissible minimum :=
  fun n => minimum_sufficient (n+1)

def BoundedInjective (n k : ℕ) : Prop :=
  ∀ a b : ℕ, a ≤ n → b ≤ n → a % 3^k = b % 3^k → a = b

theorem coarse_collision (n k : ℕ) (h : 3^k ≤ n) :
    ∃ a b : ℕ, a ≤ n ∧ b ≤ n ∧ a ≠ b ∧ a % 3^k = b % 3^k := by
  refine ⟨0, 3^k, Nat.zero_le _, h, ?_, by simp⟩
  have hp : 0 < (3 : ℕ)^k := by positivity
  omega

theorem bounded_injective_iff (n k : ℕ) :
    BoundedInjective n k ↔ n < 3^k := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨a,b,ha,hb,hab,he⟩ := coarse_collision n k (by omega)
    exact hab (h a b ha hb he)
  · intro h a b ha hb he
    exact bounded_residue_recovery k a b
      (lt_of_le_of_lt ha h) (lt_of_le_of_lt hb h) he

theorem minimum_injective (n : ℕ) : BoundedInjective n (minimum n) :=
  (bounded_injective_iff n _).2 (minimum_sufficient n)

theorem below_minimum_collision (n k : ℕ) (h : k < minimum n) :
    ∃ a b : ℕ, a ≤ n ∧ b ≤ n ∧ a ≠ b ∧ a % 3^k = b % 3^k := by
  apply coarse_collision
  by_contra hn
  have hm := minimum_le n k (by omega)
  omega

theorem minimum_schedule_recovery (u v : ℝ) (w z : ℂ) :
    residueMaster minimum u v w z =
      SignalY.SetspaceMasterInfinite.master u v w z :=
  residue_master_exact minimum minimum_admissible u v w z

#print axioms resolution_exists
#print axioms minimum_sufficient
#print axioms minimum_le
#print axioms minimum_admissible
#print axioms coarse_collision
#print axioms bounded_injective_iff
#print axioms minimum_injective
#print axioms below_minimum_collision
#print axioms minimum_schedule_recovery
end SignalY.SetspaceResidueMinimum
import Lean.Elab.Tactic.Omega

namespace CoverAssembly

/-- The same recurrence as in the upstream planar proof. -/
def cap (k : Nat) : Nat → Nat
  | 0 => 0
  | r + 1 => (k + 1) * (k + 1) * (2 * (k * (cap k r + 1)))

/-- Assemble the already established column and gap steps without changing the root cover. -/
theorem interior_le {State Piece : Type} (k : Nat)
    (valid : State → Nat → Prop) (fresh : State → Piece → Prop)
    (count charged : State → Nat) (group : State → Piece → Nat)
    (next : State → Piece → State)
    (hbudget : ∀ s r, valid s r → charged s + r ≤ k)
    (hzero : ∀ s, valid s 0 → count s = 0)
    (hmove : ∀ s q r, valid s (r + 1) → fresh s q → valid (next s q) r)
    (hreturn : ∀ s q, fresh s q → group s q ≤ count (next s q) + 1)
    (hgap : ∀ s r m, valid s r → (∀ q, fresh s q → group s q ≤ m) →
      count s ≤ (charged s + 1) * (charged s + 1) * (2 * (k * m))) :
    ∀ r s, valid s r → count s ≤ cap k r := by
  intro r
  induction r with
  | zero =>
    intro s hs
    simp [cap, hzero s hs]
  | succ r ih =>
    intro s hs
    have hgroups : ∀ q, fresh s q → group s q ≤ cap k r + 1 := by
      intro q hq
      exact Nat.le_trans (hreturn s q hq)
        (Nat.add_le_add_right (ih (next s q) (hmove s q r hs hq)) 1)
    have hd : charged s + 1 ≤ k + 1 := by
      have h := hbudget s (r + 1) hs
      omega
    exact Nat.le_trans (hgap s (r + 1) (cap k r + 1) hs hgroups)
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul hd hd))

/-- The root uses residual budget k; the two boundary rows cost at most k apiece. -/
theorem restore_boundaries (k total interior bottom top : Nat)
    (hpartition : total ≤ interior + bottom + top) (hi : interior ≤ cap k k)
    (hb : bottom ≤ k) (ht : top ≤ k) :
    total ≤ cap k k + 2 * k := by
  omega

#print axioms interior_le
#print axioms restore_boundaries

end CoverAssembly

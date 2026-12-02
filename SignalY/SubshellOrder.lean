import SignalY.UnboundedCapacity
namespace SignalY.SubshellOrder
open SignalY.PeriodicFilling
 def Before (a b : Subshell) : Prop := a.n+a.l < b.n+b.l ∨ (a.n+a.l = b.n+b.l ∧ a.n < b.n)
 theorem irreflexive (a : Subshell) : ¬ Before a a := by unfold Before; omega
 theorem transitive (a b c : Subshell) (h : Before a b) (j : Before b c) : Before a c := by unfold Before at *; omega
 theorem asymmetric (a b : Subshell) (h : Before a b) : ¬ Before b a := by intro j; exact irreflexive a (transitive a b a h j)
 theorem total (a b : Subshell) (h : a ≠ b) : Before a b ∨ Before b a := by
  apply Classical.byContradiction; intro hn
  have hk : key a = key b := by
    unfold Before at hn
    apply Prod.ext <;> simp only [key] <;> omega
  exact h (key_identity a b hk)
end SignalY.SubshellOrder
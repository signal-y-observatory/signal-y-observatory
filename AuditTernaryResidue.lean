import AuditTernaryCount
import AuditBehaviorLattices
namespace SignalY.Audit.TernaryRule
open SignalY.Recovery
open Tracework.ResidueGrowth

theorem indexed_residue (n k : Nat) (p : Rule n)
    (h : k ≤ n*(n+1)) :
    (ruleIndex n p).val % 3^k =
      encode k (decode k (ruleIndex n p).val) := by
  exact (encode_decode_mod k _).symm

theorem rule_cylinder (n k : Nat) (S : Nat → Prop) (p : Rule n) :
    cylinder k S (ruleIndex n p).val ↔
      S (encode k (decode k (ruleIndex n p).val)) := by
  unfold cylinder
  rw [encode_decode_mod]

theorem full_index_recovery (n : Nat) (p : Rule n) :
    (ruleIndex n p).val % 3^(n*(n+1)) = (ruleIndex n p).val :=
  Nat.mod_eq_of_lt (ruleIndex n p).isLt

theorem full_residue_injective (n : Nat) (p q : Rule n)
    (h : (ruleIndex n p).val % 3^(n*(n+1)) =
         (ruleIndex n q).val % 3^(n*(n+1))) : p=q := by
  rw [full_index_recovery,full_index_recovery] at h
  have e : ruleIndex n p = ruleIndex n q := Fin.ext h
  exact (index_roundtrip n p).symm.trans
    ((congrArg (indexRule n) e).trans (index_roundtrip n q))

theorem nested_rule_residue (n k j : Nat) (h : k ≤ j) (p : Rule n) :
    ((ruleIndex n p).val % 3^j) % 3^k = (ruleIndex n p).val % 3^k :=
  Tracework.ResidueGrowth.projection k j _ h

theorem proper_residue_collision (n k : Nat) (h : k < n*(n+1)) :
    ∃ p q : Rule n, p ≠ q ∧
      (ruleIndex n p).val % 3^k = (ruleIndex n q).val % 3^k := by
  have hb : 3^k < 3^(n*(n+1)) := Nat.pow_lt_pow_right (by decide) h
  have hz : 0 < 3^(n*(n+1)) := Nat.pow_pos (by decide)
  let a : Fin (3^(n*(n+1))) := ⟨0,hz⟩
  let b : Fin (3^(n*(n+1))) := ⟨3^k,hb⟩
  refine ⟨indexRule n a,indexRule n b,?_,?_⟩
  · intro e
    have f := congrArg (ruleIndex n) e
    rw [rule_roundtrip,rule_roundtrip] at f
    have g := congrArg Fin.val f
    change 0 = 3^k at g
    have hp : 0 < 3^k := Nat.pow_pos (by decide)
    omega
  · rw [rule_roundtrip,rule_roundtrip]
    change 0 % 3^k = 3^k % 3^k
    simp

#print axioms rule_cylinder
#print axioms full_residue_injective
#print axioms nested_rule_residue
#print axioms proper_residue_collision
end SignalY.Audit.TernaryRule
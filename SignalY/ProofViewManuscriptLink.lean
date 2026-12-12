import SignalY.ProofViewEventuality

open SignalY.Recovery SignalY.ThreeLatticeSequence SignalY.ProofView.Eventuality

namespace SignalY.ProofView.ManuscriptLink

/-- The positional encoding of the held parent is exactly the residue
    used by truncation in §2.10, not a claim about signed addition. -/
theorem parent_iff_retained_residue {n k : Nat} (w : Word (k+n)) (p : Word n) :
    truncate n k w = p ↔ encode (k+n) w % 3^n = encode n p := by
  rw [← connected_parent n k w]
  constructor
  · exact congrArg (encode n)
  · intro h
    simpa only [recover] using congrArg (decode n) h

/-- The published residue equation is one part of the layer gate.
    Exact membership in the original locked carrier is the other. -/
theorem layer_iff_exact_member_and_residue {A B : Type} {root : Tracework.Rel A B}
    {n k : Nat} (s : LockedState A B root (k+n)) (p : Word n) (w : Word (k+n))
    [Decidable (s.carrier w)] :
    (recheckMove (n:=n) (k:=k) s p w).isSome = true ↔
      s.carrier w ∧ encode (k+n) w % 3^n = encode n p := by
  rw [recheckMove_iff, parent_iff_retained_residue]

/-- A compatible residue cannot promote a missing member into a witness. -/
theorem residue_match_without_membership_is_gated {A B : Type}
    {root : Tracework.Rel A B} {n k : Nat} (s : LockedState A B root (k+n))
    (p : Word n) (w : Word (k+n)) [Decidable (s.carrier w)]
    (hres : encode (k+n) w % 3^n = encode n p) (hmem : ¬ s.carrier w) :
    truncate n k w = p ∧ recheckMove (n:=n) (k:=k) s p w = none := by
  exact ⟨(parent_iff_retained_residue w p).mpr hres, by simp [recheckMove, hmem]⟩

open Lean Elab Command in
elab "#audit_manuscript_layer_bridge" : command => do
  for n in [``parent_iff_retained_residue, ``layer_iff_exact_member_and_residue,
      ``residue_match_without_membership_is_gated] do
    for a in (← collectAxioms n) do
      if ![``propext, ``Classical.choice, ``Quot.sound].contains a then
        throwError m!"nonstandard manuscript bridge axiom in {n}: {a}"
  logInfo "MANUSCRIPT BRIDGE PASSED: exact membership and the published residue equation characterize the finite gate."

#audit_manuscript_layer_bridge
end SignalY.ProofView.ManuscriptLink

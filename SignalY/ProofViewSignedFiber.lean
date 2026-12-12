import SignalY.ProofViewSignedWindow

namespace SignalY.ProofView.SignedWindow

/-- The part of a width-five index lost when only four trits are kept,
centered so the three possible bands are -1, 0, 1. -/
abbrev Band := {b : Int // -1 ≤ b ∧ b ≤ 1}

def sourceBand (a : Source) : Band :=
  ⟨(a.val + 121) / 81 - 1, by
    have h := a.property
    omega⟩

def fromParentBand (p : Parent) (b : Band) : Source :=
  ⟨p.val + 81 * b.val, by
    have hp := p.property
    have hb := b.property
    omega⟩

theorem parent_band_recovers_source (a : Source) :
    fromParentBand (projected a) (sourceBand a) = a := by
  apply Subtype.ext
  change (a.val + 121) % 81 - 40 +
    81 * ((a.val + 121) / 81 - 1) = a.val
  omega

theorem from_parent_band_projects (p : Parent) (b : Band) :
    projected (fromParentBand p b) = p := by
  apply Subtype.ext
  change (p.val + 81 * b.val + 121) % 81 - 40 = p.val
  have hp := p.property
  have hb := b.property
  have cases : b.val = -1 ∨ b.val = 0 ∨ b.val = 1 := by omega
  rcases cases with h | h | h <;> rw [h] <;> omega

theorem from_parent_band_has_band (p : Parent) (b : Band) :
    sourceBand (fromParentBand p b) = b := by
  apply Subtype.ext
  change (p.val + 81 * b.val + 121) / 81 - 1 = b.val
  have hp := p.property
  have hb := b.property
  have cases : b.val = -1 ∨ b.val = 0 ∨ b.val = 1 := by omega
  rcases cases with h | h | h <;> rw [h] <;> omega

theorem parent_fiber_exact (a : Source) (p : Parent) :
    projected a = p ↔
      a.val = p.val - 81 ∨ a.val = p.val ∨ a.val = p.val + 81 := by
  constructor
  · intro hp
    have h := congrArg Subtype.val (parent_band_recovers_source a)
    rw [hp] at h
    change p.val + 81 * (sourceBand a).val = a.val at h
    have hb := (sourceBand a).property
    omega
  · intro h
    obtain ⟨b, hb⟩ : ∃ b : Band, a.val = p.val + 81 * b.val := by
      rcases h with h | h | h
      · exact ⟨⟨-1, by decide⟩, by change a.val = p.val + 81 * (-1); omega⟩
      · exact ⟨⟨0, by decide⟩, by change a.val = p.val + 81 * 0; omega⟩
      · exact ⟨⟨1, by decide⟩, by change a.val = p.val + 81 * 1; omega⟩
    have ha : a = fromParentBand p b := Subtype.ext hb
    rw [ha, from_parent_band_projects]

/-- The missing band distinguishes sources only once the held parent is known;
the gate still demands the original lock. -/
theorem signed_gate_with_band (a candidate : Source) (p : Parent) :
    (signedGate a candidate p).isSome = true ↔
    projected a = p ∧ projected candidate = p ∧ sourceBand candidate = sourceBand a := by
  rw [signed_gate_iff]
  constructor
  · rintro ⟨rfl, hp⟩
    exact ⟨hp, hp, rfl⟩
  · rintro ⟨ha, hc, hb⟩
    have ea := parent_band_recovers_source a
    have ec := parent_band_recovers_source candidate
    rw [ha] at ea
    rw [hc, hb] at ec
    exact ⟨ec.symm.trans ea, hc⟩

open Lean Elab Command in
elab "#audit_signed_fiber" : command => do
  for n in [``parent_band_recovers_source, ``from_parent_band_projects,
      ``from_parent_band_has_band, ``parent_fiber_exact, ``signed_gate_with_band] do
    for a in (← collectAxioms n) do
      if ![``propext, ``Classical.choice, ``Quot.sound].contains a then
        throwError m!"nonstandard signed fiber axiom in {n}: {a}"
  logInfo "SIGNED FIBER PASSED: exactly three bounded sources per parent; the parent and band recover the source without replacing the gate."

#audit_signed_fiber
end SignalY.ProofView.SignedWindow

import SignalY.ProofViewManuscriptLink

open SignalY.Recovery SignalY.ThreeLatticeSequence SignalY.ProofView.Eventuality

namespace SignalY.ProofView.SignedWindow

abbrev Source := {x : Int // -121 ≤ x ∧ x ≤ 121}
abbrev Parent := {x : Int // -40 ≤ x ∧ x ≤ 40}

def sourceIndex (a : Source) : Nat := (a.val + 121).toNat
def parentIndex (a : Parent) : Nat := (a.val + 40).toNat

theorem source_index_cast (a : Source) : (sourceIndex a : Int) = a.val + 121 := by
  exact Int.toNat_of_nonneg (by have h := a.property.1; omega)

theorem parent_index_cast (a : Parent) : (parentIndex a : Int) = a.val + 40 := by
  exact Int.toNat_of_nonneg (by have h := a.property.1; omega)

def encodeSource (a : Source) : Word 5 := decode 5 (sourceIndex a)
def encodeParent (p : Parent) : Word 4 := decode 4 (parentIndex p)
def recoverSource (w : Word 5) : Int := (encode 5 w : Int) - 121
def recoverParent (w : Word 4) : Int := (encode 4 w : Int) - 40

theorem recover_source (a : Source) : recoverSource (encodeSource a) = a.val := by
  have upper := a.property.2
  have h := source_index_cast a
  have bound : sourceIndex a < 3^5 := by change sourceIndex a < 243; omega
  unfold recoverSource encodeSource
  rw [reconstruct 5 _ bound, h]
  omega

theorem recover_parent (p : Parent) : recoverParent (encodeParent p) = p.val := by
  have upper := p.property.2
  have h := parent_index_cast p
  have bound : parentIndex p < 3^4 := by change parentIndex p < 81; omega
  unfold recoverParent encodeParent
  rw [reconstruct 4 _ bound, h]
  omega

theorem source_injective : Function.Injective encodeSource := by
  intro a b equal
  apply Subtype.ext
  simpa only [recover_source] using congrArg recoverSource equal

theorem parent_injective : Function.Injective encodeParent := by
  intro a b equal
  apply Subtype.ext
  simpa only [recover_parent] using congrArg recoverParent equal

theorem displacement_preserved (a b : Source) :
    (encode 5 (encodeSource b) : Int) - (encode 5 (encodeSource a) : Int) = b.val - a.val := by
  have ha := recover_source a
  have hb := recover_source b
  unfold recoverSource at ha hb
  omega

/-- The signed parent is the centered representative of the class modulo 81. -/
def projected (a : Source) : Parent :=
  ⟨(a.val + 121) % 81 - 40, by
    have lo := Int.emod_nonneg (a.val+121) (by decide : (81 : Int) ≠ 0)
    have hi := Int.emod_lt_of_pos (a.val+121) (by decide : (0 : Int) < 81)
    omega⟩

theorem projection_commutes (a : Source) :
    truncate 4 1 (encodeSource a) = encodeParent (projected a) := by
  apply (SignalY.ProofView.ManuscriptLink.parent_iff_retained_residue _ _).mpr
  have source := source_index_cast a
  have parent := parent_index_cast (projected a)
  have sa := a.property.2
  have pa := (projected a).property.2
  have srcBound : sourceIndex a < 3^5 := by change sourceIndex a < 243; omega
  have dstBound : parentIndex (projected a) < 3^4 := by change parentIndex (projected a) < 81; omega
  change encode 5 (encodeSource a) % 81 = encode 4 (encodeParent (projected a))
  unfold encodeSource encodeParent
  rw [reconstruct 5 _ srcBound, reconstruct 4 _ dstBound]
  change sourceIndex a % 81 = parentIndex (projected a)
  have hc : ((sourceIndex a % 81 : Nat) : Int) = (a.val + 121) % 81 := by
    omega
  change ((parentIndex (projected a) : Nat) : Int) = (a.val + 121) % 81 - 40 + 40 at parent
  omega

def signedRoot (a : Source) (p : Parent) : Tracework.Rel Int Int :=
  fun x y => x = a.val ∧ y = p.val

def locked (a : Source) (p : Parent) : LockedState Int Int (signedRoot a p) 5 :=
  ⟨signedRoot a p, rfl, fun w => w = encodeSource a⟩

def signedMembership (a : Source) (p : Parent) (w : Word 5) :
    Decidable ((locked a p).carrier w) :=
  seedMembership 5 (sourceIndex a) 0 w

def signedGate (a candidate : Source) (p : Parent) :
    Option (ClosedMove (n:=4) (k:=1) (locked a p) (encodeParent p)) :=
  @recheckMove Int Int (signedRoot a p) 4 1 (locked a p) (encodeParent p) (encodeSource candidate)
    (signedMembership a p (encodeSource candidate))

theorem signed_gate_iff (a candidate : Source) (p : Parent) :
    (signedGate a candidate p).isSome = true ↔ candidate = a ∧ projected candidate = p := by
  have check := @recheckMove_iff Int Int (signedRoot a p) 4 1 (locked a p)
    (encodeParent p) (encodeSource candidate) (signedMembership a p (encodeSource candidate))
  change (signedGate a candidate p).isSome = true ↔ _ at check
  refine check.trans ?_
  rw [projection_commutes]
  change (encodeSource candidate = encodeSource a ∧ encodeParent (projected candidate) = encodeParent p) ↔ _
  exact ⟨fun h => ⟨source_injective h.1, parent_injective h.2⟩, fun h =>
    ⟨congrArg encodeSource h.1, congrArg encodeParent h.2⟩⟩

private def eightyOne : Source := ⟨81, by decide⟩
private def zeroSource : Source := ⟨0, by decide⟩
private def zeroParent : Parent := ⟨0, by decide⟩
private def oneParent : Parent := ⟨1, by decide⟩

theorem distinct_sources_share_parent :
    eightyOne ≠ zeroSource ∧ projected eightyOne = zeroParent ∧ projected zeroSource = zeroParent := by
  refine ⟨?_, rfl, rfl⟩
  intro h
  have h' := congrArg Subtype.val h
  change (81 : Int) = 0 at h'
  omega

theorem same_parent_does_not_recover_source :
    (signedGate eightyOne eightyOne zeroParent).isSome = true ∧
    signedGate eightyOne zeroSource zeroParent = none ∧
    signedGate eightyOne eightyOne oneParent = none :=
  ⟨rfl,rfl,rfl⟩

open Lean Elab Command in
elab "#audit_signed_window" : command => do
  for n in [``recover_source, ``recover_parent, ``displacement_preserved, ``projection_commutes,
      ``signed_gate_iff, ``distinct_sources_share_parent, ``same_parent_does_not_recover_source] do
    for a in (← collectAxioms n) do
      if ![``propext, ``Classical.choice, ``Quot.sound].contains a then
        throwError m!"nonstandard signed window axiom in {n}: {a}"
  logInfo "SIGNED WINDOW PASSED: encoding preserves displacement and the signed parent; 81 is admitted, 0 shares its parent but is gated."

#audit_signed_window
end SignalY.ProofView.SignedWindow

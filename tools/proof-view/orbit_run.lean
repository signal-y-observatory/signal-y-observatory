
import SignalY.ThreeLatticeSequence

open SignalY.Recovery SignalY.RecursiveAffine SignalY.AffineProjection
open SignalY.ThreeLatticeSequence

namespace SignalY.ProofView.Orbit

-- A deliberately finite carrier: a retained two-trit word, one projected trit.
def witnesses (source : Fin 9) : Word 2 → Prop := fun w => w = decode 2 source.val
def claim (source : Fin 9) (b : Fin 3) : Tracework.Rel Nat Nat :=
  fun x y => x = source.val ∧ y = b.val

def lock (source : Fin 9) (b : Fin 3) : LockedState Nat Nat (claim source b) 2 :=
  ⟨claim source b, rfl, witnesses source⟩

theorem singleton_closed {n : Nat} (u : Word n) : Closed (fun w => w = u) := by
  intro x y hx hy
  subst x
  subst y
  have h : Tracework.RecursiveGrowth.third (coords n u) (coords n u) = coords n u := by
    funext i
    have step : ∀ t : Fin 3, t+t-t = t := by decide
    exact step _
  unfold wordThird
  rw [h, word_coords]

theorem exact_iff (source : Fin 9) (p : Word 1) :
    exactStage 1 1 (witnesses source) p ↔ truncate 1 1 (decode 2 source.val) = p := by
  constructor
  · rintro ⟨w, hw, hp⟩
    have h : w = decode 2 source.val := hw _ (singleton_closed _) (fun _ hy => hy)
    rw [h] at hp
    exact hp
  · intro hp
    exact ⟨decode 2 source.val, extensive _ _ rfl, hp⟩

theorem compatibility (source : Fin 9) (b : Fin 3) :
    truncate 1 1 (decode 2 source.val) = decode 1 b.val ↔ source.val % 3 = b.val := by
  constructor
  · intro h
    have e := connected_parent 1 1 (decode 2 source.val)
    rw [h, reconstruct 2 _ source.isLt, reconstruct 1 _ b.isLt] at e
    exact e.symm
  · intro h
    have e := connected_parent 1 1 (decode 2 source.val)
    rw [reconstruct 2 _ source.isLt, h, ← reconstruct 1 _ b.isLt] at e
    simpa only [recover] using congrArg (decode 1) e

theorem container (source : Fin 9) (b : Fin 3) :
    ((advance (n:=1) (k:=1) (lock source b)).relation = claim source b) ∧
    ((exactStage 1 1 (witnesses source) (decode 1 b.val) ↔ source.val % 3 = b.val) ∧
     (residueStage 1 1 (witnesses source) b.val ↔ source.val % 3 = b.val) ∧
     (Hull (Image 1 1 (witnesses source)) (decode 1 b.val) ↔ source.val % 3 = b.val)) := by
  have step := cycle 1 1 (witnesses source) (decode 1 b.val)
  have exactMatch := (exact_iff source _).trans (compatibility source b)
  have residueMatch := step.1.symm.trans exactMatch
  have affineMatch := step.2.symm.trans residueMatch
  rw [reconstruct 1 _ b.isLt] at residueMatch
  exact ⟨advance_locked (n:=1) (k:=1) (lock source b), exactMatch, residueMatch, affineMatch⟩

theorem accepted (source : Fin 9) (b : Fin 3) (h : source.val % 3 = b.val) :
    exactStage 1 1 (witnesses source) (decode 1 b.val) ∧
    residueStage 1 1 (witnesses source) b.val ∧
    Hull (Image 1 1 (witnesses source)) (decode 1 b.val) :=
  let proof := (container source b).2
  ⟨proof.1.mpr h, proof.2.1.mpr h, proof.2.2.mpr h⟩

theorem excluded (source : Fin 9) (b : Fin 3) (h : source.val % 3 ≠ b.val) :
    (¬ exactStage 1 1 (witnesses source) (decode 1 b.val)) ∧
    (¬ residueStage 1 1 (witnesses source) b.val) ∧
    (¬ Hull (Image 1 1 (witnesses source)) (decode 1 b.val)) :=
  let proof := (container source b).2
  ⟨fun p => h (proof.1.mp p), fun p => h (proof.2.1.mp p), fun p => h (proof.2.2.mp p)⟩

def compatibleSources (b : Fin 3) : List Nat :=
  (List.range 9).filter (fun c => decide (c % 3 = b.val))

theorem reverse_container (source : Fin 9) (b : Fin 3) :
    source.val ∈ compatibleSources b ↔ truncate 1 1 (decode 2 source.val) = decode 1 b.val := by
  simp [compatibleSources, compatibility, source.isLt]

theorem retained_iff (source candidate : Fin 9) :
    witnesses source (decode 2 candidate.val) ↔ candidate = source := by
  constructor
  · intro h
    apply Fin.ext
    have e := congrArg (encode 2) h
    simpa only [reconstruct 2 _ candidate.isLt, reconstruct 2 _ source.isLt] using e
  · intro h
    subst candidate
    rfl

theorem separate_witnesses (left right : Fin 9) (h : left ≠ right) :
    (¬ witnesses left (decode 2 right.val)) ∧
    (¬ witnesses right (decode 2 left.val)) :=
  ⟨fun hr => h ((retained_iff _ _).mp hr).symm, fun hl => h ((retained_iff _ _).mp hl)⟩

theorem shared_fiber (left right : Fin 9) (b : Fin 3)
    (hl : left.val % 3 = b.val) (hr : right.val % 3 = b.val) :
    left.val ∈ compatibleSources b ∧ right.val ∈ compatibleSources b :=
  ⟨(reverse_container _ _).mpr ((compatibility _ _).mpr hl),
   (reverse_container _ _).mpr ((compatibility _ _).mpr hr)⟩

def run : IO Unit := do
  let some a ← IO.getEnv "SIGNAL_Y_ORBIT_SOURCE" | throw <| IO.userError "missing source"
  let some b ← IO.getEnv "SIGNAL_Y_ORBIT_RESULT" | throw <| IO.userError "missing pinned result"
  let some a := a.toNat? | throw <| IO.userError "source is not a natural number"
  let some b := b.toNat? | throw <| IO.userError "result is not a natural number"
  if ha : a < 9 then
    if hb : b < 3 then
      let source : Fin 9 := ⟨a,ha⟩
      let target : Fin 3 := ⟨b,hb⟩
      let fits := decide (source.val % 3 = target.val)
      IO.println s!"SYORBIT|CASE|{a}|{b}|{fits}"
      for c in compatibleSources target do
        IO.println s!"SYORBIT|CANDIDATE|{c}"
      IO.println "SYORBIT|DONE"
    else throw <| IO.userError "pinned result must be one trit"
  else throw <| IO.userError "source must be two trits"

open Lean Elab Command in
elab "#admit_signal_y_orbit" : command => do
  for n in [``container, ``accepted, ``excluded, ``reverse_container, ``retained_iff, ``separate_witnesses, ``shared_fiber] do
    for a in (← collectAxioms n) do
      if ![``propext, ``Classical.choice, ``Quot.sound].contains a then
        throwError m!"nonstandard orbit axiom in {n}: {a}"
  logInfo "SYORBIT|ADMITTED"

def SideVerdict (a : Fin 9) (b : Fin 3) (met : Bool) : Prop :=
  if met then
    exactStage 1 1 (witnesses a) (decode 1 b.val) ∧
    residueStage 1 1 (witnesses a) b.val ∧ Hull (Image 1 1 (witnesses a)) (decode 1 b.val)
  else
    (¬ exactStage 1 1 (witnesses a) (decode 1 b.val)) ∧
    (¬ residueStage 1 1 (witnesses a) b.val) ∧
    (¬ Hull (Image 1 1 (witnesses a)) (decode 1 b.val))

theorem side_verdict (a : Fin 9) (b : Fin 3) :
    SideVerdict a b (decide (a.val % 3 = b.val)) := by
  by_cases h : a.val % 3 = b.val
  · simpa [SideVerdict, h] using accepted a b h
  · simpa [SideVerdict, h] using excluded a b h

def IdentityVerdict (a c : Fin 9) (same : Bool) : Prop :=
  if same then
    witnesses a (decode 2 c.val) ∧ witnesses c (decode 2 a.val)
  else
    (¬ witnesses a (decode 2 c.val)) ∧ (¬ witnesses c (decode 2 a.val))

theorem identity_verdict (a c : Fin 9) : IdentityVerdict a c (decide (a = c)) := by
  by_cases h : a = c
  · simpa [IdentityVerdict, h] using And.intro ((retained_iff a c).mpr h.symm) ((retained_iff c a).mpr h)
  · simpa [IdentityVerdict, h] using separate_witnesses a c h

open Lean Elab Command in
elab "#signal_y_comparison_receipt" : command => do
  let some right ← liftIO (IO.getEnv "SIGNAL_Y_COMPARE_RIGHT") | return
  let some left ← liftIO (IO.getEnv "SIGNAL_Y_ORBIT_SOURCE") | throwError "missing comparison source"
  let some held ← liftIO (IO.getEnv "SIGNAL_Y_ORBIT_RESULT") | throwError "missing comparison result"
  let some a := left.toNat? | throwError "invalid comparison source"
  let some c := right.toNat? | throwError "invalid comparison peer"
  let some b := held.toNat? | throwError "invalid comparison result"
  if a >= 9 || c >= 9 || b >= 3 then throwError "comparison outside the bounded orbit carrier"
  let num (n : Nat) : TSyntax `term := ⟨Syntax.mkNumLit (toString n)⟩
  let truth (v : Bool) : CommandElabM (TSyntax `term) :=
    if v then `(true) else `(false)
  let av := num a
  let cv := num c
  let bv := num b
  let am ← truth (a % 3 = b)
  let cm ← truth (c % 3 = b)
  let sm ← truth (a = c)
  let candidates := (List.range 9).filter (fun n => n % 3 = b)
  let memberTerms := candidates.toArray.map num
  let leftDecl := mkIdent (Name.mkSimple "checked_left")
  let rightDecl := mkIdent (Name.mkSimple "checked_right")
  let identityDecl := mkIdent (Name.mkSimple "checked_identity")
  let projectionDecl := mkIdent (Name.mkSimple "checked_projection")
  elabCommand (← `(theorem $leftDecl:ident : SideVerdict ($av : Fin 9) ($bv : Fin 3) $am :=
    side_verdict ($av : Fin 9) ($bv : Fin 3)))
  elabCommand (← `(theorem $rightDecl:ident : SideVerdict ($cv : Fin 9) ($bv : Fin 3) $cm :=
    side_verdict ($cv : Fin 9) ($bv : Fin 3)))
  elabCommand (← `(theorem $identityDecl:ident : IdentityVerdict ($av : Fin 9) ($cv : Fin 9) $sm :=
    identity_verdict ($av : Fin 9) ($cv : Fin 9)))
  elabCommand (← `(theorem $projectionDecl:ident : compatibleSources ($bv : Fin 3) = [$memberTerms,*] := rfl))
  let env ← getEnv
  for (kind, shortName) in [("LEFT", "checked_left"), ("RIGHT", "checked_right"),
                             ("IDENTITY", "checked_identity"), ("PROJECTION", "checked_projection")] do
    let n := ("SignalY.ProofView.Orbit." ++ shortName).toName
    if (env.find? n).isNone then throwError m!"missing checked comparison declaration {n}"
    for ax in (← collectAxioms n) do
      if ![``propext, ``Classical.choice, ``Quot.sound].contains ax then
        throwError m!"nonstandard comparison axiom in {n}: {ax}"
    logInfo m!"SYCMP|PROOF|{kind}|{n}"
  let csv := String.intercalate "," (candidates.map toString)
  logInfo m!"SYCMP|CASE|{a}|{c}|{b}|{decide (a % 3 = b)}|{decide (c % 3 = b)}|{decide (a = c)}|{csv}"
  logInfo "SYCMP|DONE"

#admit_signal_y_orbit
#signal_y_comparison_receipt
#eval run

end SignalY.ProofView.Orbit

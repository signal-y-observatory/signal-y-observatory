import SignalY.ProofViewEventuality

open SignalY.Recovery SignalY.ThreeLatticeSequence SignalY.ProofView.Eventuality

namespace SignalY.ProofView.RepositoryProjection

def heldRel {n k : Nat} (source : Word (k+n)) : Tracework.Rel (Word (k+n)) (Word n) :=
  fun a b => a = source ∧ b = truncate n k source

def lockSource {n k : Nat} (source : Word (k+n)) :
    LockedState (Word (k+n)) (Word n) (heldRel (n:=n) source) (k+n) :=
  ⟨heldRel (n:=n) source, rfl, fun w => w = source⟩

def wordEqual {m : Nat} (a b : Word m) : Decidable (a = b) :=
  if h : encode m a = encode m b then
    isTrue (by simpa only [recover] using congrArg (decode m) h)
  else isFalse (fun e => h (congrArg (encode m) e))

def trySource {n k : Nat} (source candidate : Word (k+n)) :
    Option (ClosedMove (n:=n) (k:=k) (lockSource (n:=n) source) (truncate n k source)) :=
  @recheckMove _ _ (heldRel (n:=n) source) n k (lockSource (n:=n) source)
    (truncate n k source) candidate (wordEqual candidate source)

theorem retained_forms {n k : Nat} (source : Word (k+n)) :
    ∃ layer, trySource (n:=n) (k:=k) source source = some layer ∧ layer.witness.val = source := by
  have h := (@recheckMove_iff _ _ (heldRel (n:=n) source) n k (lockSource (n:=n) source)
    (truncate n k source) source (wordEqual source source)).mpr ⟨rfl,rfl⟩
  change (trySource (n:=n) (k:=k) source source).isSome = true at h
  cases eqn : trySource (n:=n) (k:=k) source source with
  | none => simp [eqn] at h
  | some layer =>
    refine ⟨layer,rfl,?_⟩
    exact @recheckMove_exact_word _ _ (heldRel (n:=n) source) n k (lockSource (n:=n) source)
      (truncate n k source) source (wordEqual source source) layer eqn

theorem substitute_stays_gated {n k : Nat} {source candidate : Word (k+n)}
    (different : source ≠ candidate) : trySource (n:=n) (k:=k) source candidate = none := by
  have checks := @recheckMove_iff _ _ (heldRel (n:=n) source) n k (lockSource (n:=n) source)
    (truncate n k source) candidate (wordEqual candidate source)
  change (trySource (n:=n) (k:=k) source candidate).isSome = true ↔ _ at checks
  cases eqn : trySource (n:=n) (k:=k) source candidate with
  | none => rfl
  | some layer =>
    have hm : (lockSource (n:=n) source).carrier candidate := (checks.mp (by rw [eqn]; rfl)).1
    exact (different hm.symm).elim

/-- The exact parent equality is consumed as a proof, not as a declaration name
or a text match. The gate still demands exact source membership. -/
theorem apply_collision {n k : Nat} {source substitute : Word (k+n)}
    (same : truncate n k source = truncate n k substitute) (different : source ≠ substitute) :
    truncate n k substitute = truncate n k source ∧
    (∃ layer, trySource (n:=n) (k:=k) source source = some layer ∧ layer.witness.val = source) ∧
    trySource (n:=n) (k:=k) source substitute = none :=
  ⟨same.symm, retained_forms source, substitute_stays_gated different⟩

/-- The source terms are inferred directly from a checked projection equality. -/
def caseIndices {n k : Nat} {source substitute : Word (k+n)}
    (_ : truncate n k source = truncate n k substitute) : Nat × Nat × Nat × Nat × Nat :=
  (k+n, n, encode (k+n) source, encode (k+n) substitute, encode n (truncate n k source))

/-- Run both candidates through the same gate used in the theorem. -/
def caseVerdicts {n k : Nat} {source substitute : Word (k+n)}
    (_ : truncate n k source = truncate n k substitute) : Option Nat × Bool :=
  ((trySource (n:=n) (k:=k) source source).map (fun layer => encode (k+n) layer.witness.val),
    (trySource (n:=n) (k:=k) source substitute).isSome)

end SignalY.ProofView.RepositoryProjection

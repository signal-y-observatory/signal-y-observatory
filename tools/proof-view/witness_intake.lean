
import SignalY.ProofViewEventuality

namespace SignalY.ProofView.Intake

inductive Mode where
  | absent | high | parity

def onWitness (mode : Mode) (w a : Nat) : Prop :=
  match mode with
  | .absent => True
  | .high => a / 3 = w
  | .parity => (a / 3) % 2 = w

instance (mode : Mode) (w a : Nat) : Decidable (onWitness mode w a) := by
  cases mode <;> unfold onWitness <;> infer_instance

def compatible (mode : Mode) (b w a : Nat) : Prop :=
  a % 3 = b ∧ onWitness mode w a

instance (mode : Mode) (b w a : Nat) : Decidable (compatible mode b w a) := by
  unfold compatible
  infer_instance

def matchingSources (mode : Mode) (b w cap : Nat) : List Nat :=
  (List.range (cap + 1)).filter (fun a => decide (compatible mode b w a))

theorem matches_exact (mode : Mode) (b w cap a : Nat) :
    a ∈ matchingSources mode b w cap ↔ a < cap + 1 ∧ compatible mode b w a := by
  simp [matchingSources]

theorem matches_distinct (mode : Mode) (b w cap : Nat) :
    (matchingSources mode b w cap).Nodup :=
  (List.nodup_range : (List.range (cap + 1)).Nodup).filter _

inductive Verdict where
  | none
  | one (a : Nat)
  | multiple (a b : Nat)

def classify : List Nat → Verdict
  | [] => .none
  | [a] => .one a
  | a :: b :: _ => .multiple a b

theorem classify_receipt (l : List Nat) (hd : l.Nodup) :
    match classify l with
    | .none => ∀ a, a ∉ l
    | .one a => ∀ c, c ∈ l ↔ c = a
    | .multiple a b => a ∈ l ∧ b ∈ l ∧ a ≠ b := by
  cases l with
  | nil => simp [classify]
  | cons a tail =>
    cases tail with
    | nil => simp [classify]
    | cons b tail =>
      have hab : a ≠ b := fun h => (List.nodup_cons.mp hd).1 (by simp [h])
      simp [classify, hab]

-- A candidate can match without supplying the witness required by this gate.
def supplied : Mode → Prop
  | .absent => False
  | .high | .parity => True

instance (mode : Mode) : Decidable (supplied mode) := by
  cases mode <;> unfold supplied <;> infer_instance

open SignalY.Recovery SignalY.RecursiveAffine SignalY.AffineProjection
open SignalY.ThreeLatticeSequence
open SignalY.ProofView.Eventuality

def sourceState (b : Fin 3) (a : Nat) := seed 2 a b

structure Layer (mode : Mode) (b : Fin 3) (w cap a : Nat) : Prop where
  evidence : supplied mode
  unique : matchingSources mode b.val w cap = [a]
  bounded : a < 9
  endpoint : a % 3 = b.val
  lock : (advance (n:=1) (k:=1) (sourceState b a)).relation = target a b
  exactMember : exactStage 1 1 (sourceState b a).carrier (truncate 1 1 (decode 2 a))
  residueMember : residueStage 1 1 (sourceState b a).carrier (encode 1 (truncate 1 1 (decode 2 a)))
  affineMember : Hull (Image 1 1 (sourceState b a).carrier) (truncate 1 1 (decode 2 a))
  closed : Closed (advance (n:=1) (k:=1) (sourceState b a)).carrier

def formFrom (mode : Mode) (b : Fin 3) (w cap : Nat) (h : supplied mode) (hc : cap < 9)
    (xs : List Nat) (he : matchingSources mode b.val w cap = xs) :
    Option {a : Nat // Layer mode b w cap a} :=
  match xs, he with
  | [a], hm => some ⟨a, by
      have mem : a ∈ matchingSources mode b.val w cap := by rw [hm]; simp
      have matched := (matches_exact mode b.val w cap a).mp mem
      have bounded : a < 9 := by omega
      let p := truncate 1 1 (decode 2 a)
      let layer := closeWitness (n:=1) (k:=1) (sourceState b a) p ⟨decode 2 a, rfl, rfl⟩
      exact ⟨h, hm, bounded, matched.2.1, layer.lock, layer.exactMember,
        layer.residueMember, layer.affineMember, layer.closed⟩⟩
  | _, _ => none

def formLayer (mode : Mode) (b : Fin 3) (w cap : Nat) :
    Option {a : Nat // Layer mode b w cap a} :=
  if h : supplied mode ∧ cap < 9 then formFrom mode b w cap h.1 h.2 _ rfl else none

theorem from_iff (mode : Mode) (b : Fin 3) (w cap : Nat) (h : supplied mode) (hc : cap < 9)
    (xs : List Nat) (he : matchingSources mode b.val w cap = xs) :
    (formFrom mode b w cap h hc xs he).isSome = true ↔ ∃ a, xs = [a] := by
  cases xs with
  | nil => simp [formFrom]
  | cons a tail => cases tail <;> simp [formFrom]

theorem layer_iff (mode : Mode) (b : Fin 3) (w cap : Nat) :
    (formLayer mode b w cap).isSome = true ↔
      (supplied mode ∧ cap < 9) ∧ ∃ a, matchingSources mode b.val w cap = [a] := by
  by_cases h : supplied mode ∧ cap < 9
  · simpa [formLayer, h] using from_iff mode b w cap h.1 h.2 _ rfl
  · simp [formLayer, h]

theorem missing_witness_no_layer (b : Fin 3) (w cap : Nat) :
    formLayer .absent b w cap = none := by simp [formLayer, supplied]


open Lean Elab Command in
elab "#admit_witness_intake" : command => do
  for n in [``matches_exact, ``matches_distinct, ``classify_receipt, ``layer_iff, ``missing_witness_no_layer] do
    for a in (← collectAxioms n) do
      if ![``propext, ``Classical.choice, ``Quot.sound].contains a then
        throwError m!"nonstandard intake axiom in {n}: {a}"
  logInfo "SYINTAKE|ADMITTED"

#admit_witness_intake

def input (key : String) : IO Nat := do
  let some raw ← IO.getEnv key | throw <| IO.userError ("missing " ++ key)
  let some n := raw.toNat? | throw <| IO.userError ("invalid " ++ key)
  return n

def run : IO Unit := do
  let some m ← IO.getEnv "SIGNAL_Y_INTAKE_MODE" | throw <| IO.userError "missing witness mode"
  let b ← input "SIGNAL_Y_INTAKE_B"
  let w ← input "SIGNAL_Y_INTAKE_W"
  let cap ← input "SIGNAL_Y_INTAKE_CAP"
  let bound : Fin 3 ← if h : b < 3 then pure ⟨b, h⟩ else throw (IO.userError "outside the two-trit carrier")
  if cap > 8 then throw <| IO.userError "outside the two-trit carrier"
  let mode ← match m with
    | "none" => if w = 0 then pure Mode.absent else throw <| IO.userError "no witness mode takes no value"
    | "high" => if w < 3 then pure Mode.high else throw <| IO.userError "high trit must be 0-2"
    | "parity" => if w < 2 then pure Mode.parity else throw <| IO.userError "parity must be 0-1"
    | _ => throw <| IO.userError "unrecognized witness mode"
  let found := matchingSources mode b w cap
  IO.println s!"SYINTAKE|CASE|{b}|{m}|{w}|{cap}"
  for source in found do IO.println s!"SYINTAKE|MATCH|{source}"
  match classify found with
  | .none => IO.println "SYINTAKE|NONE"
  | .one a => IO.println s!"SYINTAKE|ONE|{a}"
  | .multiple a c => IO.println s!"SYINTAKE|MULTIPLE|{a}|{c}"
  match formLayer mode bound w cap with
  | none => IO.println "SYINTAKE|LAYER|GATED"
  | some layer => IO.println s!"SYINTAKE|LAYER|FORMED|{layer.val}"
  IO.println "SYINTAKE|DONE"

#eval run

end SignalY.ProofView.Intake


import SignalY.ThreeLatticeSequence

open SignalY.Recovery SignalY.RecursiveAffine SignalY.AffineProjection
open SignalY.ThreeLatticeSequence

namespace SignalY.ProofView.Eventuality

def target (source : Nat) (b : Fin 3) : Tracework.Rel Nat Nat :=
  fun x y => x = source ∧ y = b.val

def seed (width source : Nat) (b : Fin 3) : LockedState Nat Nat (target source b) width :=
  ⟨target source b, rfl, fun w => w = decode width source⟩

theorem step_from {A B : Type} {root : Tracework.Rel A B} {n k : Nat}
    (s : LockedState A B root (k+n)) (w : Word (k+n)) (hw : s.carrier w) :
    (advance (n:=n) (k:=k) s).relation = root ∧
    exactStage n k s.carrier (truncate n k w) ∧
    residueStage n k s.carrier (encode n (truncate n k w)) ∧
    Hull (Image n k s.carrier) (truncate n k w) := by
  have e : exactStage n k s.carrier (truncate n k w) := ⟨w, extensive _ _ hw, rfl⟩
  have r := (cycle n k s.carrier _).1.mp e
  exact ⟨advance_locked (n:=n) (k:=k) s, e, r, (cycle n k s.carrier _).2.mp r⟩

/-- A retained source must belong to this exact carrier and project to this exact parent. -/
def MoveWitness {A B : Type} {root : Tracework.Rel A B} {n k : Nat}
    (s : LockedState A B root (k+n)) (p : Word n) :=
  {w : Word (k+n) // s.carrier w ∧ truncate n k w = p}

/-- Formation retains the source and certifies all three accounts at the held parent. -/
structure ClosedMove {A B : Type} {root : Tracework.Rel A B} {n k : Nat}
    (s : LockedState A B root (k+n)) (p : Word n) where
  witness : MoveWitness (n:=n) (k:=k) s p
  lock : (advance (n:=n) (k:=k) s).relation = root
  exactMember : exactStage n k s.carrier p
  residueMember : residueStage n k s.carrier (encode n p)
  affineMember : Hull (Image n k s.carrier) p
  closed : Closed (advance (n:=n) (k:=k) s).carrier

def closeWitness {A B : Type} {root : Tracework.Rel A B} {n k : Nat}
    (s : LockedState A B root (k+n)) (p : Word n)
    (w : MoveWitness (n:=n) (k:=k) s p) : ClosedMove (n:=n) (k:=k) s p := by
  have step := step_from (n:=n) (k:=k) s w.val w.property.1
  rw [w.property.2] at step
  exact ⟨w, step.1, step.2.1, step.2.2.1, step.2.2.2, cycle_closed n k s.carrier⟩

def formMove {A B : Type} {root : Tracework.Rel A B} {n k : Nat}
    (s : LockedState A B root (k+n)) (p : Word n)
    (input : Option (MoveWitness (n:=n) (k:=k) s p)) :
    Option (ClosedMove (n:=n) (k:=k) s p) :=
  input.map (closeWitness (n:=n) (k:=k) s p)

theorem formMove_iff {A B : Type} {root : Tracework.Rel A B} {n k : Nat}
    (s : LockedState A B root (k+n)) (p : Word n)
    (input : Option (MoveWitness (n:=n) (k:=k) s p)) :
    (formMove s p input).isSome = true ↔ input.isSome = true := by
  cases input <;> rfl

theorem formMove_none {A B : Type} {root : Tracework.Rel A B} {n k : Nat}
    (s : LockedState A B root (k+n)) (p : Word n) :
    formMove (n:=n) (k:=k) s p none = none := rfl

theorem formMove_retains_exact_witness {A B : Type} {root : Tracework.Rel A B} {n k : Nat}
    (s : LockedState A B root (k+n)) (p : Word n)
    (input : Option (MoveWitness (n:=n) (k:=k) s p)) :
    (formMove s p input).map ClosedMove.witness = input := by
  cases input <;> rfl

/-- A projected endpoint cannot stand in for membership in the original carrier. -/
def recheckMove {A B : Type} {root : Tracework.Rel A B} {n k : Nat}
    (s : LockedState A B root (k+n)) (p : Word n) (candidate : Word (k+n))
    [Decidable (s.carrier candidate)] : Option (ClosedMove (n:=n) (k:=k) s p) :=
  if hm : s.carrier candidate then
    if hp : encode n (truncate n k candidate) = encode n p then
      have parent : truncate n k candidate = p := by
        simpa only [recover] using congrArg (decode n) hp
      formMove (n:=n) (k:=k) s p (some ⟨candidate, hm, parent⟩)
    else none
  else none

theorem recheckMove_iff {A B : Type} {root : Tracework.Rel A B} {n k : Nat}
    (s : LockedState A B root (k+n)) (p : Word n) (candidate : Word (k+n))
    [Decidable (s.carrier candidate)] :
    (recheckMove (n:=n) (k:=k) s p candidate).isSome = true ↔
      s.carrier candidate ∧ truncate n k candidate = p := by
  by_cases hm : s.carrier candidate
  · by_cases hp : encode n (truncate n k candidate) = encode n p
    · have parent : truncate n k candidate = p := by
        simpa only [recover] using congrArg (decode n) hp
      simp [recheckMove, hm, parent, formMove, Option.isSome] <;> rfl
    · have hne : truncate n k candidate ≠ p := fun he => hp (congrArg (encode n) he)
      simp [recheckMove, hm, hp, hne]
  · simp [recheckMove, hm]

theorem recheckMove_exact_word {A B : Type} {root : Tracework.Rel A B} {n k : Nat}
    (s : LockedState A B root (k+n)) (p : Word n) (candidate : Word (k+n))
    [Decidable (s.carrier candidate)] (layer : ClosedMove (n:=n) (k:=k) s p)
    (h : recheckMove (n:=n) (k:=k) s p candidate = some layer) :
    layer.witness.val = candidate := by
  by_cases hm : s.carrier candidate
  · by_cases hp : encode n (truncate n k candidate) = encode n p
    · have he : closeWitness (n:=n) (k:=k) s p ⟨candidate, hm, by
          simpa only [recover] using congrArg (decode n) hp⟩ = layer := by
        rw [recheckMove, dite_eq_left hm, dite_eq_left hp] at h
        exact Option.some.inj h
      rw [← he]
      rfl
    · simp [recheckMove, hm, hp] at h
  · simp [recheckMove, hm] at h

def seedMembership (width source : Nat) (b : Fin 3) (w : Word width) :
    Decidable ((seed width source b).carrier w) :=
  if h : encode width w = encode width (decode width source) then
    isTrue (by change w = decode width source; simpa only [recover] using congrArg (decode width) h)
  else isFalse (fun hw => h (congrArg (encode width) hw))



/-- A single address in a checked history. Its word is a member of the exact current carrier. -/
structure RoutePoint {A B : Type} (root : Tracework.Rel A B) where
  width : Nat
  state : LockedState A B root width
  word : Word width
  member : state.carrier word

def RoutePoint.wordAt {A B : Type} {root : Tracework.Rel A B}
    (q : RoutePoint root) {w : Nat} (h : q.width = w) : Word w := h ▸ q.word

def RoutePoint.stateAt {A B : Type} {root : Tracework.Rel A B}
    (q : RoutePoint root) {w : Nat} (h : q.width = w) : LockedState A B root w := h ▸ q.state

theorem RoutePoint.memberAt {A B : Type} {root : Tracework.Rel A B}
    (q : RoutePoint root) {w : Nat} (h : q.width = w) :
    (q.stateAt h).carrier (q.wordAt h) := by
  cases h
  exact q.member

def RoutePoint.value {A B : Type} {root : Tracework.Rel A B} (q : RoutePoint root) : Nat :=
  encode q.width q.word

structure RouteHop {A B : Type} {root : Tracework.Rel A B} (q : RoutePoint root) where
  nextWidth : Nat
  drop : Nat
  width_eq : q.width = drop + nextWidth
  targetWord : Word nextWidth
  layer : ClosedMove (n:=nextWidth) (k:=drop) (q.stateAt width_eq) targetWord
  sameWitness : layer.witness.val = q.wordAt width_eq

def RouteHop.destination {A B : Type} {root : Tracework.Rel A B} {q : RoutePoint root}
    (h : RouteHop q) : RoutePoint root :=
  ⟨h.nextWidth, advance (n:=h.nextWidth) (k:=h.drop) (q.stateAt h.width_eq),
    h.targetWord, h.layer.residueMember⟩

theorem RouteHop.exact_handoff {A B : Type} {root : Tracework.Rel A B}
    {q : RoutePoint root} (h : RouteHop q) :
    truncate h.nextWidth h.drop (q.wordAt h.width_eq) = h.destination.word := by
  rw [← h.sameWitness]
  exact h.layer.witness.property.2

/-- None at any point forms no hop, even if a candidate target fits after projection. -/
def RoutePoint.formHop {A B : Type} {root : Tracework.Rel A B}
    (q : RoutePoint root) (n k : Nat) (h : q.width = k+n)
    (hasWitness : Bool) : Option (RouteHop q) :=
  if hasWitness then
    let w := q.wordAt h
    let s := q.stateAt h
    let p := truncate n k w
    let layer := closeWitness (n:=n) (k:=k) s p ⟨w, q.memberAt h, rfl⟩
    some ⟨n,k,h,p,layer,rfl⟩
  else none

theorem RoutePoint.formHop_missing {A B : Type} {root : Tracework.Rel A B}
    (q : RoutePoint root) (n k : Nat) (h : q.width = k+n) :
    q.formHop n k h false = none := rfl

/-- The tape cannot append a hop from another point or replace the retained intermediate. -/
inductive RouteTrace {A B : Type} {root : Tracework.Rel A B} (start : RoutePoint root) :
    RoutePoint root → Type where
  | start : RouteTrace start start
  | append {current : RoutePoint root} :
      RouteTrace start current → (hop : RouteHop current) → RouteTrace start hop.destination

def RouteTrace.extend {A B : Type} {root : Tracework.Rel A B} {start current : RoutePoint root}
    (tape : RouteTrace start current) (next : Option (RouteHop current)) :
    Option (Σ stop : RoutePoint root, RouteTrace start stop) :=
  next.map fun hop => ⟨hop.destination, .append tape hop⟩

theorem RouteTrace.extend_missing {A B : Type} {root : Tracework.Rel A B}
    {start current : RoutePoint root} (tape : RouteTrace start current) :
    tape.extend none = none := rfl


def RouteTrace.values {A B : Type} {root : Tracework.Rel A B} {start current : RoutePoint root} :
    RouteTrace start current → List Nat
  | .start => [start.value]
  | .append tape hop => tape.values ++ [hop.destination.value]

theorem RouteTrace.last {A B : Type} {root : Tracework.Rel A B} {start current : RoutePoint root}
    (tape : RouteTrace start current) : tape.values.getLast? = some current.value := by
  cases tape <;> simp [RouteTrace.values]

theorem carry_witness {root : Tracework.Rel Nat Nat} {i j : Nat}
    (h : i = j) (s : LockedState Nat Nat root i) (w : Word i) (hw : s.carrier w) :
    (h ▸ s : LockedState Nat Nat root j).carrier (h ▸ w) := by
  cases h
  exact hw

theorem direct_endpoint (k source : Nat) :
    encode 1 (truncate 1 k (decode (k+1) source)) = source % 3 := by
  rw [truncate_decode, encode_decode_mod]

theorem step_preserves_endpoint (n k : Nat) (hn : 0 < n) (w : Word (k+n)) :
    encode n (truncate n k w) % 3 = encode (k+n) w % 3 := by
  rw [connected_parent]
  have hd : 3 ∣ 3^n := by
    obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    exact ⟨3^t, by simp [Nat.pow_succ, Nat.mul_comm]⟩
  exact Nat.mod_mod_of_dvd _ hd

end SignalY.ProofView.Eventuality

import BroadcastFiniteRepair

namespace SignalY.BroadcastFiniteRound
open SignalY.BroadcastFiniteRepair

inductive Route where
  | direct | repair | unheard
  deriving Repr, DecidableEq

def route (p : Packet) (m : List Ack) : Route :=
  match audition p m with
  | .delivered _ => .direct
  | .overheard _ => .repair
  | .retry _ => .unheard

def schedule (xs : Attempts) : List (Nat × Route) :=
  xs.map fun (p,m) => (p.tag,route p m)

def directReads (xs : Attempts) : List Packet :=
  xs.filterMap fun (p,m) =>
    match audition p m with
    | .delivered q => some q
    | _ => none

def compareTag (id : Nat) (p : Option Packet) : Option Packet :=
  p.filter (fun x => x.tag == id)

/-- Reassembly reads only public routes and the receiver's two streams of receipts. -/
def assemble : List (Nat × Route) → List Packet → List Packet → List (Option Packet)
  | [], _, _ => []
  | (_, .unheard)::xs, d, r => none :: assemble xs d r
  | (id, .direct)::xs, d, r => compareTag id d.head? :: assemble xs d.tail r
  | (id, .repair)::xs, d, r => compareTag id r.head? :: assemble xs d r.tail

def expected : Attempts → Nat → List (Option Packet)
  | [], _ => []
  | (p,m)::xs,n =>
    match route p m with
    | .direct => some p :: expected xs n
    | .unheard => none :: expected xs n
    | .repair =>
      match n with
      | 0 => none :: expected xs 0
      | k+1 => some p :: expected xs k

theorem attempt_keeps_packet (p : Packet) (m : List Ack) :
    match audition p m with
    | .delivered q | .overheard q | .retry q => q = p := by
  induction m with
  | nil => rfl
  | cons ack m ih =>
    rcases ack with ⟨a,b⟩
    cases a <;> cases b <;> simp [audition,firstAttempt,observed,ih]

theorem assemble_exact (xs : Attempts) (n : Nat) :
    assemble (schedule xs) (directReads xs) ((seed xs).take n) = expected xs n := by
  induction xs generalizing n with
  | nil => rfl
  | cons head xs ih =>
    rcases head with ⟨p,m⟩
    have eq := attempt_keeps_packet p m
    cases h : audition p m with
    | retry q =>
      change assemble ((p.tag,route p m) :: schedule xs) _ _ = _
      simp [route,h,directReads,seed,assemble,expected] at *
      exact ih n
    | delivered q =>
      simp only [h] at eq
      subst q
      change assemble ((p.tag,route p m) :: schedule xs) _ _ = _
      simp [route,h,directReads,seed,assemble,expected,compareTag] at *
      exact ih n
    | overheard q =>
      simp only [h] at eq
      subst q
      cases n with
      | zero =>
        change assemble ((p.tag,route p m) :: schedule xs) _ _ = _
        simp [route,h,directReads,seed,assemble,expected,compareTag] at *
        simpa using ih 0
      | succ n =>
        change assemble ((p.tag,route p m) :: schedule xs) _ _ = _
        simp [route,h,directReads,seed,assemble,expected,compareTag] at *
        exact ih n

abbrev Image := List (Option Packet) × List (Option Packet)
def readResult (x y : Attempts) (r : Result) : Image :=
  (assemble (schedule x) (directReads x) r.left,
   assemble (schedule y) (directReads y) r.right)

def round (x y : Attempts) (masks : List Ack) : Image :=
  readResult x y (run (seed x,seed y) masks)

theorem round_exact (x y : Attempts) (masks : List Ack) :
    round x y masks = (expected x (successes Prod.fst masks),
                         expected y (successes Prod.snd masks)) := by
  have ⟨l,r,_⟩ := exact_for_every_trace (seed x,seed y) masks
  unfold round readResult
  rw [l,r,assemble_exact,assemble_exact]

def heard (xs : Attempts) : Prop :=
  ∀ p m, (p,m) ∈ xs → route p m ≠ .unheard

theorem expected_full (xs : Attempts) (n : Nat) (h : heard xs)
    (enough : (seed xs).length ≤ n) :
    expected xs n = xs.map (fun a => some a.1) := by
  induction xs generalizing n with
  | nil => rfl
  | cons head xs ih =>
    rcases head with ⟨p,m⟩
    have htail : heard xs := by
      intro q ms hm
      exact h q ms (List.mem_cons_of_mem _ hm)
    have hhead := h p m (by simp)
    cases hr : audition p m with
    | retry q => exact False.elim (hhead (by simp [route,hr]))
    | delivered q =>
      have e : (seed xs).length ≤ n := by simpa [seed,hr] using enough
      simp [expected,route,hr,ih n htail e]
    | overheard q =>
      cases n with
      | zero => simp [seed,hr] at enough
      | succ k =>
        have e : (seed xs).length ≤ k := by simpa [seed,hr] using enough
        simp [expected,route,hr,ih k htail e]

theorem full_needs_every_receipt (xs : Attempts) (n : Nat)
    (h : expected xs n = xs.map (fun a => some a.1)) :
    heard xs ∧ (seed xs).length ≤ n := by
  induction xs generalizing n with
  | nil =>
    exact ⟨by intro p m h; simp at h, by simp [seed]⟩
  | cons head xs ih =>
    rcases head with ⟨p,m⟩
    have liftHeard (ht : heard xs) (hp : route p m ≠ .unheard) : heard ((p,m)::xs) := by
      intro q ms mem
      rcases List.mem_cons.mp mem with eq | tail
      · cases eq; exact hp
      · exact ht q ms tail
    cases hr : audition p m with
    | retry q => simp [expected,route,hr] at h
    | delivered q =>
      have ht : expected xs n = xs.map (fun a => some a.1) := by
        simpa [expected,route,hr] using h
      obtain ⟨heardTail,len⟩ := ih n ht
      exact ⟨liftHeard heardTail (by simp [route,hr]), by simpa [seed,hr] using len⟩
    | overheard q =>
      cases n with
      | zero => simp [expected,route,hr] at h
      | succ k =>
        have ht : expected xs k = xs.map (fun a => some a.1) := by
          simpa [expected,route,hr] using h
        obtain ⟨heardTail,len⟩ := ih k ht
        exact ⟨liftHeard heardTail (by simp [route,hr]), by simpa [seed,hr] using len⟩

theorem whole_round_iff (x y : Attempts) (masks : List Ack) :
    round x y masks = (x.map (fun a => some a.1), y.map (fun a => some a.1)) ↔
    (heard x ∧ (seed x).length ≤ successes Prod.fst masks) ∧
    (heard y ∧ (seed y).length ≤ successes Prod.snd masks) := by
  rw [round_exact,Prod.mk.injEq]
  constructor
  · rintro ⟨hl,hr⟩
    exact ⟨full_needs_every_receipt _ _ hl,full_needs_every_receipt _ _ hr⟩
  · rintro ⟨⟨hl,ll⟩,⟨hr,lr⟩⟩
    exact ⟨expected_full _ _ hl ll,expected_full _ _ hr lr⟩

theorem round_recovers_original_order (x y : Attempts) (masks : List Ack)
    (hx : heard x) (hy : heard y)
    (lx : (seed x).length ≤ successes Prod.fst masks)
    (ly : (seed y).length ≤ successes Prod.snd masks) :
    round x y masks = (x.map (fun a => some a.1), y.map (fun a => some a.1)) := by
  rw [round_exact,expected_full x _ hx lx,expected_full y _ hy ly]

theorem merge_assoc (a b c : Result) : merge (merge a b) c = merge a (merge b c) := by
  simp [merge,List.append_assoc]

/-- Retain the repair suffix and append only new receipts when a run resumes. -/
theorem resume_run (q : Queue) (before after : List Ack) :
    run q (before ++ after) =
      merge (run q before) (run (run q before).pending after) := by
  induction before generalizing q with
  | nil => cases h : run q after <;> simp [run,merge,h]
  | cons mask before ih =>
    simp only [List.cons_append,run]
    rw [ih (step q mask).pending]
    exact (merge_assoc _ _ _).symm

theorem resumed_round_same_reading (x y : Attempts) (before after : List Ack) :
    let prior := run (seed x,seed y) before
    readResult x y (merge prior (run prior.pending after)) = round x y (before ++ after) := by
  simp only [round,resume_run]

def leftExample : Attempts :=
  [(⟨0,true⟩,[(false,true)]),
   (⟨1,false⟩,[(true,true)]),
   (⟨2,true⟩,[(false,false)])]
def rightExample : Attempts :=
  [(⟨3,false⟩,[(true,false)]),
   (⟨4,true⟩,[(false,true)])]

theorem interrupted_example :
    round leftExample rightExample [(true,false)] =
    ([some ⟨0,true⟩,some ⟨1,false⟩,none],[some ⟨3,false⟩,none]) := by decide

theorem resumed_example :
    round leftExample rightExample [(true,false),(false,true)] =
    ([some ⟨0,true⟩,some ⟨1,false⟩,none],[some ⟨3,false⟩,some ⟨4,true⟩]) := by decide

#print axioms whole_round_iff
#print axioms round_exact
#print axioms round_recovers_original_order
#print axioms resumed_round_same_reading
#print axioms interrupted_example
#print axioms resumed_example
end SignalY.BroadcastFiniteRound

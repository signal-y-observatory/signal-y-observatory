import SignalY.AffineCompositionBridge
import SignalY.GuardedHistory
import SignalY.AtomicHistory
namespace SignalY.AffineHistoryBridge
open SignalY.Recovery SignalY.RecursiveAffine SignalY.AffineProjection SignalY.ThreeLatticeSequence

theorem path_closed {m n : Nat} (p : GuardedHistory.Path m n) (s : Word m → Prop)
    (hs : Closed s) : Closed (GuardedHistory.exactMove p s) := by
  induction p with
  | nil => exact hs
  | step k prev ih => exact image_closed _ k _ ih

theorem path_affine {m n : Nat} (p : GuardedHistory.Path m n) (s : Word m → Prop) :
    GuardedHistory.exactMove p (Hull s) = Hull (GuardedHistory.exactMove p s) := by
  induction p with
  | nil => rfl
  | step k prev ih =>
    simp only [GuardedHistory.exactMove, ih]
    exact funext (fun x => propext (hull_projection _ k _ x))

theorem path_witness {m n : Nat} (p : GuardedHistory.Path m n) (s : Word m → Prop) (x : Word n) :
    Hull (GuardedHistory.exactMove p s) x ↔
      ∃ w, Hull s w ∧ GuardedHistory.move p w=x := by
  rw [← path_affine p s]
  exact GuardedHistory.recover p (Hull s) x

#print axioms path_affine
#print axioms path_witness
end SignalY.AffineHistoryBridge

namespace SignalY.AffineHistoryBridge
open SignalY.Recovery SignalY.RecursiveAffine SignalY.AffineProjection SignalY.ThreeLatticeSequence

theorem locked_path_carrier {A B : Type} {root : Tracework.Rel A B} {m n : Nat}
    (p : GuardedHistory.Path m n) (s : LockedState A B root m) (hs : Closed s.carrier) :
    (GuardedHistory.lockedMove p s).carrier = GuardedHistory.exactMove p s.carrier := by
  induction p with
  | nil => rfl
  | step k prev ih =>
    apply funext
    intro x
    apply propext
    change (advance (k:=k) (GuardedHistory.lockedMove prev s)).carrier x ↔
      Image _ k (GuardedHistory.exactMove prev s.carrier) x
    rw [advance_alignment, ih]
    exact ⟨least _ _ (image_closed _ k _ (path_closed prev s.carrier hs)) (fun _ h => h) x,
      extensive _ x⟩

theorem locked_path_witness {A B : Type} {root : Tracework.Rel A B} {m n : Nat}
    (p : GuardedHistory.Path m n) (s : LockedState A B root m) (hs : Closed s.carrier) (x : Word n) :
    (GuardedHistory.lockedMove p s).carrier x ↔
      ∃ w, s.carrier w ∧ GuardedHistory.move p w=x := by
  rw [locked_path_carrier p s hs]
  exact GuardedHistory.recover p s.carrier x
#print axioms locked_path_carrier
#print axioms locked_path_witness
end SignalY.AffineHistoryBridge

namespace SignalY.AffineHistoryBridge
open SignalY.Recovery SignalY.RecursiveAffine SignalY.ThreeLatticeSequence

theorem path_unique_iff {m n : Nat} (p : GuardedHistory.Path m n) (s : Word m → Prop) :
    (∀ x (a b : Word m), s a → s b →
      GuardedHistory.move p a=x → GuardedHistory.move p b=x → a=b) ↔
    (∀ a b, s a → s b → GuardedHistory.move p a=GuardedHistory.move p b → a=b) := by
  constructor
  · intro h a b ha hb e
    exact h _ a b ha hb e rfl
  · intro h x a b ha hb ea eb
    exact h a b ha hb (ea.trans eb.symm)

theorem locked_path_unique_witness {A B : Type} {root : Tracework.Rel A B} {m n : Nat}
    (p : GuardedHistory.Path m n) (s : LockedState A B root m) (hs : Closed s.carrier)
    (hi : ∀ a b, s.carrier a → s.carrier b → GuardedHistory.move p a=GuardedHistory.move p b → a=b)
    (x : Word n) (hx : (GuardedHistory.lockedMove p s).carrier x) :
    ∃ w, (s.carrier w ∧ GuardedHistory.move p w=x) ∧
      ∀ v, s.carrier v → GuardedHistory.move p v=x → v=w := by
  obtain ⟨w,hw,ew⟩ := (locked_path_witness p s hs x).mp hx
  exact ⟨w,⟨hw,ew⟩,fun v hv ev => hi v w hv hw (ev.trans ew.symm)⟩
#print axioms path_unique_iff
#print axioms locked_path_unique_witness
end SignalY.AffineHistoryBridge

namespace SignalY.AffineHistoryBridge
open SignalY.Recovery SignalY.RecursiveAffine SignalY.ThreeLatticeSequence

-- A retained observation separates precisely the witnesses merged by a path.
theorem retained_exact_iff {m n : Nat} {T : Type}
    (p : GuardedHistory.Path m n) (s : Word m → Prop) (retain : Word m → T) :
    (∀ a b, s a → s b →
      (GuardedHistory.move p a,retain a)=(GuardedHistory.move p b,retain b) → a=b) ↔
    (∀ a b, s a → s b → GuardedHistory.move p a=GuardedHistory.move p b →
      retain a=retain b → a=b) := by
  constructor
  · intro h a b ha hb hp hr
    exact h a b ha hb (Prod.ext hp hr)
  · intro h a b ha hb e
    exact h a b ha hb (congrArg Prod.fst e) (congrArg Prod.snd e)

theorem retained_witness_unique {m n : Nat} {T : Type}
    (p : GuardedHistory.Path m n) (s : Word m → Prop) (retain : Word m → T)
    (hi : ∀ a b, s a → s b → GuardedHistory.move p a=GuardedHistory.move p b →
      retain a=retain b → a=b)
    (w : Word m) (hw : s w) :
    ∀ v, s v → GuardedHistory.move p v=GuardedHistory.move p w →
      retain v=retain w → v=w := by
  intro v hv hp hr
  exact hi v w hv hw hp hr
#print axioms retained_exact_iff
#print axioms retained_witness_unique
end SignalY.AffineHistoryBridge

namespace SignalY.AffineHistoryBridge
open SignalY.Recovery

theorem path_residue {m n : Nat} (p : GuardedHistory.Path m n) (w : Word m) :
    encode n (GuardedHistory.move p w)=encode m w % 3^n := by
  induction p with
  | nil => exact (Nat.mod_eq_of_lt (bounded _ w)).symm
  | step k prev ih =>
    change encode _ (truncate _ k (GuardedHistory.move prev w)) = _
    rw [connected_parent, ih]
    exact Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 3 (by omega))

theorem path_quotient_recovery {m n : Nat} (p : GuardedHistory.Path m n) (w : Word m) :
    decode m (encode n (GuardedHistory.move p w) + 3^n * (encode m w / 3^n)) = w := by
  rw [path_residue]
  rw [Nat.mod_add_div, recover]

theorem path_quotient_separates {m n : Nat} (p : GuardedHistory.Path m n) (a b : Word m)
    (hp : GuardedHistory.move p a=GuardedHistory.move p b)
    (hq : encode m a / 3^n=encode m b / 3^n) : a=b := by
  rw [← path_quotient_recovery p a, ← path_quotient_recovery p b, hp, hq]
#print axioms path_residue
#print axioms path_quotient_recovery
#print axioms path_quotient_separates
end SignalY.AffineHistoryBridge

namespace SignalY.AffineHistoryBridge
open SignalY.Recovery SignalY.RecursiveAffine SignalY.ThreeLatticeSequence

theorem locked_retained_recovery {A B : Type} {root : Tracework.Rel A B} {m n : Nat}
    (p : GuardedHistory.Path m n) (s : LockedState A B root m) (hs : Closed s.carrier)
    (x : Word n) (q : Nat)
    (h : ∃ w, s.carrier w ∧ GuardedHistory.move p w=x ∧ encode m w / 3^n=q) :
    s.carrier (decode m (encode n x+3^n*q)) ∧
    GuardedHistory.move p (decode m (encode n x+3^n*q))=x ∧
    (GuardedHistory.lockedMove p s).carrier x := by
  obtain ⟨w,hw,hx,hq⟩ := h
  have e := path_quotient_recovery p w
  rw [hx,hq] at e
  rw [e]
  exact ⟨hw,hx,(locked_path_witness p s hs x).mpr ⟨w,hw,hx⟩⟩
#print axioms locked_retained_recovery
end SignalY.AffineHistoryBridge

namespace SignalY.AffineHistoryBridge
open SignalY.Recovery

-- Each retained prefix is recovered from the same final residue and quotient.
theorem retained_prefix_recovery {m n k : Nat}
    (p : GuardedHistory.Path m (k+n)) (w : Word m) :
    GuardedHistory.move p
      (decode m (encode n (GuardedHistory.move (.step k p) w) +
        3^n * (encode m w / 3^n))) = GuardedHistory.move p w := by
  rw [path_quotient_recovery (.step k p) w]

theorem retained_path_replay {m n : Nat} (p : GuardedHistory.Path m n) (w : Word m) :
    ∀ (j : Nat) (prior : GuardedHistory.Path m j),
      GuardedHistory.move prior
        (decode m (encode n (GuardedHistory.move p w) + 3^n*(encode m w/3^n))) =
      GuardedHistory.move prior w := by
  intro j prior
  rw [path_quotient_recovery p w]
#print axioms retained_prefix_recovery
#print axioms retained_path_replay
end SignalY.AffineHistoryBridge

namespace SignalY.AffineHistoryBridge
open SignalY.Recovery
-- Reuse the existing history codec to preserve the ordered projection widths.
def pathWidths {m n : Nat} : GuardedHistory.Path m n → List Nat
  | .nil _ => []
  | .step k prior => pathWidths prior ++ [k]

theorem path_width_balance {m n : Nat} (p : GuardedHistory.Path m n) :
    n + (pathWidths p).sum = m := by
  induction p with
  | nil => simp [pathWidths]
  | step k prior ih =>
    simp [pathWidths, List.sum_append]
    omega
#print axioms path_width_balance
end SignalY.AffineHistoryBridge

namespace SignalY.AffineHistoryBridge
-- Reconstruct the indexed path backwards from its ordered widths.
def pathFromWidths (n : Nat) : (ks : List Nat) → GuardedHistory.Path (n + ks.sum) n
  | [] => .nil n
  | k :: ks => by
    have p := pathFromWidths (k+n) ks
    have e : (k+n) + ks.sum = n + (k::ks).sum := by simp; omega
    exact .step k (e ▸ p)

theorem pathWidths_cast {a b n : Nat} (e : a=b) (p : GuardedHistory.Path a n) :
    pathWidths (e ▸ p : GuardedHistory.Path b n) = pathWidths p := by
  cases e
  rfl

theorem pathFromWidths_order (n : Nat) (ks : List Nat) :
    pathWidths (pathFromWidths n ks) = ks.reverse := by
  induction ks generalizing n with
  | nil => rfl
  | cons k ks ih =>
    simp only [pathFromWidths, pathWidths, pathWidths_cast, ih, List.reverse_cons]
#print axioms pathFromWidths_order
end SignalY.AffineHistoryBridge

namespace SignalY.AffineHistoryBridge
theorem path_roundtrip_widths {m n : Nat} (p : GuardedHistory.Path m n) :
    pathWidths (pathFromWidths n (pathWidths p).reverse) = pathWidths p := by
  rw [pathFromWidths_order, List.reverse_reverse]

theorem path_roundtrip_move {m n : Nat} (p : GuardedHistory.Path m n)
    (w : SignalY.Recovery.Word m)
    (e : m = n + (pathWidths p).reverse.sum) :
    GuardedHistory.move (pathFromWidths n (pathWidths p).reverse)
      (e ▸ w) = GuardedHistory.move p w := by
  have h : SignalY.Recovery.encode n (GuardedHistory.move (pathFromWidths n (pathWidths p).reverse) (e ▸ w)) =
      SignalY.Recovery.encode n (GuardedHistory.move p w) := by
    rw [path_residue, path_residue]
    have ec : ∀ (a b : Nat) (h : a=b) (v : SignalY.Recovery.Word a),
        SignalY.Recovery.encode b (h ▸ v) = SignalY.Recovery.encode a v := by
      intro a b h v
      cases h
      rfl
    rw [ec]
  have hd := congrArg (SignalY.Recovery.decode n) h
  simpa only [SignalY.Recovery.recover] using hd
#print axioms path_roundtrip_widths
#print axioms path_roundtrip_move
end SignalY.AffineHistoryBridge
namespace SignalY.AffineHistoryBridge

theorem path_step_transport {a b c n : Nat} (k : Nat)
    (e : a=b) (p : GuardedHistory.Path a (k+n))
    (q : GuardedHistory.Path c (k+n)) (ec : a=c) (h : HEq p q) :
    HEq (GuardedHistory.Path.step k (e ▸ p)) (GuardedHistory.Path.step k q) := by
  subst b
  subst c
  rw [eq_of_heq h]

theorem path_structural_roundtrip {m n : Nat} (p : GuardedHistory.Path m n) :
    HEq (pathFromWidths n (pathWidths p).reverse) p := by
  induction p with
  | nil => rfl
  | step k prior ih =>
    rename_i j
    have el : (pathWidths (.step k prior : GuardedHistory.Path _ j)).reverse =
        k :: (pathWidths prior).reverse := by
      simp [pathWidths]
    have hc : (k+j) + (pathWidths prior).reverse.sum = m := by
      rw [List.sum_reverse]
      exact path_width_balance prior
    have hlist : ∀ (xs ys : List Nat), xs = ys →
        HEq (pathFromWidths j xs) (pathFromWidths j ys) := by
      intro xs ys h
      subst ys
      rfl
    apply HEq.trans (hlist _ _ el)
    exact path_step_transport k _ _ prior hc ih
#print axioms path_structural_roundtrip
end SignalY.AffineHistoryBridge

namespace SignalY.AffineHistoryBridge
open SignalY.AtomicHistory

theorem packed_path_roundtrip {m n : Nat} (p : GuardedHistory.Path m n) :
    HEq (pathFromWidths n (recoverHistory (packHistory (pathWidths p))).reverse) p := by
  rw [history_recovery]
  exact path_structural_roundtrip p

theorem packed_path_faithful {m n : Nat} (p q : GuardedHistory.Path m n)
    (h : packHistory (pathWidths p) = packHistory (pathWidths q)) : p=q := by
  have hw := history_faithful _ _ h
  have hp := path_structural_roundtrip p
  have hq := path_structural_roundtrip q
  have he : HEq (pathFromWidths n (pathWidths p).reverse)
      (pathFromWidths n (pathWidths q).reverse) := by
    have aux : ∀ xs ys : List Nat, xs=ys →
        HEq (pathFromWidths n xs.reverse) (pathFromWidths n ys.reverse) := by
      intro xs ys e
      subst ys
      rfl
    exact aux _ _ hw
  exact eq_of_heq (hp.symm.trans (he.trans hq))
#print axioms packed_path_roundtrip
#print axioms packed_path_faithful
end SignalY.AffineHistoryBridge

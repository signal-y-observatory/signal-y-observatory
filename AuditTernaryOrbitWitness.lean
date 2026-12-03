import AuditTernaryOrbitRecovery
namespace SignalY.Audit.TernaryRule
open Tracework.RecursiveGrowth
def orbitHistory {n : Nat} (p : Rule n) (a : Space n) (m l : Nat) : List (Space n) :=
  List.ofFn (fun i : Fin (m+l) => iterateEval p i.val a)
theorem history_count {n : Nat} (p : Rule n) (a : Space n) (m l : Nat)
    (h : canonicalSignature p a m l) :
    (orbitHistory p a m l).Nodup ∧ (orbitHistory p a m l).length=m+l ∧ m+l≤3^n := by
  have hd : (orbitHistory p a m l).Nodup := ofFn_distinct _ (orbit_history_distinct p a m l h)
  have hl : (orbitHistory p a m l).length=m+l := List.length_ofFn
  have hs : orbitHistory p a m l ⊆ ambientList n := fun x _ => ambient_exact n x
  have hb := List.Nodup.length_le_of_subset hd hs
  have ha : (ambientList n).length=3^n := List.length_ofFn
  rw [hl,ha] at hb
  exact ⟨hd,hl,hb⟩
structure OrbitWitness (n : Nat) where
  rule : Rule n
  origin : Space n
  transient : Nat
  period : Nat
  canonical : canonicalSignature rule origin transient period
def retainedHistory {n : Nat} (w : OrbitWitness n) : List (Space n) :=
  orbitHistory w.rule w.origin w.transient w.period
def recoverState {n : Nat} (w : OrbitWitness n) (k : Nat) : Space n :=
  iterateEval w.rule (orbitIndex w.transient w.period k) w.origin
theorem retained_recover {n : Nat} (w : OrbitWitness n) (k : Nat) :
    recoverState w k = iterateEval w.rule k w.origin :=
  (orbit_recover w.rule w.origin w.transient w.period w.canonical k).symm
theorem retained_origin {n : Nat} (w : OrbitWitness n) :
    recoverState w 0=w.origin := retained_recover w 0
theorem witness_identity {n : Nat} (w z : OrbitWitness n)
    (hr : w.rule=z.rule) (ha : w.origin=z.origin) : w=z := by
  cases w with
  | mk p a m l h =>
    cases z with
    | mk q b m' l' h' =>
      change p=q at hr
      change a=b at ha
      subst q
      subst b
      obtain ⟨hm,hl⟩ := canonical_unique p a m l m' l' h h'
      subst m'
      subst l'
      rfl
#print axioms history_count
#print axioms retained_recover
#print axioms witness_identity
end SignalY.Audit.TernaryRule
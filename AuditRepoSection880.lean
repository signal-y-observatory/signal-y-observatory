import SignalY.AffineLockedLattice
namespace SignalY.ExtensionIntervalAudit

-- Existing exact-subset meet under residue observation.
theorem predecessor {G H : Type} (pi : G → H) (J1 J2 : H → Prop) :
    Growth.meet (fun x => J1 (pi x)) (fun x => J2 (pi x)) =
      (fun x => Growth.meet J1 J2 (pi x)) := rfl

-- Recover the second summand backwards from the first lift.
theorem extension {G H : Type} (pi : G → H)
    (add : G → G → G) (sub : G → G → G)
    (plus : H → H → H) (minus : H → H → H)
    (lift : H → G) (hl : ∀ a, pi (lift a) = a)
    (ha : ∀ a b, pi (add a b) = plus (pi a) (pi b))
    (hs : ∀ a b, pi (sub a b) = minus (pi a) (pi b))
    (back : ∀ a x, add a (sub x a) = x)
    (cancel : ∀ a b, minus (plus a b) a = b)
    (J1 J2 : H → Prop) (x : G) :
    (∃ a b, J1 (pi a) ∧ J2 (pi b) ∧ add a b = x) ↔
    (∃ u v, J1 u ∧ J2 v ∧ plus u v = pi x) := by
  constructor
  · rintro ⟨a,b,h1,h2,e⟩
    exact ⟨pi a, pi b, h1,h2,(ha a b).symm.trans (congrArg pi e)⟩
  · rintro ⟨u,v,h1,h2,e⟩
    refine ⟨lift u, sub x (lift u), ?_, ?_, back _ _⟩
    · rw [hl]; exact h1
    · rw [hs,hl,← e,cancel]; exact h2

open SignalY.ThreeLatticeSequence in
theorem locked_predecessor {A B G H : Type} {root : Tracework.Rel A B}
    {n k : Nat} (s : LockedState A B root (k+n))
    (pi : G → H) (J1 J2 : H → Prop) :
    (advance s).relation = root ∧
    Growth.meet (fun x => J1 (pi x)) (fun x => J2 (pi x)) =
      (fun x => Growth.meet J1 J2 (pi x)) :=
  ⟨advance_locked s, predecessor pi J1 J2⟩

#print axioms predecessor
#print axioms extension
#print axioms locked_predecessor
end SignalY.ExtensionIntervalAudit

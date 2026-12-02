import SignalY.AffineIndexedWitness
import SignalY.GuardedWitness

open SignalY.Recovery SignalY.RecursiveAffine SignalY.AffineProjection
open SignalY.ThreeLatticeSequence

namespace SignalY.AffineTwoStepWitness

def parent (n k j : Nat) (w : Word (j+(k+n))) : Word n :=
  truncate n k (truncate (k+n) j w)

noncomputable def members {A B : Type} {root : Tracework.Rel A B}
    {n k j : Nat} (s : LockedState A B root (j+(k+n)))
    (p : Word n) : List (Word (j+(k+n))) := by
  classical
  exact ((List.range (3^(j+(k+n)))).map (decode (j+(k+n)))).filter
    (fun w => s.carrier w ∧ parent n k j w = p)

theorem mem_members_iff {A B : Type} {root : Tracework.Rel A B}
    {n k j : Nat} (s : LockedState A B root (j+(k+n)))
    (p : Word n) (w : Word (j+(k+n))) :
    w ∈ members s p ↔ s.carrier w ∧ parent n k j w = p := by
  classical
  simp only [members, List.mem_filter, decide_eq_true_eq]
  constructor
  · intro h; exact h.2
  · intro h
    constructor
    · apply List.mem_map.mpr
      exact ⟨encode (j+(k+n)) w,
        List.mem_range.mpr (bounded (j+(k+n)) w), recover (j+(k+n)) w⟩
    · exact h

theorem final_membership_iff {A B : Type} {root : Tracework.Rel A B}
    {n k j : Nat} (s : LockedState A B root (j+(k+n)))
    (hs : Closed s.carrier) (p : Word n) :
    (advance (n:=n) (k:=k) (advance (n:=k+n) (k:=j) s)).carrier p ↔
      ∃ w, s.carrier w ∧ parent n k j w = p := by
  have hc : Closed (Image n k (Image (k+n) j s.carrier)) :=
    image_closed n k _ (image_closed (k+n) j s.carrier hs)
  have hc2 := SignalY.AffineLockedContinuity.locked_exact_affine_two_step s p
  rw [hc2.2.2]
  have he : Hull (Image n k (Image (k+n) j s.carrier)) p ↔
      Image n k (Image (k+n) j s.carrier) p := by
    constructor
    · exact least _ _ hc (fun _ h => h) p
    · exact extensive _ p
  exact he.trans (GuardedWitness.repeated_recover n k j s.carrier p)

theorem final_exact_fiber {A B : Type} {root : Tracework.Rel A B}
    {n k j : Nat} (s : LockedState A B root (j+(k+n)))
    (hs : Closed s.carrier) (p : Word n) :
    (advance (n:=n) (k:=k) (advance (n:=k+n) (k:=j) s)).carrier p ↔
      ∃ _i : Fin (members s p).length, True := by
  rw [final_membership_iff s hs p]
  constructor
  · rintro ⟨w, hw, hp⟩
    obtain ⟨i, _hi⟩ := List.mem_iff_get.mp
      ((mem_members_iff s p w).mpr ⟨hw, hp⟩)
    exact ⟨i, trivial⟩
  · rintro ⟨i, _⟩
    exact ⟨(members s p)[i], (mem_members_iff s p _).mp (List.get_mem _ i)⟩

theorem indexed_complete {A B : Type} {root : Tracework.Rel A B}
    {n k j : Nat} (s : LockedState A B root (j+(k+n)))
    (p : Word n) (w : Word (j+(k+n)))
    (hw : s.carrier w) (hp : parent n k j w = p) :
    ∃ i : Fin (members s p).length, (members s p)[i] = w := by
  exact List.mem_iff_get.mp ((mem_members_iff s p w).mpr ⟨hw, hp⟩)

theorem indexed_sound {A B : Type} {root : Tracework.Rel A B}
    {n k j : Nat} (s : LockedState A B root (j+(k+n)))
    (p : Word n) (i : Fin (members s p).length) :
    s.carrier ((members s p)[i]) ∧
    parent n k j ((members s p)[i]) = p := by
  exact (mem_members_iff s p _).mp (List.get_mem _ i)

theorem indexed_replay {A B : Type} {root : Tracework.Rel A B}
    {n k j : Nat} (s : LockedState A B root (j+(k+n)))
    (p : Word n) (i : Fin (members s p).length) :
    decode (j+(k+n)) (encode (j+(k+n)) ((members s p)[i])) = (members s p)[i] := by
  exact recover (j+(k+n)) _


theorem final_locked_and_indexed {A B : Type} {root : Tracework.Rel A B}
    {n k j : Nat} (s : LockedState A B root (j+(k+n)))
    (hs : Closed s.carrier) (p : Word n) :
    (advance (n:=n) (k:=k) (advance (n:=k+n) (k:=j) s)).relation = root ∧
    ((advance (n:=n) (k:=k) (advance (n:=k+n) (k:=j) s)).carrier p ↔
      ∃ _i : Fin (members s p).length, True) := by
  exact ⟨(SignalY.AffineLockedContinuity.locked_exact_affine_two_step s p).1,
    final_exact_fiber s hs p⟩

#print axioms final_locked_and_indexed
#print axioms final_membership_iff
#print axioms final_exact_fiber
#print axioms indexed_complete
#print axioms indexed_sound
#print axioms indexed_replay
end SignalY.AffineTwoStepWitness

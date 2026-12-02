import SignalY.NiemeierTetraContract
open SignalY.Recovery SignalY.ThreeLatticeSequence SignalY.AffineEuclideanRecovery
namespace SignalY.GlueAB
theorem packed_tetra (c : Fin 4 → Fin 6 → Int) (a b : Fin 3) (i : Fin 4) :
    (packedWitness c a b)[24+i.val]? = some ((tetra a b i).val : Int) := by
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases hi with rfl | rfl | rfl | rfl <;> rfl
theorem packed_locked_all {m n : Nat} (c : Fin 4 → Fin 6 → Int) (a b : Fin 3)
    (p : GuardedHistory.Path m n)
    (s : LockedState Nat Int (coefficientRoot (packedWitness c a b)) m) :
    (∀ i : Fin 4, ∀ j : Fin 6, (GuardedHistory.lockedMove p s).relation (6*i.val+j.val) (c i j)) ∧
    (∀ i : Fin 4, (GuardedHistory.lockedMove p s).relation (24+i.val) ((tetra a b i).val : Int)) := by
  rw [GuardedHistory.locked_history p s]
  exact ⟨packed_coefficient c a b, packed_tetra c a b⟩
theorem packed_injective (c d : Fin 4 → Fin 6 → Int) (a b e f : Fin 3)
    (h : packedWitness c a b = packedWitness d e f) : c = d ∧ a = e ∧ b = f := by
  have hc : c = d := by
    funext i j
    have h1 := packed_coefficient c a b i j
    rw [h, packed_coefficient d e f i j] at h1
    exact (Option.some.inj h1).symm
  have h0 := packed_tetra c a b 0
  have h1 := packed_tetra c a b 1
  rw [h, packed_tetra d e f 0] at h0
  rw [h, packed_tetra d e f 1] at h1
  have he : tetra a b 0 = tetra e f 0 := by
    apply Fin.ext
    have hh := Option.some.inj h0
    omega
  have hf : tetra a b 1 = tetra e f 1 := by
    apply Fin.ext
    have hh := Option.some.inj h1
    omega
  exact ⟨hc, tetra_two_positions a b e f 0 1 (by decide) he hf⟩
#print axioms packed_tetra
#print axioms packed_locked_all
#print axioms packed_injective
theorem packed_history_identity {m n u v : Nat}
    (c d : Fin 4 -> Fin 6 -> Int) (a b e f : Fin 3)
    (p : GuardedHistory.Path m n) (q : GuardedHistory.Path u v)
    (s : LockedState Nat Int (coefficientRoot (packedWitness c a b)) m)
    (t : LockedState Nat Int (coefficientRoot (packedWitness d e f)) u)
    (h : (GuardedHistory.lockedMove p s).relation = (GuardedHistory.lockedMove q t).relation) :
    c = d ∧ a = e ∧ b = f := by
  rw [GuardedHistory.locked_history p s, GuardedHistory.locked_history q t] at h
  apply packed_injective c d a b e f
  apply List.ext_getElem?
  intro i
  cases hx : (packedWitness c a b)[i]? with
  | none =>
    cases hy : (packedWitness d e f)[i]? with
    | none => rfl
    | some z =>
      have hz : coefficientRoot (packedWitness d e f) i z := hy
      rw [← h] at hz
      change (packedWitness c a b)[i]? = some z at hz
      rw [hx] at hz
      contradiction
  | some z =>
    have hz : coefficientRoot (packedWitness c a b) i z := hx
    rw [h] at hz
    exact hz.symm
#print axioms packed_history_identity
end SignalY.GlueAB

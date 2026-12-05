import SignalY.NiemeierInverse
import SignalY.NiemeierPivotRecovery
import SignalY.AffineLockBundle
import SignalY.GuardedHistory
open SignalY.Recovery SignalY.ThreeLatticeSequence
namespace SignalY.NiemeierGlue

-- Coefficient coordinates are scaled by 3.
-- The two replaced unit rows have pivots (1,0) and (0,1).
-- Therefore each scaled glue vector has unique pivot coefficients.
theorem pivot_recovery (a b : Int) :
    entry [glueRow a b] 0 0 = a /\ entry [glueRow a b] 0 6 = b := by
  simp [entry, glueRow, q]

-- Every remaining original coordinate is represented by a retained unit.
-- The missing two units are recovered by subtracting their glue tails.
def rowCombination (c : List Int) : List Int :=
  (List.range 24).map fun j =>
    (List.range 24).foldl (fun s i => s + (c[i]?.getD 0) * entry rows i j) 0

def unitRecovery (i : Nat) : List Int :=
  if i = 0 then (List.range 24).map fun j =>
    if j = 0 then 3 else if j = 6 then 0 else -(entry rows 0 j)
  else if i = 6 then (List.range 24).map fun j =>
    if j = 6 then 3 else if j = 0 then 0 else -(entry rows 6 j)
  else (List.range 24).map fun j => if i = j then 1 else 0

namespace KernelUnit

private abbrev Pivot (i : Nat) : Prop := i = 0 ∨ i = 6

private theorem checked_entry (i j : Nat) (hi : i < 24) (hj : j < 24) :
    (if i = j then entry rows i j == (if Pivot i then 1 else 3)
      else if Pivot i then (if Pivot j then entry rows i j == 0 else true)
      else entry rows i j == 0) = true := by
  have h := List.all_eq_true.mp
    (List.all_eq_true.mp pivotCheck_true i (List.mem_range.mpr hi))
    j (List.mem_range.mpr hj)
  simpa only [Pivot, Bool.or_eq_true, decide_eq_true_eq] using h

private theorem kept_entry (i j : Nat) (hi : i < 24) (hj : j < 24) (hp : ¬ Pivot i) :
    entry rows i j = if i = j then 3 else 0 := by
  have h := checked_entry i j hi hj
  by_cases e : i = j
  · subst j
    simpa [hp] using h
  · simpa [e, hp] using h

private theorem pivot_entry (i j : Nat) (hi : i < 24) (hj : j < 24)
    (hpi : Pivot i) (hpj : Pivot j) :
    entry rows i j = if i = j then 1 else 0 := by
  have h := checked_entry i j hi hj
  by_cases e : i = j <;> simpa [e, hpi, hpj] using h

private theorem recovery_coeff (i k : Nat) (hk : k < 24) :
    (unitRecovery i)[k]?.getD 0 =
      if k = i then (if Pivot i then 3 else 1)
      else if Pivot i ∧ ¬ Pivot k then -(entry rows i k) else 0 := by
  by_cases h : i = 0
  · subst i
    by_cases h0 : k = 0 <;> by_cases h6 : k = 6 <;>
      simp [unitRecovery, List.getElem?_range hk, h0, h6, Pivot]
  · by_cases h6 : i = 6
    · subst i
      by_cases hk0 : k = 0 <;> by_cases hk6 : k = 6 <;>
        simp [unitRecovery, List.getElem?_range hk, hk0, hk6, Pivot]
    · by_cases hki : k = i
      · subst k
        simp [unitRecovery, List.getElem?_range hk, h, h6, Pivot]
      · simp [unitRecovery, List.getElem?_range hk, h, h6, Pivot, hki, Ne.symm hki]

private def primary (i j : Nat) : Int :=
  if Pivot i then 3 * entry rows i j else entry rows i j

private def correction (i j : Nat) : Int :=
  if Pivot i ∧ ¬ Pivot j then -(3 * entry rows i j) else 0

private def delta (key position : Nat) (a : Int) : Int := if position = key then a else 0

private theorem contribution (i j k : Nat) (hj : j < 24) (hk : k < 24) :
    (unitRecovery i)[k]?.getD 0 * entry rows k j =
      delta i k (primary i j) + delta j k (correction i j) := by
  rw [recovery_coeff _ _ hk]
  by_cases hki : k = i
  · subst k
    by_cases hp : Pivot i
    · by_cases hij : i = j
      · subst j
        simp [delta, primary, correction, hp]
      · simp [delta, primary, hp, hij]
    · simp [delta, primary, correction, hp]
  · by_cases hp : Pivot i
    · by_cases hkj : k = j
      · subst j
        by_cases hpk : Pivot k
        · simp [delta, correction, hki, hpk]
        · simp [delta, correction, hki, hp, hpk, kept_entry k k hk hk hpk, Int.mul_comm, Int.mul_neg]
      · by_cases hpk : Pivot k
        · simp [delta, hki, hkj, hpk]
        · simp [delta, hki, hkj, kept_entry k j hk hj hpk]
    · simp [delta, correction, hp, hki]

private theorem fold_deltas (l : List Nat) (i j : Nat) (a b acc : Int) :
    l.foldl (fun s k => s + (delta i k a + delta j k b)) acc =
      acc + (l.count i : Int)*a + (l.count j : Int)*b := by
  induction l generalizing acc with
  | nil => simp
  | cons k l ih =>
    rw [List.foldl_cons, ih]
    by_cases hki : k = i <;> by_cases hkj : k = j <;> by_cases hij : i = j <;>
      simp [delta, hki, hkj, hij, List.count_cons, Int.add_mul, Int.add_comm, Int.add_left_comm, Int.add_assoc] at * <;> split <;> simp_all

private theorem sum_amplitudes (i j : Nat) (hi : i < 24) (hj : j < 24) :
    primary i j + correction i j = if i = j then 3 else 0 := by
  by_cases hp : Pivot i
  · by_cases hpj : Pivot j
    · have he := pivot_entry i j hi hj hp hpj
      unfold primary correction
      rw [ite_eq_left hp, ite_eq_right (fun h => h.2 hpj), he]
      split <;> simp
    · have hn : i ≠ j := fun h => hpj (h ▸ hp)
      simp only [primary, correction, ite_eq_left hp, ite_eq_left (And.intro hp hpj), ite_eq_right hn]
      omega
  · simp [primary, correction, hp, kept_entry i j hi hj hp]

private theorem fold_equal_on (l : List Nat) (f g : Int → Nat → Int) (a : Int)
    (h : ∀ k ∈ l, ∀ z, f z k = g z k) : l.foldl f a = l.foldl g a := by
  induction l generalizing a with
  | nil => rfl
  | cons k l ih =>
    simp only [List.foldl_cons]
    rw [h k (by simp) a]
    exact ih _ (fun j hj => h j (by simp [hj]))

theorem recovery_from_pivots (i : Fin 24) :
    rowCombination (unitRecovery i.val) = unit i.val := by
  unfold rowCombination unit
  apply List.map_congr_left
  intro j hj
  have hj' := List.mem_range.mp hj
  have hiMem : i.val ∈ List.range 24 := List.mem_range.mpr i.isLt
  have hcounts := List.nodup_iff_count_of_mem.mp (List.nodup_range (n := 24))
  have he : (List.range 24).foldl
      (fun s k => s + (unitRecovery i.val)[k]?.getD 0 * entry rows k j) 0 =
      (List.range 24).foldl
        (fun s k => s + (delta i.val k (primary i.val j) + delta j k (correction i.val j))) 0 := by
    apply fold_equal_on
    intro k hk acc
    exact congrArg (fun w : Int => acc + w) (contribution i.val j k hj' (List.mem_range.mp hk))
  rw [he, fold_deltas, hcounts _ hiMem, hcounts _ hj]
  simpa only [Int.natCast_one, Int.one_mul, Int.zero_add] using
    sum_amplitudes i.val j i.isLt hj'

#print axioms recovery_from_pivots

end KernelUnit

theorem original_units_span : forall i : Fin 24,
    rowCombination (unitRecovery i.val) = unit i.val :=
  KernelUnit.recovery_from_pivots

theorem glue_affine_history {A B : Type} {root : Tracework.Rel A B} {m n : Nat}
    (path : GuardedHistory.Path m n) (s : LockedState A B root m) :
    (GuardedHistory.lockedMove path s).relation = root /\
    (forall x, GuardedHistory.exactMove path s.carrier x <->
      Exists (fun w => s.carrier w /\ GuardedHistory.move path w = x)) :=
  And.intro (GuardedHistory.locked_history path s) (GuardedHistory.recover path s.carrier)

#print axioms pivot_recovery
#print axioms original_units_span
#print axioms glue_affine_history
end SignalY.NiemeierGlue

import AuditTernaryExtension
namespace SignalY.Audit.TernaryRule
open SignalY.Recovery Tracework.RecursiveGrowth
def indexedSpace (n : Nat) (i : Fin (3^n)) : Space n := coords n (decode n i.val)
def spaceIndex (n : Nat) (x : Space n) : Fin (3^n) := ⟨encode n (word n x), bounded n _⟩
theorem indexed_roundtrip (n : Nat) (x : Space n) : indexedSpace n (spaceIndex n x) = x := by
  unfold indexedSpace spaceIndex
  rw [recover, coords_word]
theorem space_roundtrip (n : Nat) (i : Fin (3^n)) : spaceIndex n (indexedSpace n i) = i := by
  apply Fin.ext
  change encode n (word n (coords n (decode n i.val))) = i.val
  rw [word_coords, reconstruct n _ i.isLt]
theorem ofFn_distinct {a : Type} {m : Nat} (f : Fin m → a) (h : Function.Injective f) :
    (List.ofFn f).Nodup := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ]
    apply List.nodup_cons.mpr
    constructor
    · intro e
      obtain ⟨i,hi⟩ := List.mem_ofFn.mp e
      exact Fin.succ_ne_zero i (h hi)
    · exact ih _ (fun i j e => Fin.succ_inj.mp (h e))
def spanList {n k : Nat} (v : Fin n → Fin k → Fin 3) : List (Space n) :=
  List.ofFn (fun i => spanMap v (indexedSpace k i))
theorem span_list_exact {n k : Nat} (v : Fin n → Fin k → Fin 3) (w : Space n) :
    w ∈ spanList v ↔ ∃ x : Space k, spanMap v x = w := by
  unfold spanList
  rw [List.mem_ofFn]
  constructor
  · rintro ⟨i,e⟩
    exact ⟨indexedSpace k i,e⟩
  · rintro ⟨x,e⟩
    exact ⟨spaceIndex k x, by rw [indexed_roundtrip,e]⟩
theorem span_list_count {n k : Nat} (v : Fin n → Fin k → Fin 3) (h : independent v) :
    (spanList v).Nodup ∧ (spanList v).length = 3^k := by
  constructor
  · apply ofFn_distinct
    intro a b e
    have q : indexedSpace k a = indexedSpace k b := h e
    exact (space_roundtrip k a).symm.trans ((congrArg (spaceIndex k) q).trans (space_roundtrip k b))
  · exact List.length_ofFn
#print axioms span_list_exact
#print axioms span_list_count
end SignalY.Audit.TernaryRule
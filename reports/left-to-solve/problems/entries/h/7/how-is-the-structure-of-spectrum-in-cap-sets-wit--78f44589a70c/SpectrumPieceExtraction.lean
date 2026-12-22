import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Group.Units.Equiv

/-! Finite extraction from a supplied cover in Bateman–Katz, Theorem 7.1.
A center takes only the points not already assigned to an earlier center.
The covered mass and the existence of the common small-span cover are inputs. -/

namespace SpectrumPieceExtraction

open Finset

variable {I X : Type*} [DecidableEq I] [DecidableEq X]

structure Extraction (cover : I → Finset X) (m : ℕ) (C : Finset I) (D : Finset X) where
  labels : Finset I
  rest : Finset X
  piece : I → Finset X
  labels_subset : labels ⊆ C
  rest_subset : rest ⊆ D
  piece_subset : ∀ i ∈ labels, piece i ⊆ D ∩ cover i
  large : ∀ i ∈ labels, m ≤ (piece i).card
  disjoint_pieces : ∀ i ∈ labels, ∀ j ∈ labels, i ≠ j → Disjoint (piece i) (piece j)
  disjoint_rest : ∀ i ∈ labels, Disjoint rest (piece i)
  partition : rest ∪ labels.biUnion piece = D
  small_rest : ∀ i ∈ C, (rest ∩ cover i).card < m

theorem extract_nonempty (cover : I → Finset X) {m : ℕ} (hm : 0 < m)
    (C : Finset I) (D : Finset X) : Nonempty (Extraction cover m C D) := by
  classical
  induction C using Finset.induction_on generalizing D with
  | empty => exact ⟨⟨∅, D, fun _ => ∅, by simp, Subset.rfl, by simp,
      by simp, by simp, by simp, by simp, by simp⟩⟩
  | @insert a C ha ih =>
    by_cases big : m ≤ (D ∩ cover a).card
    · obtain ⟨E⟩ := ih (D \ cover a)
      let P := D ∩ cover a
      let Q : I → Finset X := fun i => if i = a then P else E.piece i
      have old (i : I) (hi : i ∈ E.labels) : i ≠ a := by
        intro h
        subst i
        exact ha (E.labels_subset hi)
      have sub (i : I) (hi : i ∈ E.labels) : E.piece i ⊆ D \ cover a :=
        fun _ hx => (mem_inter.mp (E.piece_subset i hi hx)).1
      have avoid {S : Finset X} (hS : S ⊆ D \ cover a) : Disjoint S P := by
        rw [Finset.disjoint_left]
        intro x hx hp
        exact (mem_sdiff.mp (hS hx)).2 (mem_inter.mp hp).2
      refine ⟨⟨insert a E.labels, E.rest, Q, ?_, E.rest_subset.trans sdiff_subset,
        ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
      · exact insert_subset_insert a E.labels_subset
      · intro i hi
        rcases mem_insert.mp hi with rfl | hi
        · simp [Q, P]
        · simpa [Q, old i hi] using
            (E.piece_subset i hi).trans (inter_subset_inter sdiff_subset Subset.rfl)
      · intro i hi
        rcases mem_insert.mp hi with rfl | hi
        · simpa [Q, P] using big
        · simpa [Q, old i hi] using E.large i hi
      · intro i hi j hj hij
        rcases mem_insert.mp hi with rfl | hi <;> rcases mem_insert.mp hj with rfl | hj
        · exact (hij rfl).elim
        · simpa [Q, old j hj] using (avoid (sub j hj)).symm
        · simpa [Q, old i hi] using avoid (sub i hi)
        · simpa [Q, old i hi, old j hj] using E.disjoint_pieces i hi j hj hij
      · intro i hi
        rcases mem_insert.mp hi with rfl | hi
        · simpa [Q] using avoid E.rest_subset
        · simpa [Q, old i hi] using E.disjoint_rest i hi
      · have hQ : E.labels.biUnion Q = E.labels.biUnion E.piece := by
          ext x
          simp only [mem_biUnion]
          constructor <;> rintro ⟨i, hi, hx⟩ <;> exact ⟨i, hi, by simpa [Q, old i hi] using hx⟩
        rw [Finset.biUnion_insert, hQ]
        simp only [Q, if_pos rfl]
        rw [union_left_comm, E.partition]
        ext x
        simp only [P, mem_union, mem_inter, mem_sdiff]
        tauto
      · intro i hi
        rcases mem_insert.mp hi with rfl | hi
        · have hz : E.rest ∩ cover i = ∅ := by
            apply eq_empty_iff_forall_notMem.mpr
            intro x hx
            exact (mem_sdiff.mp (E.rest_subset (mem_inter.mp hx).1)).2 (mem_inter.mp hx).2
          simpa [hz] using hm
        · exact E.small_rest i hi
    · obtain ⟨E⟩ := ih D
      refine ⟨⟨E.labels, E.rest, E.piece, E.labels_subset.trans (subset_insert _ _),
        E.rest_subset, E.piece_subset, E.large, E.disjoint_pieces, E.disjoint_rest, E.partition, ?_⟩⟩
      intro i hi
      rcases mem_insert.mp hi with rfl | hi
      · exact lt_of_le_of_lt (card_le_card (inter_subset_inter E.rest_subset Subset.rfl))
          (Nat.lt_of_not_ge big)
      · exact E.small_rest i hi

omit [DecidableEq I] in
theorem Extraction.budget {cover : I → Finset X} {m k : ℕ} {C : Finset I}
    {D : Finset X} (E : Extraction cover m C D) (hcover : D ⊆ C.biUnion cover)
    (hk : ∀ i ∈ C, (cover i).card ≤ k) :
    D.card ≤ C.card * (m - 1) + E.labels.card * k := by
  have hr : E.rest ⊆ C.biUnion (fun i => E.rest ∩ cover i) := by
    intro x hx
    obtain ⟨i, hi, hxi⟩ := mem_biUnion.mp (hcover (E.rest_subset hx))
    exact mem_biUnion.mpr ⟨i, hi, mem_inter.mpr ⟨hx, hxi⟩⟩
  have hrc : E.rest.card ≤ C.card * (m - 1) :=
    (card_le_card hr).trans (card_biUnion_le_card_mul _ _ _ fun i hi => by
      have := E.small_rest i hi
      omega)
  have hpc : (E.labels.biUnion E.piece).card ≤ E.labels.card * k :=
    card_biUnion_le_card_mul _ _ _ fun i hi =>
      (card_le_card ((E.piece_subset i hi).trans inter_subset_right)).trans (hk i (E.labels_subset hi))
  calc
    D.card = (E.rest ∪ E.labels.biUnion E.piece).card := congrArg Finset.card E.partition.symm
    _ ≤ E.rest.card + (E.labels.biUnion E.piece).card := card_union_le _ _
    _ ≤ _ := Nat.add_le_add hrc hpc

section Translates

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

def shift (a : G) (S : Finset G) : Finset G := S.map (Equiv.addLeft a).toEmbedding

omit [DecidableEq G] in
@[simp] theorem card_shift (a : G) (S : Finset G) : (shift a S).card = S.card :=
  by simp [shift]

omit [DecidableEq G] in
theorem mem_shift {a x : G} {S : Finset G} : x ∈ shift a S ↔ x - a ∈ S := by
  rw [shift, Finset.mem_map]
  change (∃ y ∈ S, a + y = x) ↔ x - a ∈ S
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa [add_comm a y] using hy
  · intro hx
    exact ⟨x - a, hx, by rw [add_comm, sub_add_cancel]⟩

omit [DecidableEq G] in
theorem shift_back (a : G) (S : Finset G) : shift a (shift (-a) S) = S := by
  ext x
  simp [mem_shift, sub_eq_add_neg, add_assoc]

/-- Partition the covered subset, keeping actual centers and their exact offsets. -/
theorem extract_translates (C K D Δ : Finset G) {H : Set G} {m : ℕ} (hm : 0 < m)
    (hD : D ⊆ Δ) (hK : ∀ x ∈ K, x ∈ H)
    (hc : D ⊆ C.biUnion (fun a => shift a K)) :
    ∃ L ⊆ C, ∃ O : G → Finset G, ∃ R : Finset G,
      (∀ a ∈ L, m ≤ (O a).card ∧ (∀ o ∈ O a, o ∈ H) ∧ shift a (O a) ⊆ Δ) ∧
      (∀ a ∈ L, ∀ b ∈ L, a ≠ b → Disjoint (shift a (O a)) (shift b (O b))) ∧
      (∀ a ∈ L, Disjoint R (shift a (O a))) ∧
      R ∪ L.biUnion (fun a => shift a (O a)) = D ∧
      D.card ≤ C.card * (m - 1) + L.card * K.card := by
  obtain ⟨E⟩ := extract_nonempty (fun a => shift a K) hm C D
  let O := fun a => shift (-a) (E.piece a)
  have recover (a : G) : shift a (O a) = E.piece a := shift_back a _
  refine ⟨E.labels, E.labels_subset, O, E.rest, ?_, ?_, ?_, ?_, E.budget hc (by simp)⟩
  · intro a ha
    refine ⟨by simpa [O] using E.large a ha, ?_, ?_⟩
    · intro o ho
      have hp : a + o ∈ E.piece a := by
        rw [← recover a, mem_shift]
        simpa [O, mem_shift, sub_eq_add_neg, add_comm] using ho
      have hk := (mem_inter.mp (E.piece_subset a ha hp)).2
      rw [mem_shift] at hk
      exact hK o (by simpa [add_comm a o] using hk)
    · rw [recover]
      exact (E.piece_subset a ha).trans (inter_subset_left.trans hD)
  · simpa only [recover] using E.disjoint_pieces
  · simpa only [recover] using E.disjoint_rest
  · simpa only [recover] using E.partition

end Translates

#print axioms extract_translates

end SpectrumPieceExtraction

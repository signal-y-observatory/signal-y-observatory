import AffinePartitionParallel

/-! Exact two-cell merge gate for binary affine flats. All moves use the
original anchors and actual members rather than the size of the union alone. -/
namespace SignalY.AffinePartition
open Finset
open SignalY.AffineCover
noncomputable section

/-- Membership after a displacement remains in the second cell. If it
entered the first cell, reversing the very same displacement would put
the second anchor in the first cell, contradicting disjointness. -/
theorem merged_displacement_stays {n : ℕ} (S T : Finset (V n))
    (hS : displacementClosed S) (hU : displacementClosed (S ∪ T))
    (hD : Disjoint S T) {a b y : V n}
    (ha : a ∈ S) (hb : b ∈ S) (hy : y ∈ T) :
    a-b+y ∈ T := by
  classical
  have hm := hU a (mem_union_left _ ha) b (mem_union_left _ hb)
    y (mem_union_right _ hy)
  rcases mem_union.mp hm with hz | hz
  · have hback := hS b hb a ha (a-b+y) hz
    have he : b-a+(a-b+y)=y := by abel
    rw [he] at hback
    exact (Finset.disjoint_left.mp hD hback hy).elim
  · exact hz

/-- Actual affine cells supply their displacement closure. -/
theorem actual_cell_closed {n : ℕ} (S : Finset (V n))
    (A : AffineSubspace (ZMod 2) (V n))
    (hS : (S : Set (V n)) = (A : Set (V n))) :
    displacementClosed S := by
  intro a ha b hb c hc
  have haA : a ∈ A := by change a ∈ (A : Set (V n)); rw [← hS]; exact ha
  have hbA : b ∈ A := by change b ∈ (A : Set (V n)); rw [← hS]; exact hb
  have hcA : c ∈ A := by change c ∈ (A : Set (V n)); rw [← hS]; exact hc
  have hm := A.smul_vsub_vadd_mem (1 : ZMod 2) haA hbA hcA
  change (1 : ZMod 2) • (a-b) + c ∈ A at hm
  rw [one_smul] at hm
  change a-b+c ∈ (S : Set (V n))
  rw [hS]
  exact hm

/-- Each direction in the first cell acts on the second cell, with the
original anchor in each cell as its exact witness. -/
theorem merged_direction_le {n : ℕ} (S T : Finset (V n))
    (A B : AffineSubspace (ZMod 2) (V n)) (x y : V n)
    (hS : (S : Set (V n)) = (A : Set (V n)))
    (hT : (T : Set (V n)) = (B : Set (V n)))
    (hx : x ∈ A) (hy : y ∈ B) (hD : Disjoint S T)
    (hU : displacementClosed (S ∪ T)) :
    A.direction ≤ B.direction := by
  intro v hv
  have hvA := AffineSubspace.vadd_mem_of_mem_direction hv hx
  have hxS : x ∈ S := by change x ∈ (S : Set (V n)); rw [hS]; exact hx
  have hyT : y ∈ T := by change y ∈ (T : Set (V n)); rw [hT]; exact hy
  have hvS : v+x ∈ S := by change v+x ∈ (S : Set (V n)); rw [hS]; exact hvA
  have hm := merged_displacement_stays S T (actual_cell_closed S A hS)
    hU hD hvS hxS hyT
  have he : v+x-x+y=v+y := by abel
  rw [he] at hm
  have hzB : v+y ∈ B := by change v+y ∈ (B : Set (V n)); rw [← hT]; exact hm
  have hdir := AffineSubspace.vsub_mem_direction hzB hy
  change v+y-y ∈ B.direction at hdir
  rwa [show v+y-y=v by abel] at hdir

theorem merged_directions_equal {n : ℕ} (S T : Finset (V n))
    (A B : AffineSubspace (ZMod 2) (V n)) (x y : V n)
    (hS : (S : Set (V n)) = (A : Set (V n)))
    (hT : (T : Set (V n)) = (B : Set (V n)))
    (hx : x ∈ A) (hy : y ∈ B) (hD : Disjoint S T)
    (hU : displacementClosed (S ∪ T)) :
    A.direction = B.direction := by
  apply le_antisymm
  · exact merged_direction_le S T A B x y hS hT hx hy hD hU
  · exact merged_direction_le T S B A y x hT hS hy hx hD.symm
      (by rw [union_comm]; exact hU)

/-- Necessary and sufficient: two disjoint binary d-flats form exactly
one (d+1)-flat iff their actual direction subspaces agree. -/
theorem two_cell_merge_iff {n d : ℕ} (S T : Finset (V n))
    (A B : AffineSubspace (ZMod 2) (V n)) (x y : V n)
    (hS : (S : Set (V n)) = (A : Set (V n)))
    (hT : (T : Set (V n)) = (B : Set (V n)))
    (hx : x ∈ A) (hy : y ∈ B) (hD : Disjoint S T)
    (hDim : affineOfDim d S) :
    affineOfDim (d+1) (S ∪ T) ↔ A.direction = B.direction := by
  constructor
  · rintro ⟨_,hcl⟩
    apply merged_directions_equal S T A B x y hS hT hx hy hD
    intro a ha b hb c hc
    rw [binary_displacement]
    exact hcl a b c ha hb hc
  · intro hdir
    have hs := same_direction_shift S T A B x y hS hT hx hy hdir
    rw [hs] at hD ⊢
    exact parallel_pair_doubles S (y-x) hDim hD

/-- Same gate stated directly as membership in the actual affine-flat
inventory, with no surrogate cardinality-only predicate. -/
theorem two_cell_actual_merge_iff {n d : ℕ} (S T : Finset (V n))
    (A B : AffineSubspace (ZMod 2) (V n)) (x y : V n)
    (hS : (S : Set (V n)) = (A : Set (V n)))
    (hT : (T : Set (V n)) = (B : Set (V n)))
    (hx : x ∈ A) (hy : y ∈ B) (hD : Disjoint S T)
    (hd : d+1 ≤ n) (hDim : S ∈ affineFlats n (n-d)) :
    S ∪ T ∈ affineFlats n (n-(d+1)) ↔ A.direction = B.direction := by
  rw [← affine_dim_iff hd]
  exact two_cell_merge_iff S T A B x y hS hT hx hy hD
    ((affine_dim_iff (by omega : d ≤ n) S).mpr hDim)

end
end SignalY.AffinePartition

#print axioms SignalY.AffinePartition.merged_displacement_stays
#print axioms SignalY.AffinePartition.actual_cell_closed
#print axioms SignalY.AffinePartition.merged_direction_le
#print axioms SignalY.AffinePartition.merged_directions_equal
#print axioms SignalY.AffinePartition.two_cell_merge_iff
#print axioms SignalY.AffinePartition.two_cell_actual_merge_iff

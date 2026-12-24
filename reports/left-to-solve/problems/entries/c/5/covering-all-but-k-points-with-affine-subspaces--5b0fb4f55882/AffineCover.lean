import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Data.Nat.Choose.Sum

/-! Pin the exact omitted set before asking for the size of the cover.
The finite family gate works for any family of subsets; the binary affine
specialization carries actual nonempty flats of the specified codimension. -/
namespace SignalY.AffineCover
open Finset
open scoped BigOperators
noncomputable section

variable {X : Type*} [Fintype X] [DecidableEq X]

def omitted (H : Finset (Finset X)) : Finset X := univ \ H.biUnion id

def avoiding (F : Finset (Finset X)) (B : Finset X) : Finset (Finset X) :=
  F.filter fun S => Disjoint S B

theorem omit_iff_avoid (H : Finset (Finset X)) (B : Finset X) :
    B ⊆ omitted H ↔ ∀ S ∈ H, Disjoint S B := by
  constructor
  · intro h S hS
    apply Finset.disjoint_left.mpr
    intro x hxS hxB
    exact (mem_sdiff.mp (h hxB)).2 (mem_biUnion.mpr ⟨S,hS,hxS⟩)
  · intro h x hxB
    refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
    intro hx
    obtain ⟨S,hS,hxS⟩ := mem_biUnion.mp hx
    exact Finset.disjoint_left.mp (h S hS) hxS hxB

theorem exact_avoid_gate (F H : Finset (Finset X)) (B : Finset X) :
    H ⊆ F ∧ B ⊆ omitted H ↔ H ⊆ avoiding F B := by
  constructor
  · rintro ⟨hF,hB⟩ S hS
    exact mem_filter.mpr ⟨hF hS,(omit_iff_avoid H B).mp hB S hS⟩
  · intro h
    exact ⟨fun _ hS => (mem_filter.mp (h hS)).1,
      (omit_iff_avoid H B).mpr fun _ hS => (mem_filter.mp (h hS)).2⟩

theorem omit_antitone {H G : Finset (Finset X)} (h : H ⊆ G) :
    omitted G ⊆ omitted H := by
  intro x hx
  refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
  intro hxH
  obtain ⟨S,hS,hxS⟩ := mem_biUnion.mp hxH
  exact (mem_sdiff.mp hx).2 (mem_biUnion.mpr ⟨S,h hS,hxS⟩)

theorem omitted_contains_pin (F : Finset (Finset X)) (B : Finset X) :
    B ⊆ omitted (avoiding F B) :=
  (exact_avoid_gate F (avoiding F B) B).mpr Subset.rfl |>.2

/-- No covering-family search is needed to decide whether an exact omitted
set is attainable: take the union of all available flats avoiding it. -/
theorem attainable_iff_maximal (F : Finset (Finset X)) (B : Finset X) :
    (∃ H ⊆ F, omitted H = B) ↔ omitted (avoiding F B) = B := by
  constructor
  · rintro ⟨H,hF,hB⟩
    have hH : H ⊆ avoiding F B :=
      (exact_avoid_gate F H B).mp ⟨hF,hB ▸ Subset.rfl⟩
    apply Subset.antisymm _ (omitted_contains_pin F B)
    exact (omit_antitone hH).trans (by rw [hB])
  · intro h
    exact ⟨avoiding F B,filter_subset _ _,h⟩

/-- A point outside the omission must have an actual avoiding-flat witness. -/
theorem pointwise_gate (F : Finset (Finset X)) (B : Finset X) :
    omitted (avoiding F B) = B ↔
      ∀ x, x ∉ B → ∃ S ∈ F, Disjoint S B ∧ x ∈ S := by
  classical
  constructor
  · intro he x hx
    by_contra hn
    apply hx
    rw [← he]
    refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
    rintro hc
    obtain ⟨S,hS,hsx⟩ := mem_biUnion.mp hc
    exact hn ⟨S,(mem_filter.mp hS).1,(mem_filter.mp hS).2,hsx⟩
  · intro h
    apply Subset.antisymm _ (omitted_contains_pin F B)
    intro x hx
    by_contra hn
    obtain ⟨S,hS,hD,hxS⟩ := h x hn
    exact (mem_sdiff.mp hx).2 (mem_biUnion.mpr ⟨S,mem_filter.mpr ⟨hS,hD⟩,hxS⟩)

/-- From any valid cover of B, every larger size through the entire avoiding
family is also feasible, retaining the same exact omitted set. -/
theorem feasible_interval (F H : Finset (Finset X)) (B : Finset X) (m : ℕ)
    (hF : H ⊆ F) (hB : omitted H = B)
    (hm : H.card ≤ m) (hm' : m ≤ (avoiding F B).card) :
    ∃ G ⊆ F, H ⊆ G ∧ G.card = m ∧ omitted G = B := by
  have hH : H ⊆ avoiding F B :=
    (exact_avoid_gate F H B).mp ⟨hF,hB ▸ Subset.rfl⟩
  obtain ⟨G,hHG,hGF,hcard⟩ := exists_subsuperset_card_eq hH hm hm'
  have hG := (exact_avoid_gate F G B).mpr hGF
  refine ⟨G,hG.1,hHG,hcard,Subset.antisymm ?_ hG.2⟩
  rw [← hB]
  exact omit_antitone hHG

omit [Fintype X] [DecidableEq X] in
theorem mem_moved (e : X ≃ X) (S : Finset X) (x : X) :
    e x ∈ e.finsetCongr S ↔ x ∈ S := by
  simp [Equiv.finsetCongr_apply]

omit [Fintype X] [DecidableEq X] in
theorem move_family_member (e : X ≃ X) (S : Finset X) (H : Finset (Finset X)) :
    e.finsetCongr S ∈ e.finsetCongr.finsetCongr H ↔ S ∈ H := by
  exact mem_moved e.finsetCongr H S

theorem move_omitted (e : X ≃ X) (H : Finset (Finset X)) :
    omitted (e.finsetCongr.finsetCongr H) = e.finsetCongr (omitted H) := by
  classical
  ext x
  obtain ⟨y,rfl⟩ := e.surjective x
  rw [mem_moved]
  simp only [omitted,mem_sdiff,mem_univ,true_and]
  apply not_congr
  constructor
  · intro hx
    obtain ⟨S,hs,hxS⟩ := mem_biUnion.mp hx
    obtain ⟨T,rfl⟩ := e.finsetCongr.surjective S
    exact mem_biUnion.mpr ⟨T,(move_family_member e T H).mp hs,(mem_moved e T y).mp hxS⟩
  · intro hx
    obtain ⟨T,hT,hyT⟩ := mem_biUnion.mp hx
    exact mem_biUnion.mpr ⟨_,(move_family_member e T H).mpr hT,(mem_moved e T y).mpr hyT⟩

abbrev V (n : ℕ) := Fin n → ZMod 2

def affineFlats (n d : ℕ) : Finset (Finset (V n)) := by
  classical
  exact univ.filter fun F => ∃ A : AffineSubspace (ZMod 2) (V n),
    (A : Set (V n)).Nonempty ∧ Module.finrank (ZMod 2) A.direction = n-d ∧
    (F : Set (V n)) = (A : Set (V n))

/-- Affine automorphisms preserve the specified nonempty flat family. -/
theorem affine_flat_move {n d : ℕ} (e : V n ≃ᵃ[ZMod 2] V n) {F : Finset (V n)}
    (hF : F ∈ affineFlats n d) :
    e.toEquiv.finsetCongr F ∈ affineFlats n d := by
  classical
  unfold affineFlats at hF ⊢
  obtain ⟨A,⟨x,hx⟩,hr,hA⟩ := (mem_filter.mp hF).2
  refine mem_filter.mpr ⟨mem_univ _,A.map e.toAffineMap,⟨e x,?_⟩,?_,?_⟩
  · exact AffineSubspace.mem_map_of_mem e.toAffineMap hx
  · rw [AffineSubspace.map_direction,AffineEquiv.linear_toAffineMap,e.linear.finrank_map_eq]
    exact hr
  · rw [Equiv.finsetCongr_apply,Finset.coe_map,AffineSubspace.coe_map,← hA]
    rfl

theorem affine_flat_move_iff {n d : ℕ} (e : V n ≃ᵃ[ZMod 2] V n) (F : Finset (V n)) :
    e.toEquiv.finsetCongr F ∈ affineFlats n d ↔ F ∈ affineFlats n d := by
  constructor
  · intro h
    have hm := affine_flat_move e.symm h
    simpa only [AffineEquiv.toEquiv_symm,← Equiv.finsetCongr_symm,Equiv.symm_apply_apply] using hm
  · exact affine_flat_move e

/-- Transport the whole cover and its exact omitted set. A common affine
change carries every original witness and leaves both cardinalities fixed. -/
theorem transport_exact_cover {n d m : ℕ} (e : V n ≃ᵃ[ZMod 2] V n)
    (B : Finset (V n)) :
    (∃ H ⊆ affineFlats n d, H.card = m ∧ omitted H = B) ↔
    (∃ G ⊆ affineFlats n d, G.card = m ∧ omitted G = e.toEquiv.finsetCongr B) := by
  classical
  let forward : ∀ (u : V n ≃ᵃ[ZMod 2] V n) (D : Finset (V n)),
      (∃ H ⊆ affineFlats n d, H.card = m ∧ omitted H = D) →
      (∃ G ⊆ affineFlats n d, G.card = m ∧ omitted G = u.toEquiv.finsetCongr D) := by
    intro u D
    rintro ⟨H,hH,hcard,hD⟩
    refine ⟨u.toEquiv.finsetCongr.finsetCongr H,?_,?_,?_⟩
    · intro S hS
      obtain ⟨T,rfl⟩ := u.toEquiv.finsetCongr.surjective S
      exact affine_flat_move u (hH ((move_family_member u.toEquiv T H).mp hS))
    · simpa [Equiv.finsetCongr_apply] using hcard
    · rw [move_omitted,hD]
  constructor
  · exact forward e B
  · intro h
    have hh := forward e.symm (e.toEquiv.finsetCongr B) h
    simpa only [AffineEquiv.toEquiv_symm,← Equiv.finsetCongr_symm,Equiv.symm_apply_apply] using hh

end
end SignalY.AffineCover

#print axioms SignalY.AffineCover.omit_iff_avoid
#print axioms SignalY.AffineCover.exact_avoid_gate
#print axioms SignalY.AffineCover.omit_antitone
#print axioms SignalY.AffineCover.omitted_contains_pin
#print axioms SignalY.AffineCover.attainable_iff_maximal
#print axioms SignalY.AffineCover.pointwise_gate
#print axioms SignalY.AffineCover.feasible_interval
#print axioms SignalY.AffineCover.mem_moved
#print axioms SignalY.AffineCover.move_family_member
#print axioms SignalY.AffineCover.move_omitted
#print axioms SignalY.AffineCover.affine_flat_move
#print axioms SignalY.AffineCover.affine_flat_move_iff
#print axioms SignalY.AffineCover.transport_exact_cover

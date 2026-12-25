import PolygonMidlineCrossing
import PolygonMidlineCount

open Set MeasureTheory
open scoped ENNReal BigOperators
namespace PolygonBalancedVertexCount
open ReflectedAreaConvexity QuadrilateralEdgeStrip PentagonPairRestriction HexagonOppositePairs
open PolygonOddDirections PolygonDirectionCount PolygonCyclicPairing PolygonMidlineCrossing PolygonMidlineCount

variable {n : ℕ}

/-- Opposite parallel edges have the identical geometric midline:
their opposite normal readings differ only by the signed factor. -/
theorem parallel_same_midline (v : Fin (n+3) → P) (hs : strictSides v)
    (hedge : ∀ i, edgeSide (convexHull ℝ (Set.range v)) (v i) (v (i+1)))
    (i k j : Fin (n+3)) (hpar : Parallel v i k) :
    readLevel v i j=0 ↔ readLevel v k j=0 := by
  by_cases he : i=k
  · simp [he]
  obtain ⟨r,hr,hrv⟩ := parallel_negative v hs hedge i k he hpar
  have hscale (z : P) : normal v k z=r*normal v i z := by
    change det2 (edgeVector v k) z=_
    rw [hrv]; change det2 (r • edgeVector v i) z=r*det2 (edgeVector v i) z
    unfold det2; simp [smul_eq_mul]; ring
  have hihigh : high v i=normal v i (v k) := by
    apply le_antisymm
    · exact (opposite_high_face v hs hedge i k he hpar (topSite v i)).1
    · exact (original_normal_bounds v hs i k).2
  have hklow : low v k=r*high v i := by unfold low; rw [hscale,hihigh]
  have hkhi : high v k=r*low v i := by
    apply le_antisymm
    · unfold high
      rw [hscale]
      exact mul_le_mul_of_nonpos_left (original_normal_bounds v hs i (topSite v k)).1 hr.le
    · change r*normal v i (v i)≤high v k
      rw [← hscale]
      exact (original_normal_bounds v hs k i).2
  have hmid : midLevel v k=r*midLevel v i := by unfold midLevel; rw [hklow,hkhi]; ring
  have hread : readLevel v k j=r*readLevel v i j := by unfold readLevel; rw [hscale,hmid]; ring
  rw [hread,mul_eq_zero]
  simp [ne_of_lt hr]

/-- For every original edge-normal midline there are equally many
original vertices strictly on either side. The two endpoints from
each distinct direction cancel, while the same direction contributes
only zeros. -/
theorem strict_polygon_midline_sign_counts (v : Fin (n+3) → P) (C : Set P)
    (hC : C=convexHull ℝ (Set.range v)) (hc : IsCompact C) (hint : (interior C).Nonempty)
    (hs : strictSides v) (hedge : ∀ i,edgeSide C (v i) (v (i+1)))
    (hconst : constantBoundary C) (i : Fin (n+3)) :
    (Finset.univ.filter (fun j=>0<readLevel v i j)).card=
      (Finset.univ.filter (fun j=>readLevel v i j<0)).card := by
  classical
  have hedge' : ∀ i,edgeSide (convexHull ℝ (Set.range v)) (v i) (v (i+1)) := hC ▸ hedge
  have hcounts := strict_polygon_exact_midlines v C hC hc hint hs hedge hconst
  let R (k j : Fin (n+3)) := readLevel v k j=0
  apply equal_sign_counts
  apply signed_incidence R
  · intro k
    have he := hcounts.1 k
    obtain ⟨j,l,hjl,hset⟩ := Finset.card_eq_two.mp he
    have hmem (x : Fin (n+3)) : R k x ↔ x=j ∨ x=l := by
      change readLevel v k x=0 ↔ _
      have he := congrArg (fun A : Finset (Fin (n+3)) => x∈A) hset
      simpa using he
    have hj : R k j := (hmem j).mpr (Or.inl rfl)
    have hl : R k l := (hmem l).mpr (Or.inr rfl)
    refine ⟨j,l,hjl,hmem,?_⟩
    by_cases hp : Parallel v i k
    · exact Or.inl ⟨(parallel_same_midline v hs hedge' i k j hp).mpr hj,
        (parallel_same_midline v hs hedge' i k l hp).mpr hl⟩
    · exact Or.inr (distinct_midline_chords_cross v C hC hc hint hs hedge hconst i k j l hp hjl hj hl)
  · intro j
    obtain ⟨a,b,hab,hset⟩ := Finset.card_eq_two.mp (hcounts.2 j)
    refine ⟨a,b,hab,?_⟩
    intro k
    have he := congrArg (fun A : Finset (Fin (n+3))=>k∈A) hset
    simpa [R] using he

#print axioms parallel_same_midline
#print axioms strict_polygon_midline_sign_counts
end PolygonBalancedVertexCount

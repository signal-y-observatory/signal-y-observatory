import PolygonSupportVelocity

open Set MeasureTheory
open scoped ENNReal
namespace PolygonEqualSupportHeight
open ReflectedAreaConvexity ReflectedAreaEquality ReflectedSupportingEdge SharedEdgeVertexPair PolygonSupportVelocity

/-- On an actual normalized edge, whole-area constancy forces
a recovered support pair at equal height, so its chord is parallel
to the original edge. No sampling of other fibers is needed. -/
theorem normalized_equal_height (C : Set P) (hc : IsCompact C) (hv : Convex ℝ C)
    (hint : (interior C).Nonempty)
    (hside : ∀ p∈C, 0≤p.1)
    (hzero : ∀ p∈C, p.1=0 → 0≤p.2 ∧ p.2≤1)
    (hA : (0,0)∈C) (hB : (0,1)∈C)
    (hmid : volume (reflectedHull C 0 (1/2))=volume (reflectedHull C 0 0))
    (harea : volume (reflectedHull C 0 0)=volume (reflectedHull C 0 1)) :
    ∃ p∈C, ∃ q∈C, 0<p.1 ∧ 0<q.1 ∧ p.1=q.1 ∧ pairSupports C p q := by
  have he : volume (reflectedHull C 0 (1/2))=
      ENNReal.ofReal (1/2)*volume (reflectedHull C 0 0)+
      ENNReal.ofReal (1/2)*volume (reflectedHull C 0 1) := by
    rw [hmid,← harea,← add_mul,← ENNReal.ofReal_add (by norm_num : 0≤(1/2:ℝ)) (by norm_num : 0≤(1/2:ℝ))]
    norm_num
  have h := (reflected_midpoint_iff_shared_all C 0 hc hv hint).mp he
  obtain ⟨p,hp,q,hq,hp₁,hq₁,hs⟩ := shared_support_pair C hv hside hzero hA hB (h 0)
  exact ⟨p,hp,q,hq,hp₁,hq₁,equal_area_equal_height C hc hv p q hp hq hp₁ hq₁ hside hs h harea,hs⟩

#print axioms normalized_equal_height
end PolygonEqualSupportHeight

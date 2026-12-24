import LatticeParallelogramUpper
import Mathlib.Analysis.Convex.Topology
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Data.Finite.Prod

/-! The diameter and both extreme heights are selected from the finite
original set, not assumed to exist in a separately supplied chart.
The entire convex hull is carried to the chart and back. -/
namespace SignalY.LatticeParallelogram
open MeasureTheory Set
open scoped ENNReal
noncomputable section

theorem sqdist_nonneg (a b : Point) : 0 ≤ sqdist a b := by unfold sqdist; positivity

theorem sqdist_comm (a b : Point) : sqdist a b = sqdist b a := by unfold sqdist; ring

theorem sqdist_eq_zero (a b : Point) (h : sqdist a b = 0) : a = b := by
  unfold sqdist at h
  have h0 : a 0 = b 0 := by nlinarith [sq_nonneg (a 1-b 1)]
  have h1 : a 1 = b 1 := by nlinarith [sq_nonneg (a 0-b 0)]
  funext i
  fin_cases i
  · exact h0
  · exact h1

theorem finite_diameter (S : Set Point) (hs : S.Finite)
    (hpos : 0 < volume (convexHull ℝ S)) :
    ∃ a ∈ S, ∃ b ∈ S, 0 < sqdist a b ∧
      ∀ x ∈ S, sqdist x a ≤ sqdist a b ∧ sqdist x b ≤ sqdist a b := by
  have hn : S.Nonempty := by
    by_contra hn
    rw [Set.not_nonempty_iff_eq_empty.mp hn,convexHull_empty,measure_empty] at hpos
    exact (lt_irrefl _ hpos)
  obtain ⟨p,hp,hmax⟩ := Set.exists_max_image (S ×ˢ S) (fun p : Point × Point => sqdist p.1 p.2)
    (hs.prod hs) (by obtain ⟨x,hx⟩ := hn; exact ⟨(x,x),hx,hx⟩)
  obtain ⟨ha,hb⟩ := hp
  have hd : 0 < sqdist p.1 p.2 := by
    by_contra hn
    have hzero : sqdist p.1 p.2 = 0 := le_antisymm (le_of_not_gt hn) (sqdist_nonneg _ _)
    have hsub : S ⊆ {p.1} := by
      intro x hx
      have hm := hmax (x,p.1) ⟨hx,ha⟩
      change sqdist x p.1 ≤ sqdist p.1 p.2 at hm
      rw [hzero] at hm
      exact sqdist_eq_zero _ _ (le_antisymm hm (sqdist_nonneg _ _))
    have hh := convexHull_min hsub (convex_singleton (𝕜:=ℝ) p.1)
    have hz : volume (convexHull ℝ S) ≤ 0 := (measure_mono hh).trans_eq (measure_singleton _)
    exact (not_le_of_gt hpos) hz
  refine ⟨p.1,ha,p.2,hb,hd,?_⟩
  intro x hx
  exact ⟨hmax (x,p.1) ⟨hx,ha⟩,hmax (x,p.2) ⟨hx,hb⟩⟩

def chart (a b x : Point) : Point :=
  ![firstCoord a (b-a) (normal (b-a)) x, secondCoord a (b-a) (normal (b-a)) x]

theorem chart_map_det (a b : Point) (h : 0 < sqdist a b) :
    LinearMap.det (sideMap (b-a) (normal (b-a))) ≠ 0 := by
  rw [sideMap_det,diameter_chart_det]
  exact h.ne'

theorem chart_recover (a b x : Point) (h : 0 < sqdist a b) :
    a+sideMap (b-a) (normal (b-a)) (chart a b x) = x := by
  have hd : det2 (b-a) (normal (b-a)) ≠ 0 := by rw [diameter_chart_det]; exact h.ne'
  rw [sideMap_apply]
  simpa only [chart,Matrix.cons_val_zero,Matrix.cons_val_one,add_assoc] using
    (coordinates_recover a (b-a) (normal (b-a)) x hd).symm

theorem chart_endpoints (a b : Point) (h : 0 < sqdist a b) :
    chart a b a = 0 ∧ chart a b b = ex := by
  have hd : det2 (b-a) (normal (b-a)) ≠ 0 := by rw [diameter_chart_det]; exact h.ne'
  have ha := coordinates_of_witness a (b-a) (normal (b-a)) a 0 0 hd (by simp)
  have hb := coordinates_of_witness a (b-a) (normal (b-a)) b 1 0 hd (by simp)
  constructor
  · funext i
    fin_cases i
    · exact ha.1
    · exact ha.2
  · funext i
    fin_cases i
    · exact hb.1
    · exact hb.2

theorem chart_width (a b x : Point) (h : 0 < sqdist a b)
    (ha : sqdist x a ≤ sqdist a b) (hb : sqdist x b ≤ sqdist a b) :
    chart a b x 0 ∈ Icc (0:ℝ) 1 := by
  change firstCoord a (b-a) (normal (b-a)) x ∈ Icc (0:ℝ) 1
  rw [diameter_chart_along]
  exact diameter_along a b x h ha hb

def chartHull (S : Set Point) (a b : Point) : Set Point :=
  convexHull ℝ (chart a b '' S)

def liftMap (L : Point →ₗ[ℝ] Point) (o : Point) : Point →ᵃ[ℝ] Point where
  toFun := fun p => o+L p
  linear := L
  map_vadd' p v := by change o+L (v+p) = L v+(o+L p); rw [map_add]; abel

theorem affine_image_convexHull (L : Point →ₗ[ℝ] Point) (o : Point) (S : Set Point) :
    affineImage L o (convexHull ℝ S) = convexHull ℝ (affineImage L o S) := by
  unfold affineImage
  rw [Set.image_image,Set.image_image]
  exact (liftMap L o).image_convexHull S

theorem chart_hull_recover (S : Set Point) (a b : Point) (h : 0 < sqdist a b) :
    affineImage (sideMap (b-a) (normal (b-a))) a (chartHull S a b) = convexHull ℝ S := by
  unfold chartHull
  rw [affine_image_convexHull]
  congr 1
  ext x
  constructor
  · rintro ⟨_,⟨_,⟨z,hz,rfl⟩,rfl⟩,rfl⟩
    change a+sideMap (b-a) (normal (b-a)) (chart a b z) ∈ S
    rwa [chart_recover a b z h]
  · intro hx
    exact ⟨_,⟨_,⟨x,hx,rfl⟩,rfl⟩,chart_recover a b x h⟩

theorem chart_hull_strip (S : Set Point) (a b C D : Point) (h : 0 < sqdist a b)
    (hdiam : ∀ x ∈ S, sqdist x a ≤ sqdist a b ∧ sqdist x b ≤ sqdist a b)
    (hlow : ∀ x ∈ S, chart a b C 1 ≤ chart a b x 1)
    (hhigh : ∀ x ∈ S, chart a b x 1 ≤ chart a b D 1) :
    ∀ x ∈ chartHull S a b, x 0 ∈ Icc (0:ℝ) 1 ∧
      x 1 ∈ Icc (chart a b C 1) (chart a b D 1) := by
  let low : Point := ![0,chart a b C 1]
  let high : Point := ![1,chart a b D 1]
  have hsub : chart a b '' S ⊆ Icc low high := by
    rintro _ ⟨z,hz,rfl⟩
    have hw := chart_width a b z h (hdiam z hz).1 (hdiam z hz).2
    constructor <;> intro i <;> fin_cases i
    · exact hw.1
    · exact hlow z hz
    · exact hw.2
    · exact hhigh z hz
  have hh : chartHull S a b ⊆ Icc low high := convexHull_min hsub (convex_Icc low high)
  intro x hx
  exact ⟨⟨(hh hx).1 0,(hh hx).2 0⟩,⟨(hh hx).1 1,(hh hx).2 1⟩⟩

theorem chart_hull_height_pos (S : Set Point) (a b C D : Point)
    (h : 0 < sqdist a b) (hpos : 0 < volume (convexHull ℝ S))
    (hCD : chart a b C 1 ≤ chart a b D 1)
    (hstrip : ∀ x ∈ chartHull S a b, x 0 ∈ Icc (0:ℝ) 1 ∧
      x 1 ∈ Icc (chart a b C 1) (chart a b D 1)) :
    chart a b C 1 < chart a b D 1 := by
  by_contra hn
  have he : chart a b C 1 = chart a b D 1 := le_antisymm hCD (le_of_not_gt hn)
  let o : Point := ![0,chart a b C 1]
  have hs : chartHull S a b ⊆ affineImage (sideMap ex 0) o univ := by
    intro x hx
    have hy : x 1 = chart a b C 1 :=
      le_antisymm (he.symm ▸ (hstrip x hx).2.2) (hstrip x hx).2.1
    refine ⟨sideMap ex 0 ![x 0,0],⟨![x 0,0],mem_univ _,rfl⟩,?_⟩
    rw [sideMap_apply]
    funext i
    fin_cases i <;> simp [o,ex,Pi.add_apply,smul_eq_mul,hy]
  have hz : volume (chartHull S a b) = 0 := le_antisymm
    ((measure_mono hs).trans_eq (zero_det_image_volume _ _ _ _ (by simp [det2]))) bot_le
  have hrec := chart_hull_recover S a b h
  rw [← hrec] at hpos
  unfold affineImage at hpos
  rw [Set.image_add_left,measure_preimage_add,Measure.addHaar_image_linearMap,hz,mul_zero] at hpos
  exact lt_irrefl _ hpos

theorem finite_hull_factor_four (S : Set Point) (hs : S.Finite)
    (hpos : 0 < volume (convexHull ℝ S)) :
    ∃ A ∈ S, ∃ B ∈ S, ∃ C ∈ S, ∃ D ∈ S,
      convexHull ℝ S ⊆ para (C-(B-A)) ((2:ℝ) • (B-A)) (D-C) ∧
      area (para (C-(B-A)) ((2:ℝ) • (B-A)) (D-C)) ≤ 4*area (convexHull ℝ S) := by
  obtain ⟨a,ha,b,hb,hd,hdiam⟩ := finite_diameter S hs hpos
  obtain ⟨C,hC,hlow⟩ := Set.exists_min_image S (fun x => chart a b x 1) hs ⟨a,ha⟩
  obtain ⟨D,hD,hhigh⟩ := Set.exists_max_image S (fun x => chart a b x 1) hs ⟨a,ha⟩
  let F := chartHull S a b
  let c := chart a b C
  let d := chart a b D
  have hstrip := chart_hull_strip S a b C D hd hdiam hlow hhigh
  have hheight := chart_hull_height_pos S a b C D hd hpos (hlow D hD) hstrip
  have hf : Convex ℝ F := convex_convexHull ℝ _
  have hfinite : volume F ≠ ∞ := ((hs.image (chart a b)).isCompact_convexHull ℝ).measure_ne_top
  have hm : ∀ x ∈ S, chart a b x ∈ F := by
    intro x hx
    exact subset_convexHull ℝ _ ⟨x,hx,rfl⟩
  have hab := chart_endpoints a b hd
  have haF : (0:Point) ∈ F := hab.1 ▸ hm a ha
  have hbF : ex ∈ F := hab.2 ▸ hm b hb
  have hn := normalized_factor_four F c d hf hfinite haF hbF (hm C hC) (hm D hD) hheight hstrip
  let L := sideMap (b-a) (normal (b-a))
  have htransport := transport_factor_four F c d L a (chart_map_det a b hd) hn
  have hreca : affineImage L a F = convexHull ℝ S := chart_hull_recover S a b hd
  have hrecb : a+L ex = b := by
    rw [← hab.2]; exact chart_recover a b b hd
  have hrecc : a+L c = C := chart_recover a b C hd
  have hrecd : a+L d = D := chart_recover a b D hd
  change affineImage L a F ⊆ para ((a+L c)-(a+L ex-a)) ((2:ℝ) • (a+L ex-a)) ((a+L d)-(a+L c)) ∧
      area (para ((a+L c)-(a+L ex-a)) ((2:ℝ) • (a+L ex-a)) ((a+L d)-(a+L c))) ≤
        4*area (affineImage L a F) at htransport
  rw [hreca,hrecb,hrecc,hrecd] at htransport
  exact ⟨a,ha,b,hb,C,hC,D,hD,htransport⟩

theorem universal_lattice_factor_four (V : Set (ℤ × ℤ)) (hv : V.Finite)
    (hi : (interior (convexHull ℝ (latticePt '' V))).Nonempty) :
    ∃ o u v : ℤ × ℤ,
      convexHull ℝ (latticePt '' V) ⊆ para (latticePt o) (latticePt u) (latticePt v) ∧
      area (para (latticePt o) (latticePt u) (latticePt v)) ≤
        4*area (convexHull ℝ (latticePt '' V)) := by
  have hp : 0 < volume (convexHull ℝ (latticePt '' V)) :=
    Measure.measure_pos_of_nonempty_interior volume hi
  obtain ⟨_,⟨a,ha,rfl⟩,_,⟨b,hb,rfl⟩,_,⟨c,hc,rfl⟩,_,⟨d,hd,rfl⟩,h⟩ :=
    finite_hull_factor_four (latticePt '' V) (hv.image latticePt) hp
  rw [lattice_diameter_parameters a b c d] at h
  exact ⟨_,_,_,h⟩

theorem universal_lattice_factor_four_nondegenerate (V : Set (ℤ × ℤ)) (hv : V.Finite)
    (hi : (interior (convexHull ℝ (latticePt '' V))).Nonempty) :
    ∃ o u v : ℤ × ℤ,
      det2 (latticePt u) (latticePt v) ≠ 0 ∧
      convexHull ℝ (latticePt '' V) ⊆ para (latticePt o) (latticePt u) (latticePt v) ∧
      area (para (latticePt o) (latticePt u) (latticePt v)) ≤
        4*area (convexHull ℝ (latticePt '' V)) := by
  obtain ⟨o,u,v,hcontain,harea⟩ := universal_lattice_factor_four V hv hi
  refine ⟨o,u,v,?_,hcontain,harea⟩
  intro hz
  have hzero : volume (para (latticePt o) (latticePt u) (latticePt v)) = 0 := by
    rw [para_square]
    exact zero_det_image_volume _ _ _ _ hz
  have hp := Measure.measure_pos_of_nonempty_interior volume hi
  exact (not_le_of_gt hp) ((measure_mono hcontain).trans_eq hzero)

#print axioms sqdist_nonneg
#print axioms sqdist_comm
#print axioms sqdist_eq_zero
#print axioms finite_diameter
#print axioms chart_map_det
#print axioms chart_recover
#print axioms chart_endpoints
#print axioms chart_width
#print axioms affine_image_convexHull
#print axioms chart_hull_recover
#print axioms chart_hull_strip
#print axioms chart_hull_height_pos
#print axioms finite_hull_factor_four
#print axioms universal_lattice_factor_four
#print axioms universal_lattice_factor_four_nondegenerate

end
end SignalY.LatticeParallelogram

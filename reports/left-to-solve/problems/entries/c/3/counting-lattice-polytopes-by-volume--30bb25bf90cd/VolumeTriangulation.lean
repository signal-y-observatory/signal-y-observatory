import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Topology
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

namespace SignalY.VolumeTriangulation
open Set Matrix MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

abbrev R (d : ℕ) := Fin d → ℝ
abbrev Z (d : ℕ) := Fin d → ℤ
abbrev Vertices (d : ℕ) := Fin (d+1) → Z d

def castPoint {d : ℕ} (x : Z d) : R d := fun i => x i

def edgeZ {d : ℕ} (p : Vertices d) : Matrix (Fin d) (Fin d) ℤ :=
  fun i j => p j.succ i - p 0 i

def detMass {d : ℕ} (p : Vertices d) : ℕ := (edgeZ p).det.natAbs

def simplex {d : ℕ} (p : Vertices d) : Set (R d) :=
  convexHull ℝ (Set.range fun i => castPoint (p i))

def standard (d : ℕ) : Set (R d) :=
  convexHull ℝ (insert 0 (Set.range fun i : Fin d => Pi.single i 1))

def chart {d : ℕ} (p : Vertices d) : R d →ᵃ[ℝ] R d where
  toFun x := Matrix.toLin' ((edgeZ p).map (Int.cast : ℤ → ℝ)) x + castPoint (p 0)
  linear := Matrix.toLin' ((edgeZ p).map (Int.cast : ℤ → ℝ))
  map_vadd' := by
    intro a v
    change Matrix.toLin' ((edgeZ p).map (Int.cast : ℤ → ℝ)) (v+a) + castPoint (p 0) =
      Matrix.toLin' ((edgeZ p).map (Int.cast : ℤ → ℝ)) v +
        (Matrix.toLin' ((edgeZ p).map (Int.cast : ℤ → ℝ)) a + castPoint (p 0))
    rw [map_add,add_assoc]

theorem chart_zero {d : ℕ} (p : Vertices d) : chart p 0 = castPoint (p 0) := by
  simp [chart]

theorem chart_vertex {d : ℕ} (p : Vertices d) (j : Fin d) :
    chart p (Pi.single j 1) = castPoint (p j.succ) := by
  ext i
  simp [chart,edgeZ,castPoint,Int.cast_sub]

/-- The same original simplex is recovered as an affine image of the standard hull. -/
theorem simplex_chart {d : ℕ} (p : Vertices d) :
    simplex p = chart p '' standard d := by
  unfold simplex standard
  rw [(chart p).image_convexHull]
  congr 1
  ext y
  constructor
  · rintro ⟨i,rfl⟩
    refine Fin.cases ?_ (fun j => ?_) i
    · exact ⟨0,Set.mem_insert _ _,chart_zero p⟩
    · exact ⟨Pi.single j 1,Set.mem_insert_of_mem _ ⟨j,rfl⟩,chart_vertex p j⟩
  · rintro ⟨u,hu,rfl⟩
    rcases hu with rfl | ⟨j,rfl⟩
    · exact ⟨0,(chart_zero p).symm⟩
    · exact ⟨j.succ,(chart_vertex p j).symm⟩

/-- The normalizing fact for the standard hull is independently replayed
from the pinned catalog proof; the mass calculation consumes it here. -/
def StandardMass (d : ℕ) : Prop :=
  volume (standard d) = ENNReal.ofReal (1/(d.factorial : ℝ))

theorem simplex_volume {d : ℕ} (hstd : StandardMass d) (p : Vertices d) :
    volume (simplex p) = ENNReal.ofReal ((detMass p : ℝ)/(d.factorial : ℝ)) := by
  have hdet : |LinearMap.det (Matrix.toLin' ((edgeZ p).map (Int.cast : ℤ → ℝ)))| =
      (detMass p : ℝ) := by
    rw [LinearMap.det_toLin']
    have hcast : ((edgeZ p).map (Int.cast : ℤ → ℝ)).det = ((edgeZ p).det : ℝ) := by
      simpa [RingHom.mapMatrix_apply] using ((Int.castRingHom ℝ).map_det (edgeZ p)).symm
    rw [hcast,detMass,← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
  have himg : simplex p = (castPoint (p 0) + ·) ''
      (Matrix.toLin' ((edgeZ p).map (Int.cast : ℤ → ℝ)) '' standard d) := by
    rw [simplex_chart]
    ext y
    simp only [Set.mem_image]
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact ⟨_,⟨u,hu,rfl⟩,add_comm _ _⟩
    · rintro ⟨_,⟨u,hu,rfl⟩,rfl⟩
      exact ⟨u,hu,add_comm _ _⟩
  rw [himg,Set.image_add_left,measure_preimage_add,Measure.addHaar_image_linearMap,
    hdet,hstd,← ENNReal.ofReal_mul (by positivity),mul_one_div]

def normVolume {d : ℕ} (P : Set (R d)) : ℝ :=
  (d.factorial : ℝ) * (volume P).toReal

theorem simplex_normalized_mass {d : ℕ} (hstd : StandardMass d) (p : Vertices d) :
    normVolume (simplex p) = (detMass p : ℝ) := by
  unfold normVolume
  rw [simplex_volume hstd p, ENNReal.toReal_ofReal (by positivity)]
  field_simp

theorem simplex_full_mass {d : ℕ} (hstd : StandardMass d) (p : Vertices d)
    (h : (interior (simplex p)).Nonempty) : 0 < detMass p := by
  have hp := Measure.measure_pos_of_nonempty_interior volume h
  by_contra hn
  have hz : detMass p = 0 := by omega
  rw [simplex_volume hstd p,hz,Nat.cast_zero,zero_div,ENNReal.ofReal_zero] at hp
  exact (lt_irrefl 0) hp

theorem simplex_finite_volume {d : ℕ} (hstd : StandardMass d) (p : Vertices d) :
    volume (simplex p) ≠ ∞ := by
  rw [simplex_volume hstd p]
  exact ENNReal.ofReal_ne_top

/-- Intersections of two convex pieces with disjoint interiors have measure zero.
This includes shared faces, edges and vertices without pretending those sets are empty. -/
theorem null_overlap {d : ℕ} {A B : Set (R d)} (hA : Convex ℝ A) (hB : Convex ℝ B)
    (h : Disjoint (interior A) (interior B)) : AEDisjoint volume A B := by
  have hsub : A ∩ B ⊆ frontier A ∪ frontier B := by
    intro x hx
    by_cases ha : x ∈ interior A
    · have hb : x ∉ interior B := fun hb => Set.disjoint_left.mp h ha hb
      exact Or.inr ⟨subset_closure hx.2,hb⟩
    · exact Or.inl ⟨subset_closure hx.1,ha⟩
  change volume (A ∩ B) = 0
  apply measure_mono_null hsub
  exact measure_union_null (hA.addHaar_frontier volume) (hB.addHaar_frontier volume)

/-- One finite carrier, actual cover, full-dimensional pieces, disjoint interiors. -/
def Triangulates {d : ℕ} {ι : Type*} (I : Finset ι) (p : ι → Vertices d)
    (P : Set (R d)) : Prop :=
  P = (⋃ i ∈ I, simplex (p i)) ∧
  (∀ i ∈ I, (interior (simplex (p i))).Nonempty) ∧
  (Set.Pairwise (I : Set ι) fun i j => Disjoint (interior (simplex (p i)))
    (interior (simplex (p j))))

/-- Add the determinant masses, counting shared boundary points only up to a null set. -/
theorem triangulation_mass {d : ℕ} {ι : Type*} (hstd : StandardMass d)
    (I : Finset ι) (p : ι → Vertices d) (P : Set (R d))
    (h : Triangulates I p P) :
    normVolume P = ((∑ i ∈ I, detMass (p i) : ℕ) : ℝ) := by
  have hd : Set.Pairwise (I : Set ι) (fun i j => AEDisjoint volume (simplex (p i)) (simplex (p j))) := by
    intro i hi j hj hij
    exact null_overlap (convex_convexHull ℝ _) (convex_convexHull ℝ _) (h.2.2 hi hj hij)
  have hm : ∀ i ∈ I, NullMeasurableSet (simplex (p i)) volume :=
    fun i _ => (convex_convexHull ℝ _).nullMeasurableSet volume
  have hf : ∀ i ∈ I, volume (simplex (p i)) ≠ ∞ := fun i _ => simplex_finite_volume hstd (p i)
  have hs := measureReal_biUnion_finset₀ hd hm hf
  change (volume (⋃ i ∈ I, simplex (p i))).toReal = ∑ i ∈ I, (volume (simplex (p i))).toReal at hs
  unfold normVolume
  rw [h.1,hs,Finset.mul_sum,Nat.cast_sum]
  exact Finset.sum_congr rfl (fun i _ => simplex_normalized_mass hstd (p i))

theorem triangulation_count_le {d : ℕ} {ι : Type*} (hstd : StandardMass d)
    (I : Finset ι) (p : ι → Vertices d) (P : Set (R d))
    (h : Triangulates I p P) :
    (I.card : ℝ) ≤ normVolume P := by
  have hn : I.card ≤ ∑ i ∈ I, detMass (p i) := by
    calc
      I.card = ∑ _ ∈ I, 1 := by simp
      _ ≤ _ := Finset.sum_le_sum fun i hi => simplex_full_mass hstd (p i) (h.2.1 i hi)
  rw [triangulation_mass hstd I p P h]
  exact_mod_cast hn

/-- Equality in the count bound occurs exactly for unit determinant masses. -/
theorem triangulation_count_eq_iff {d : ℕ} {ι : Type*} (hstd : StandardMass d)
    (I : Finset ι) (p : ι → Vertices d) (P : Set (R d))
    (h : Triangulates I p P) :
    (I.card : ℝ) = normVolume P ↔ ∀ i ∈ I, detMass (p i) = 1 := by
  rw [triangulation_mass hstd I p P h]
  constructor
  · intro he
    have hn : I.card = ∑ i ∈ I, detMass (p i) := by exact_mod_cast he
    have hsum : (∑ _ ∈ I, (1:ℕ)) = ∑ i ∈ I, detMass (p i) := by simpa using hn
    have hh := (Finset.sum_eq_sum_iff_of_le
      (fun i hi => simplex_full_mass hstd (p i) (h.2.1 i hi))).mp hsum
    exact fun i hi => (hh i hi).symm
  · intro he
    have hsum : (∑ i ∈ I, detMass (p i)) = I.card := by
      calc
        _ = ∑ _ ∈ I, (1:ℕ) := Finset.sum_congr rfl he
        _ = _ := by simp
    rw [hsum]

end
end SignalY.VolumeTriangulation

#print axioms SignalY.VolumeTriangulation.chart_zero
#print axioms SignalY.VolumeTriangulation.chart_vertex
#print axioms SignalY.VolumeTriangulation.simplex_chart
#print axioms SignalY.VolumeTriangulation.simplex_volume
#print axioms SignalY.VolumeTriangulation.simplex_normalized_mass
#print axioms SignalY.VolumeTriangulation.simplex_full_mass
#print axioms SignalY.VolumeTriangulation.simplex_finite_volume
#print axioms SignalY.VolumeTriangulation.null_overlap
#print axioms SignalY.VolumeTriangulation.triangulation_mass
#print axioms SignalY.VolumeTriangulation.triangulation_count_le
#print axioms SignalY.VolumeTriangulation.triangulation_count_eq_iff

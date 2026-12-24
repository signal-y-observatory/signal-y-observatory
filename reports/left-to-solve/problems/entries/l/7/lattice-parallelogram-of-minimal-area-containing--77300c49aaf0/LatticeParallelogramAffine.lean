import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.Convex.Combination
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Exact determinant-area and membership readings for a lattice parallelogram.
The determinant ratio is invariant only when the whole lattice and both
sets are transported by the same invertible affine map. -/
namespace SignalY.LatticeParallelogram
open MeasureTheory

abbrev Point := Fin 2 → ℝ
def latticePt (z : ℤ × ℤ) : Point := ![(z.1 : ℝ),(z.2 : ℝ)]
def det2 (u v : Point) : ℝ := u 0 * v 1 - u 1 * v 0
def para (o u v : Point) : Set Point :=
  {x | ∃ s ∈ Set.Icc (0 : ℝ) 1, ∃ t ∈ Set.Icc (0 : ℝ) 1, x = o + s • u + t • v}
noncomputable def area (S : Set Point) : ℝ := (volume S).toReal

noncomputable def affineImage (L : Point →ₗ[ℝ] Point) (o : Point) (S : Set Point) : Set Point :=
  (fun x => o + x) '' (L '' S)

theorem affine_area (L : Point →ₗ[ℝ] Point) (o : Point) (S : Set Point) :
    area (affineImage L o S) = |LinearMap.det L| * area S := by
  unfold affineImage area
  rw [Set.image_add_left, measure_preimage_add, Measure.addHaar_image_linearMap,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)]

theorem common_area_ratio (L : Point →ₗ[ℝ] Point) (o : Point) (F P : Set Point)
    (α : ℝ) (h : LinearMap.det L ≠ 0) :
    area (affineImage L o P) ≤ α * area (affineImage L o F) ↔ area P ≤ α * area F := by
  rw [affine_area,affine_area]
  rw [show α * (|LinearMap.det L| * area F) = |LinearMap.det L| * (α * area F) by ring]
  exact mul_le_mul_iff_of_pos_left (abs_pos.mpr h)

theorem affine_containment (L : Point →ₗ[ℝ] Point) (o : Point) (F P : Set Point)
    (h : Function.Injective L) :
    affineImage L o F ⊆ affineImage L o P ↔ F ⊆ P := by
  constructor
  · intro hs x hx
    have hx' : o + L x ∈ affineImage L o F := ⟨L x,⟨x,hx,rfl⟩,rfl⟩
    obtain ⟨y,⟨z,hz,rfl⟩,he⟩ := hs hx'
    have hzx : z = x := h (add_left_cancel he)
    exact hzx ▸ hz
  · intro hs x hx
    obtain ⟨y,⟨z,hz,rfl⟩,rfl⟩ := hx
    exact ⟨L z,⟨z,hs hz,rfl⟩,rfl⟩

theorem affine_para (L : Point →ₗ[ℝ] Point) (w o u v : Point) :
    affineImage L w (para o u v) = para (w+L o) (L u) (L v) := by
  ext x
  constructor
  · rintro ⟨y,⟨z,⟨s,hs,t,ht,rfl⟩,rfl⟩,rfl⟩
    exact ⟨s,hs,t,ht,by simp [map_add,map_smul,add_assoc]⟩
  · rintro ⟨s,hs,t,ht,rfl⟩
    refine ⟨L (o+s•u+t•v),⟨o+s•u+t•v,⟨s,hs,t,ht,rfl⟩,rfl⟩,?_⟩
    simp [map_add,map_smul,add_assoc]

noncomputable def sideMap (u v : Point) : Point →ₗ[ℝ] Point :=
  Matrix.toLin' !![u 0,v 0;u 1,v 1]

theorem sideMap_apply (u v z : Point) :
    sideMap u v z = z 0 • u + z 1 • v := by
  funext i
  fin_cases i <;>
    simp [sideMap,Matrix.toLin'_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_two] <;> ring

theorem sideMap_det (u v : Point) : LinearMap.det (sideMap u v) = det2 u v := by
  rw [sideMap,LinearMap.det_toLin',Matrix.det_fin_two_of]
  simp [det2,mul_comm]

theorem para_square (o u v : Point) :
    para o u v = affineImage (sideMap u v) o (Set.Icc (0 : Point) 1) := by
  ext x
  constructor
  · rintro ⟨s,hs,t,ht,rfl⟩
    refine ⟨sideMap u v ![s,t],⟨![s,t],?_,rfl⟩,?_⟩
    · constructor <;> intro i <;> fin_cases i <;> simp [hs.1,hs.2,ht.1,ht.2]
    · rw [sideMap_apply]
      simp [add_assoc]
  · rintro ⟨y,⟨z,hz,rfl⟩,rfl⟩
    exact ⟨z 0,⟨hz.1 0,hz.2 0⟩,z 1,⟨hz.1 1,hz.2 1⟩,by rw [sideMap_apply,add_assoc]⟩

theorem exact_para_area (o u v : Point) : area (para o u v) = |det2 u v| := by
  rw [para_square,affine_area,sideMap_det,area,Real.volume_Icc_pi]
  simp

theorem int_det (a b : ℤ × ℤ) :
    det2 (latticePt a) (latticePt b) = ((a.1*b.2-a.2*b.1 : ℤ) : ℝ) := by
  simp [det2,latticePt]

theorem lattice_area_quantized (o a b : ℤ × ℤ) :
    area (para (latticePt o) (latticePt a) (latticePt b)) =
      (|(a.1*b.2-a.2*b.1 : ℤ)| : ℝ) := by
  rw [exact_para_area,int_det]

theorem positive_lattice_area (o a b : ℤ × ℤ) (hd : det2 (latticePt a) (latticePt b) ≠ 0) :
    1 ≤ area (para (latticePt o) (latticePt a) (latticePt b)) := by
  rw [lattice_area_quantized]
  have hz : (a.1*b.2-a.2*b.1 : ℤ) ≠ 0 := by
    intro h
    apply hd
    rw [int_det,h,Int.cast_zero]
  exact_mod_cast Int.one_le_abs hz

noncomputable def firstCoord (o u v x : Point) : ℝ := det2 (x-o) v / det2 u v
noncomputable def secondCoord (o u v x : Point) : ℝ := det2 u (x-o) / det2 u v

theorem coordinates_recover (o u v x : Point) (h : det2 u v ≠ 0) :
    x = o + firstCoord o u v x • u + secondCoord o u v x • v := by
  have cancel (a b : ℝ) : a / det2 u v * b * det2 u v = a * b := by
    calc
      _ = (a / det2 u v * det2 u v) * b := by ring
      _ = _ := by rw [div_mul_cancel₀ _ h]
  have h0 : x 0 = o 0 + firstCoord o u v x * u 0 + secondCoord o u v x * v 0 := by
    apply mul_right_cancel₀ h
    simp only [firstCoord,secondCoord,add_mul]
    rw [cancel,cancel]
    simp only [det2,Pi.sub_apply]
    ring
  have h1 : x 1 = o 1 + firstCoord o u v x * u 1 + secondCoord o u v x * v 1 := by
    apply mul_right_cancel₀ h
    simp only [firstCoord,secondCoord,add_mul]
    rw [cancel,cancel]
    simp only [det2,Pi.sub_apply]
    ring
  funext i
  fin_cases i
  · exact h0
  · exact h1

theorem coordinates_of_witness (o u v x : Point) (s t : ℝ) (hd : det2 u v ≠ 0)
    (h : x = o+s•u+t•v) :
    firstCoord o u v x = s ∧ secondCoord o u v x = t := by
  constructor
  · apply (div_eq_iff hd).2
    rw [h]
    simp [det2,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  · apply (div_eq_iff hd).2
    rw [h]
    simp [det2,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring

theorem exact_membership (o u v x : Point) (hd : det2 u v ≠ 0) :
    x ∈ para o u v ↔ firstCoord o u v x ∈ Set.Icc (0:ℝ) 1 ∧
      secondCoord o u v x ∈ Set.Icc (0:ℝ) 1 := by
  constructor
  · rintro ⟨s,hs,t,ht,h⟩
    obtain ⟨h1,h2⟩ := coordinates_of_witness o u v x s t hd h
    exact ⟨h1.symm ▸ hs,h2.symm ▸ ht⟩
  · rintro ⟨hs,ht⟩
    exact ⟨_,hs,_,ht,coordinates_recover o u v x hd⟩

#print axioms affine_area
#print axioms common_area_ratio
#print axioms affine_containment
#print axioms affine_para
#print axioms sideMap_apply
#print axioms sideMap_det
#print axioms para_square
#print axioms exact_para_area
#print axioms int_det
#print axioms lattice_area_quantized
#print axioms positive_lattice_area
#print axioms coordinates_recover
#print axioms coordinates_of_witness
#print axioms exact_membership

end SignalY.LatticeParallelogram

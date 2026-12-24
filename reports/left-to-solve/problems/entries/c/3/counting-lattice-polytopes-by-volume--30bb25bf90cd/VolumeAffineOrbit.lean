import Mathlib.Analysis.Convex.Hull
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

namespace SignalY.VolumeAffineOrbit
open Matrix Set MeasureTheory
open scoped BigOperators
noncomputable section

abbrev Z (d : ℕ) := Fin d → ℤ
abbrev R (d : ℕ) := Fin d → ℝ
abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℤ

def castPoint {d : ℕ} (x : Z d) : R d := fun i => x i
def castMat {d : ℕ} (M : Mat d) : Matrix (Fin d) (Fin d) ℝ :=
  M.map (Int.cast : ℤ → ℝ)

def intForward {d : ℕ} (M : Mat d) (t x : Z d) : Z d := M.mulVec x + t
def intBackward {d : ℕ} (N : Mat d) (t y : Z d) : Z d := N.mulVec (y - t)

def realForward {d : ℕ} (M : Mat d) (t : Z d) (x : R d) : R d :=
  (castMat M).mulVec x + castPoint t

def realAffine {d : ℕ} (M : Mat d) (t : Z d) : R d →ᵃ[ℝ] R d where
  toFun := realForward M t
  linear := Matrix.toLin' (castMat M)
  map_vadd' := by
    intro p v
    change (castMat M).mulVec (v+p) + castPoint t =
      (castMat M).mulVec v + ((castMat M).mulVec p + castPoint t)
    rw [mulVec_add, add_assoc]

theorem common_displacement {d : ℕ} (M : Mat d) (t a b : Z d) :
    intForward M t b - intForward M t a = M.mulVec (b-a) := by
  simp only [intForward, mulVec_sub]
  abel

theorem backward_forward {d : ℕ} (M N : Mat d) (hNM : N*M=1) (t x : Z d) :
    intBackward N t (intForward M t x) = x := by
  simp only [intBackward,intForward,add_sub_cancel_right]
  rw [mulVec_mulVec,hNM,one_mulVec]

theorem forward_backward {d : ℕ} (M N : Mat d) (hMN : M*N=1) (t y : Z d) :
    intForward M t (intBackward N t y) = y := by
  simp only [intForward,intBackward]
  rw [mulVec_mulVec,hMN,one_mulVec,sub_add_cancel]

theorem cast_forward {d : ℕ} (M : Mat d) (t x : Z d) :
    realForward M t (castPoint x) = castPoint (intForward M t x) := by
  ext i
  simp [realForward,castPoint,castMat,intForward,mulVec,dotProduct]

theorem cast_inverse_mat {d : ℕ} (M N : Mat d) (h : N*M=1) :
    castMat N * castMat M = 1 := by
  change N.map (Int.castRingHom ℝ) * M.map (Int.castRingHom ℝ) = 1
  rw [← Matrix.map_mul, h, Matrix.map_one] <;> simp

theorem real_injective {d : ℕ} (M N : Mat d) (hNM : N*M=1) (t : Z d) :
    Function.Injective (realForward M t) := by
  intro x y h
  have hm : (castMat M).mulVec x = (castMat M).mulVec y :=
    add_right_cancel h
  have hh := congrArg ((castMat N).mulVec) hm
  simpa only [mulVec_mulVec,cast_inverse_mat M N hNM,one_mulVec] using hh

theorem determinant_unit {d : ℕ} (M N : Mat d) (hMN : M*N=1) :
    |M.det| = 1 := by
  have h : M.det*N.det=1 := by rw [← det_mul,hMN,det_one]
  rcases Int.isUnit_iff.mp (IsUnit.of_mul_eq_one _ h) with h' | h' <;> rw [h'] <;> norm_num

theorem det_real_unit {d : ℕ} (M N : Mat d) (hMN : M*N=1) :
    |LinearMap.det (Matrix.toLin' (castMat M))| = 1 := by
  rw [LinearMap.det_toLin']
  have hcast : (castMat M).det = (M.det : ℝ) := by
    simpa [castMat,RingHom.mapMatrix_apply] using ((Int.castRingHom ℝ).map_det M).symm
  rw [hcast]
  exact_mod_cast determinant_unit M N hMN

def hull {d : ℕ} (P : Finset (Z d)) : Set (R d) :=
  convexHull ℝ (castPoint '' (P : Set (Z d)))

def moved {d : ℕ} (M : Mat d) (t : Z d) (P : Finset (Z d)) : Finset (Z d) :=
  P.image (intForward M t)

theorem moved_member {d : ℕ} (M N : Mat d) (hNM : N*M=1) (t : Z d)
    (P : Finset (Z d)) (x : Z d) :
    intForward M t x ∈ moved M t P ↔ x ∈ P := by
  constructor
  · intro h
    obtain ⟨z,hz,he⟩ := Finset.mem_image.mp h
    have hh := congrArg (intBackward N t) he
    rw [backward_forward M N hNM,backward_forward M N hNM] at hh
    exact hh ▸ hz
  · intro h
    exact Finset.mem_image.mpr ⟨x,h,rfl⟩

theorem hull_transport {d : ℕ} (M : Mat d) (t : Z d) (P : Finset (Z d)) :
    realForward M t '' hull P = hull (moved M t P) := by
  change (realAffine M t) '' hull P = _
  unfold hull
  rw [(realAffine M t).image_convexHull,← Set.image_comp]
  congr 1
  ext y
  simp only [Set.mem_image, Function.comp_apply,Finset.mem_coe,moved,Finset.mem_image]
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨intForward M t x,⟨x,hx,rfl⟩,(cast_forward M t x).symm⟩
  · rintro ⟨z,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨x,hx,cast_forward M t x⟩

theorem hull_reading {d : ℕ} (M N : Mat d) (hNM : N*M=1) (t : Z d)
    (P : Finset (Z d)) (x : Z d) :
    castPoint (intForward M t x) ∈ hull (moved M t P) ↔ castPoint x ∈ hull P := by
  rw [← hull_transport,← cast_forward]
  constructor
  · rintro ⟨y,hy,he⟩
    exact (real_injective M N hNM t he) ▸ hy
  · exact fun hx => ⟨castPoint x,hx,rfl⟩

def saturated {d : ℕ} (P : Finset (Z d)) : Prop :=
  ∀ x, x ∈ P ↔ castPoint x ∈ hull P

theorem saturated_transport {d : ℕ} (M N : Mat d) (hMN : M*N=1) (hNM : N*M=1)
    (t : Z d) (P : Finset (Z d)) :
    saturated (moved M t P) ↔ saturated P := by
  constructor
  · intro h x
    exact (moved_member M N hNM t P x).symm.trans
      ((h (intForward M t x)).trans (hull_reading M N hNM t P x))
  · intro h y
    let x := intBackward N t y
    have hy : intForward M t x = y := forward_backward M N hMN t y
    rw [← hy]
    exact (moved_member M N hNM t P x).trans
      ((h x).trans (hull_reading M N hNM t P x).symm)

def normVolume {d : ℕ} (P : Finset (Z d)) : ℝ :=
  (d.factorial : ℝ) * (volume (hull P)).toReal

/-- The translation cancels from Lebesgue measure; the unit determinant preserves scale. -/
theorem normVolume_transport {d : ℕ} (M N : Mat d) (hMN : M*N=1)
    (t : Z d) (P : Finset (Z d)) :
    normVolume (moved M t P) = normVolume P := by
  have himg : hull (moved M t P) = (castPoint t + ·) ''
      (Matrix.toLin' (castMat M) '' hull P) := by
    rw [← hull_transport]
    ext y
    simp only [Set.mem_image]
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact ⟨(castMat M).mulVec u,⟨u,hu,rfl⟩,add_comm _ _⟩
    · rintro ⟨_,⟨u,hu,rfl⟩,rfl⟩
      exact ⟨u,hu,add_comm _ _⟩
  unfold normVolume
  rw [himg,Set.image_add_left,measure_preimage_add,Measure.addHaar_image_linearMap,
    det_real_unit M N hMN]
  simp

/-- This is precisely the gate for a representative of an orbit in the catalog. -/
theorem class_gate {d v : ℕ} (M N : Mat d) (hMN : M*N=1) (hNM : N*M=1)
    (t : Z d) (P : Finset (Z d)) :
    (saturated (moved M t P) ∧ 0 < normVolume (moved M t P) ∧
      normVolume (moved M t P) ≤ v) ↔
    (saturated P ∧ 0 < normVolume P ∧ normVolume P ≤ v) := by
  rw [saturated_transport M N hMN hNM,normVolume_transport M N hMN]

/-- Every integral affine equivalence has the matrix/inverse witnesses above. -/
theorem affine_equiv_matrix {d : ℕ} (e : Z d ≃ᵃ[ℤ] Z d) :
    ∃ M N : Mat d, M*N=1 ∧ N*M=1 ∧ ∀ x, intForward M (e 0) x = e x := by
  let M : Mat d := LinearMap.toMatrix' e.linear.toLinearMap
  let N : Mat d := LinearMap.toMatrix' e.linear.symm.toLinearMap
  have hMN : M*N=1 := by
    change LinearMap.toMatrix' e.linear.toLinearMap *
      LinearMap.toMatrix' e.linear.symm.toLinearMap = 1
    rw [← LinearMap.toMatrix'_comp]
    have he : e.linear.toLinearMap.comp e.linear.symm.toLinearMap = LinearMap.id :=
      LinearMap.ext e.linear.apply_symm_apply
    rw [he,LinearMap.toMatrix'_id]
  have hNM : N*M=1 := by
    change LinearMap.toMatrix' e.linear.symm.toLinearMap *
      LinearMap.toMatrix' e.linear.toLinearMap = 1
    rw [← LinearMap.toMatrix'_comp]
    have he : e.linear.symm.toLinearMap.comp e.linear.toLinearMap = LinearMap.id :=
      LinearMap.ext e.linear.symm_apply_apply
    rw [he,LinearMap.toMatrix'_id]
  refine ⟨M,N,hMN,hNM,fun x => ?_⟩
  have hm : M.mulVec x = e.linear x := by
    change (Matrix.toLin' (LinearMap.toMatrix' e.linear.toLinearMap)) x = _
    rw [Matrix.toLin'_toMatrix']
    rfl
  have he : e x = e.linear x + e 0 := by simpa [vadd_eq_add] using e.map_vadd 0 x
  exact (congrArg (· + e 0) hm).trans he.symm

/-- Directly check the catalog's equivalence relation rather than assuming
that saturation and normalized volume descend to the quotient. -/
theorem catalog_equivalence_invariant {d : ℕ} (e : Z d ≃ᵃ[ℤ] Z d)
    (P Q : Finset (Z d)) (he : ∀ x, x ∈ P ↔ e x ∈ Q) :
    (saturated P ↔ saturated Q) ∧ normVolume P = normVolume Q := by
  obtain ⟨M,N,hMN,hNM,hmap⟩ := affine_equiv_matrix e
  have hQ : Q = moved M (e 0) P := by
    ext y
    constructor
    · intro hy
      refine Finset.mem_image.mpr ⟨e.symm y, (he _).mpr (by simpa using hy),?_⟩
      rw [hmap,e.apply_symm_apply]
    · intro hy
      obtain ⟨x,hx,heq⟩ := Finset.mem_image.mp hy
      rw [← heq,hmap]
      exact (he x).mp hx
  rw [hQ]
  exact ⟨(saturated_transport M N hMN hNM (e 0) P).symm,
    (normVolume_transport M N hMN (e 0) P).symm⟩

/-- The same equivalence used by the catalog: an integer affine bijection
of the entire lattice, carrying precisely the original finite sites. -/
def orbitSetoid (d : ℕ) : Setoid (Finset (Z d)) where
  r P Q := ∃ e : Z d ≃ᵃ[ℤ] Z d, ∀ x, x ∈ P ↔ e x ∈ Q
  iseqv := {
    refl := fun _ => ⟨AffineEquiv.refl ℤ _,fun _ => Iff.rfl⟩
    symm := by
      rintro P Q ⟨e,h⟩
      exact ⟨e.symm,fun x => by simpa using (h (e.symm x)).symm⟩
    trans := by
      rintro P Q T ⟨e,h⟩ ⟨f,k⟩
      exact ⟨e.trans f,fun x => (h x).trans (k (e x))⟩ }

abbrev Orbit (d : ℕ) := Quotient (orbitSetoid d)

def orbitVolume {d : ℕ} : Orbit d → ℝ :=
  Quotient.lift normVolume (by
    rintro P Q ⟨e,he⟩
    exact (catalog_equivalence_invariant e P Q he).2)

def orbitSaturated {d : ℕ} : Orbit d → Prop :=
  Quotient.lift saturated (by
    rintro P Q ⟨e,he⟩
    exact propext (catalog_equivalence_invariant e P Q he).1)

/-- Admission depends only on the equivalence class, not on which representative
of the orbit was supplied, and retains the actual volume cutoff. -/
theorem orbit_gate_exact {d v : ℕ} (c : Orbit d) :
    (∃ P : Finset (Z d), Quotient.mk (orbitSetoid d) P = c ∧
      saturated P ∧ 0 < normVolume P ∧ normVolume P ≤ v) ↔
    orbitSaturated c ∧ 0 < orbitVolume c ∧ orbitVolume c ≤ v := by
  induction c using Quotient.inductionOn with
  | h P =>
    change (∃ Q : Finset (Z d), Quotient.mk (orbitSetoid d) Q =
      Quotient.mk (orbitSetoid d) P ∧ saturated Q ∧
      0 < normVolume Q ∧ normVolume Q ≤ v) ↔
      saturated P ∧ 0 < normVolume P ∧ normVolume P ≤ v
    constructor
    · rintro ⟨Q,hQ,hs,hv,hcap⟩
      obtain ⟨e,he⟩ := Quotient.exact hQ
      have h := catalog_equivalence_invariant e Q P he
      exact ⟨h.1.mp hs,h.2 ▸ hv,h.2 ▸ hcap⟩
    · exact fun h => ⟨P,rfl,h⟩

/-- Each integer simplex's determinant mass is invariant under the same
unimodular chart. The sign may change, but absolute volume cannot. -/
theorem edge_determinant_mass {d : ℕ} (M N A : Mat d) (hMN : M*N=1) :
    |(M*A).det| = |A.det| := by
  rw [det_mul,abs_mul,determinant_unit M N hMN,one_mul]

/-- Replacing a column to read a barycentric coefficient transforms numerator
and denominator by the same determinant. The original ratio is recovered. -/
theorem determinant_ratio_recovery {d : ℕ} (M N A B : Mat d) (hMN : M*N=1) :
    ((M*B).det : ℝ) / ((M*A).det : ℝ) = (B.det : ℝ) / (A.det : ℝ) := by
  have hm : (M.det : ℝ) ≠ 0 := by
    intro h0
    have habs := det_real_unit M N hMN
    have hh : |(M.det : ℝ)| = 1 := by exact_mod_cast determinant_unit M N hMN
    rw [h0,abs_zero] at hh
    norm_num at hh
  simp only [det_mul, Int.cast_mul]
  exact mul_div_mul_left _ _ hm

end
end SignalY.VolumeAffineOrbit

#print axioms SignalY.VolumeAffineOrbit.common_displacement
#print axioms SignalY.VolumeAffineOrbit.backward_forward
#print axioms SignalY.VolumeAffineOrbit.forward_backward
#print axioms SignalY.VolumeAffineOrbit.cast_forward
#print axioms SignalY.VolumeAffineOrbit.cast_inverse_mat
#print axioms SignalY.VolumeAffineOrbit.real_injective
#print axioms SignalY.VolumeAffineOrbit.determinant_unit
#print axioms SignalY.VolumeAffineOrbit.det_real_unit
#print axioms SignalY.VolumeAffineOrbit.moved_member
#print axioms SignalY.VolumeAffineOrbit.hull_transport
#print axioms SignalY.VolumeAffineOrbit.hull_reading
#print axioms SignalY.VolumeAffineOrbit.saturated_transport
#print axioms SignalY.VolumeAffineOrbit.normVolume_transport
#print axioms SignalY.VolumeAffineOrbit.class_gate

#print axioms SignalY.VolumeAffineOrbit.affine_equiv_matrix
#print axioms SignalY.VolumeAffineOrbit.catalog_equivalence_invariant

#print axioms SignalY.VolumeAffineOrbit.orbit_gate_exact

#print axioms SignalY.VolumeAffineOrbit.edge_determinant_mass
#print axioms SignalY.VolumeAffineOrbit.determinant_ratio_recovery

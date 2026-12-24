import VolumeAffineOrbit
import VolumeTriangulation
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Set.Card

namespace SignalY.VolumeDiagonalFamily
open Set Matrix MeasureTheory
open scoped BigOperators ENNReal Classical
open SignalY.VolumeAffineOrbit
noncomputable section

/-- Positive dimension d+1: stretch only the first original basis vector. -/
def basisLength (d k : ℕ) (j : Fin (d+1)) : ℤ := if j = 0 then (k : ℤ) else 1

def vertices (d k : ℕ) : SignalY.VolumeTriangulation.Vertices (d+1) :=
  Fin.cons 0 (fun j => Pi.single j (basisLength d k j))

theorem diagonal_edge (d k : ℕ) :
    SignalY.VolumeTriangulation.edgeZ (vertices d k) = Matrix.diagonal (basisLength d k) := by
  ext i j
  by_cases h : i = j
  · subst h
    simp [SignalY.VolumeTriangulation.edgeZ,vertices]
  · simp [SignalY.VolumeTriangulation.edgeZ,vertices,h]

theorem diagonal_mass (d k : ℕ) :
    SignalY.VolumeTriangulation.detMass (vertices d k) = k := by
  rw [SignalY.VolumeTriangulation.detMass,diagonal_edge,Matrix.det_diagonal,Fin.prod_univ_succ]
  simp [basisLength]

def latticeBox (d k : ℕ) : Finset (Z (d+1)) :=
  Fintype.piFinset fun _ : Fin (d+1) => Finset.Icc (0:ℤ) (k:ℤ)

def sites (d k : ℕ) : Finset (Z (d+1)) :=
  (latticeBox d k).filter fun z =>
    castPoint z ∈ SignalY.VolumeTriangulation.simplex (vertices d k)

/-- The real hull is contained in the witnessed finite coordinate box. -/
theorem simplex_box (d k : ℕ) (hk : 0 < k) :
    SignalY.VolumeTriangulation.simplex (vertices d k) ⊆
      {x : R (d+1) | ∀ i, x i ∈ Icc (0:ℝ) (k:ℝ)} := by
  unfold SignalY.VolumeTriangulation.simplex
  apply convexHull_min
  · rintro x ⟨j,rfl⟩
    refine Fin.cases ?_ (fun j => ?_) j
    · intro i
      simp [vertices,SignalY.VolumeTriangulation.castPoint]
    · intro i
      have h1 : 1 ≤ k := hk
      by_cases hij : i = j
      · subst hij
        by_cases hj : i = 0 <;>
          simp [vertices,basisLength,hj,SignalY.VolumeTriangulation.castPoint]
        exact h1
      · simp [vertices,SignalY.VolumeTriangulation.castPoint,hij]
  · have hbox : {x : R (d+1) | ∀ i, x i ∈ Icc (0:ℝ) (k:ℝ)} =
        Icc (0 : R (d+1)) (fun _ => (k:ℝ)) := by
      ext x
      constructor
      · intro h
        exact ⟨fun i => (h i).1,fun i => (h i).2⟩
      · intro h i
        exact ⟨h.1 i,h.2 i⟩
    rw [hbox]
    exact convex_Icc _ _

/-- Every lattice point of the real simplex is in this finite exact saturation. -/
theorem sites_iff (d k : ℕ) (hk : 0 < k) (x : Z (d+1)) :
    x ∈ sites d k ↔ castPoint x ∈ SignalY.VolumeTriangulation.simplex (vertices d k) := by
  rw [sites,Finset.mem_filter]
  constructor
  · exact And.right
  · intro hx
    refine ⟨?_,hx⟩
    rw [latticeBox,Fintype.mem_piFinset]
    intro i
    have hi := simplex_box d k hk hx i
    change 0 ≤ (x i : ℝ) ∧ (x i : ℝ) ≤ (k : ℝ) at hi
    exact Finset.mem_Icc.mpr ⟨by exact_mod_cast hi.1,by exact_mod_cast hi.2⟩

/-- The finite saturated site set generates precisely the original simplex. -/
theorem sites_hull (d k : ℕ) (hk : 0 < k) :
    hull (sites d k) = SignalY.VolumeTriangulation.simplex (vertices d k) := by
  unfold hull
  apply Subset.antisymm
  · apply convexHull_min _ (convex_convexHull ℝ _)
    rintro x ⟨z,hz,rfl⟩
    exact (sites_iff d k hk z).mp hz
  · unfold SignalY.VolumeTriangulation.simplex
    apply convexHull_mono
    rintro x ⟨j,rfl⟩
    refine ⟨vertices d k j,?_,rfl⟩
    exact (sites_iff d k hk _).mpr (subset_convexHull ℝ _ ⟨j,rfl⟩)

theorem sites_saturated (d k : ℕ) (hk : 0 < k) : saturated (sites d k) := by
  intro x
  rw [sites_hull d k hk]
  exact sites_iff d k hk x

theorem normalized_mass (d k : ℕ) (hk : 0 < k)
    (hs : SignalY.VolumeTriangulation.StandardMass (d+1)) :
    normVolume (sites d k) = (k:ℝ) := by
  unfold normVolume
  rw [sites_hull d k hk]
  change SignalY.VolumeTriangulation.normVolume _ = _
  rw [SignalY.VolumeTriangulation.simplex_normalized_mass hs,diagonal_mass]

theorem ordinary_volume (d k : ℕ) (hk : 0 < k)
    (hs : SignalY.VolumeTriangulation.StandardMass (d+1)) :
    (volume (hull (sites d k))).toReal = (k:ℝ)/((d+1).factorial:ℝ) := by
  have h := normalized_mass d k hk hs
  unfold normVolume at h
  apply (eq_div_iff (by positivity : ((d+1).factorial:ℝ) ≠ 0)).mpr
  simpa [mul_comm] using h

def diagonalOrbit (d k : ℕ) : Orbit (d+1) :=
  Quotient.mk (orbitSetoid (d+1)) (sites d k)

theorem orbit_mass (d k : ℕ) (hk : 0 < k)
    (hs : SignalY.VolumeTriangulation.StandardMass (d+1)) :
    orbitVolume (diagonalOrbit d k) = (k:ℝ) :=
  normalized_mass d k hk hs

/-- Different original determinant masses cannot be the same integral-affine class. -/
theorem distinct_orbits (d : ℕ) {k l : ℕ} (hk : 0 < k) (hl : 0 < l)
    (hs : SignalY.VolumeTriangulation.StandardMass (d+1)) :
    diagonalOrbit d k = diagonalOrbit d l ↔ k = l := by
  constructor
  · intro h
    have hh := congrArg orbitVolume h
    rw [orbit_mass d k hk hs,orbit_mass d l hl hs] at hh
    exact_mod_cast hh
  · intro h
    rw [h]

def admittedOrbits (d v : ℕ) : Set (Orbit d) :=
  {c | orbitSaturated c ∧ 0 < orbitVolume c ∧ orbitVolume c ≤ (v:ℝ)}

theorem admitted_diagonal (d k v : ℕ) (hk : 0 < k) (hv : k ≤ v)
    (hs : SignalY.VolumeTriangulation.StandardMass (d+1)) :
    diagonalOrbit d k ∈ admittedOrbits (d+1) v := by
  change saturated (sites d k) ∧ 0 < orbitVolume (diagonalOrbit d k) ∧
    orbitVolume (diagonalOrbit d k) ≤ (v:ℝ)
  rw [orbit_mass d k hk hs]
  exact ⟨sites_saturated d k hk,by exact_mod_cast hk,by exact_mod_cast hv⟩

/-- Every integer k from 1 through v produces a distinct admitted orbit. -/
theorem orbit_family (d v : ℕ) (hs : SignalY.VolumeTriangulation.StandardMass (d+1)) :
    ∃ f : Fin v → Orbit (d+1), Function.Injective f ∧
      ∀ i, f i ∈ admittedOrbits (d+1) v := by
  refine ⟨fun i => diagonalOrbit d (i.val+1),?_,?_⟩
  · intro i j h
    apply Fin.ext
    have he := (distinct_orbits d (by omega : 0 < i.val+1) (by omega : 0 < j.val+1) hs).mp h
    omega
  · intro i
    exact admitted_diagonal d (i.val+1) v (by omega) (by omega) hs

/-- Finite counting uses finiteness, as checked separately by the full catalog. -/
theorem orbit_count_lower (d v : ℕ) (hs : SignalY.VolumeTriangulation.StandardMass (d+1))
    (hf : (admittedOrbits (d+1) v).Finite) :
    v ≤ (admittedOrbits (d+1) v).ncard := by
  obtain ⟨f,hinj,hmem⟩ := orbit_family d v hs
  have hr : Set.range f ⊆ admittedOrbits (d+1) v := by rintro _ ⟨i,rfl⟩; exact hmem i
  have hc := Set.ncard_range_of_injective hinj
  exact (by simpa using hc.symm : v = (Set.range f).ncard).le.trans (Set.ncard_le_ncard hr hf)

def ordinaryCutoff (d : ℕ) (B : ℝ) : ℕ := ⌊(d.factorial:ℝ)*B⌋₊

theorem ordinary_gate (d k : ℕ) (B : ℝ) (hB : 0 ≤ B)
    (hk : 0 < k) (hcap : k ≤ ordinaryCutoff (d+1) B)
    (hs : SignalY.VolumeTriangulation.StandardMass (d+1)) :
    (volume (hull (sites d k))).toReal ≤ B := by
  rw [ordinary_volume d k hk hs]
  apply (div_le_iff₀ (by positivity)).mpr
  have h := (Nat.le_floor_iff (show 0 ≤ ((d+1).factorial:ℝ)*B by positivity)).mp hcap
  simpa [mul_comm] using h

theorem ordinary_count_lower (d : ℕ) (B : ℝ)
    (hs : SignalY.VolumeTriangulation.StandardMass (d+1))
    (hf : (admittedOrbits (d+1) (ordinaryCutoff (d+1) B)).Finite) :
    ordinaryCutoff (d+1) B ≤ (admittedOrbits (d+1) (ordinaryCutoff (d+1) B)).ncard :=
  orbit_count_lower d _ hs hf

/-- The actual ordinary-volume gate uses the real cutoff, not an assumption
that the fixed-normalized-volume asymptotic is uniform. -/
def ordinaryOrbits (d : ℕ) (B : ℝ) : Set (Orbit d) :=
  {c | orbitSaturated c ∧ 0 < orbitVolume c ∧
    orbitVolume c ≤ (d.factorial : ℝ)*B}

theorem cutoff_exact (d : ℕ) (B : ℝ) (hB : 0 ≤ B) :
    (ordinaryCutoff d B : ℝ) ≤ (d.factorial : ℝ)*B ∧
      (d.factorial : ℝ)*B < (ordinaryCutoff d B : ℝ)+1 := by
  unfold ordinaryCutoff
  exact ⟨Nat.floor_le (by positivity),Nat.lt_floor_add_one _⟩

theorem ordinary_family (d : ℕ) (B : ℝ) (hB : 0 ≤ B)
    (hs : SignalY.VolumeTriangulation.StandardMass (d+1)) :
    ∃ f : Fin (ordinaryCutoff (d+1) B) → Orbit (d+1),
      Function.Injective f ∧ ∀ i, f i ∈ ordinaryOrbits (d+1) B := by
  obtain ⟨f,hinj,hmem⟩ := orbit_family d (ordinaryCutoff (d+1) B) hs
  refine ⟨f,hinj,fun i => ?_⟩
  have h := hmem i
  exact ⟨h.1,h.2.1,h.2.2.trans (cutoff_exact (d+1) B hB).1⟩

theorem ordinary_orbit_count (d : ℕ) (B : ℝ) (hB : 0 ≤ B)
    (hs : SignalY.VolumeTriangulation.StandardMass (d+1))
    (hf : (ordinaryOrbits (d+1) B).Finite) :
    ordinaryCutoff (d+1) B ≤ (ordinaryOrbits (d+1) B).ncard := by
  obtain ⟨f,hinj,hmem⟩ := ordinary_family d B hB hs
  have hr : Set.range f ⊆ ordinaryOrbits (d+1) B := by
    rintro _ ⟨i,rfl⟩
    exact hmem i
  have hc := Set.ncard_range_of_injective hinj
  exact (by simpa using hc.symm : ordinaryCutoff (d+1) B = (Set.range f).ncard).le.trans
    (Set.ncard_le_ncard hr hf)

/-- Use the known finite integer-cap catalog to bound the real cutoff orbit set. -/
theorem ordinary_finite_from_integer_caps (d : ℕ) (B : ℝ)
    (hfinite : ∀ v : ℕ, 0 < v → (admittedOrbits d v).Finite) :
    (ordinaryOrbits d B).Finite := by
  let n := ⌈(d.factorial:ℝ)*B⌉₊
  apply (hfinite (n+1) (by omega)).subset
  intro c hc
  refine ⟨hc.1,hc.2.1,?_⟩
  exact hc.2.2.trans ((Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ n))

end
end SignalY.VolumeDiagonalFamily

#print axioms SignalY.VolumeDiagonalFamily.diagonal_edge
#print axioms SignalY.VolumeDiagonalFamily.diagonal_mass
#print axioms SignalY.VolumeDiagonalFamily.simplex_box
#print axioms SignalY.VolumeDiagonalFamily.sites_iff
#print axioms SignalY.VolumeDiagonalFamily.sites_hull
#print axioms SignalY.VolumeDiagonalFamily.sites_saturated
#print axioms SignalY.VolumeDiagonalFamily.normalized_mass
#print axioms SignalY.VolumeDiagonalFamily.ordinary_volume
#print axioms SignalY.VolumeDiagonalFamily.orbit_mass
#print axioms SignalY.VolumeDiagonalFamily.distinct_orbits
#print axioms SignalY.VolumeDiagonalFamily.admitted_diagonal
#print axioms SignalY.VolumeDiagonalFamily.orbit_family
#print axioms SignalY.VolumeDiagonalFamily.orbit_count_lower
#print axioms SignalY.VolumeDiagonalFamily.ordinary_gate
#print axioms SignalY.VolumeDiagonalFamily.ordinary_count_lower

#print axioms SignalY.VolumeDiagonalFamily.cutoff_exact
#print axioms SignalY.VolumeDiagonalFamily.ordinary_family
#print axioms SignalY.VolumeDiagonalFamily.ordinary_orbit_count

#print axioms SignalY.VolumeDiagonalFamily.ordinary_finite_from_integer_caps

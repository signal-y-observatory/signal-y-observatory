import Cell24ChainRecovery
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Topology
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Pi.Interval
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Exact comparison with the 24-root construction in the pinned
MO-445559 catalog proof by @marcusbuffett. The transformed lattice,
not only the Euclidean shape, is retained. -/
namespace SignalY.Cell24LatticeChart
open Set
abbrev Z4 := Fin 4 → ℤ
abbrev R4 := Fin 4 → ℝ

def liftZ (z : Z4) : R4 := fun i => z i
def T {R : Type*} [Ring R] (z : Fin 4 → R) (i : Fin 4) : R :=
  if i=3 then z 3 else 2*z i+z 3

def catalogVerts : Finset Z4 := [
  ![-2,-1,-1,2], ![-1,-2,-1,2], ![-1,-1,-2,2], ![-1,-1,0,0],
  ![-1,-1,0,2], ![-1,0,-1,0], ![-1,0,-1,2], ![-1,0,0,0],
  ![-1,0,1,0], ![-1,1,0,0], ![0,-1,-1,0], ![0,-1,-1,2],
  ![0,-1,0,0], ![0,-1,1,0], ![0,0,-1,0], ![0,0,0,-1],
  ![0,0,0,1], ![0,0,1,0], ![0,1,-1,0], ![0,1,0,0],
  ![0,1,1,-2], ![0,1,1,0], ![1,-1,0,0], ![1,0,-1,0],
  ![1,0,0,0], ![1,0,1,-2], ![1,0,1,0], ![1,1,0,-2],
  ![1,1,0,0], ![1,1,2,-2], ![1,2,1,-2], ![2,1,1,-2]].toFinset

def listAsZ (v : List ℤ) : Z4 := fun i => v[i.val]!
def existingShell : Finset Z4 :=
  (SignalY.Cell24ChainRecovery.vertices4.map listAsZ).toFinset

def extras : Finset Z4 :=
  [![-2,0,0,0],![2,0,0,0],![0,-2,0,0],![0,2,0,0],
    ![0,0,-2,0],![0,0,2,0],![-1,-1,-1,-1],![1,1,1,1]].toFinset

def sameParity (v : Z4) : Prop :=
  ∀ i, (v i-v 3) % 2 = 0

instance (z : Z4) : Decidable (sameParity z) := by
  unfold sameParity; infer_instance

def inverseT (v : Z4) : Z4 :=
  fun i => if i=3 then v 3 else (v i-v 3)/2

theorem T_sub (x y : Z4) : T (y-x) = T y-T x := by
  funext i
  by_cases hi : i=3 <;> simp [T,hi,Pi.sub_apply]
  all_goals ring

theorem T_sameParity (z : Z4) : sameParity (T z) := by
  intro i
  by_cases hi : i=3 <;> simp [T,hi]

theorem inverseT_T (z : Z4) : inverseT (T z) = z := by
  funext i
  by_cases hi : i=3
  · subst i; simp [T,inverseT]
  · simp [T,inverseT,hi]

theorem T_inverseT (v : Z4) (hv : sameParity v) : T (inverseT v) = v := by
  funext i
  by_cases hi : i=3
  · subst i; simp [T,inverseT]
  · have hm := hv i
    simp [T,inverseT,hi]
    omega

theorem T_lattice_exact (v : Z4) : v ∈ Set.range (T (R:=ℤ)) ↔ sameParity v := by
  constructor
  · rintro ⟨z,rfl⟩; exact T_sameParity z
  · intro h; exact ⟨inverseT v,T_inverseT v h⟩

theorem T_injective : Function.Injective (T (R:=ℤ)) := by
  intro x y h
  have h' := congrArg inverseT h
  simpa only [inverseT_T] using h'

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem shell_and_extra_counts :
    catalogVerts.card = 32 ∧ existingShell.card = 24 ∧ extras.card = 8 ∧
    Disjoint existingShell extras := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem transformed_generator_set :
    catalogVerts.image (T (R:=ℤ)) = existingShell ∪ extras := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
/-- Every one of the eight auxiliary generators is a midpoint of two
actual existing 24-cell sites. -/
theorem extra_midpoint_witness :
    ∀ z ∈ extras, ∃ u ∈ existingShell, ∃ v ∈ existingShell,
      ∀ i : Fin 4, 2*z i = u i+v i := by decide

theorem extra_in_shell_hull (z : Z4) (hz : z ∈ extras) :
    liftZ z ∈ convexHull ℝ (liftZ '' (existingShell : Set Z4)) := by
  obtain ⟨u,hu,v,hv,hmid⟩ := extra_midpoint_witness z hz
  let F := convexHull ℝ (liftZ '' (existingShell : Set Z4))
  have hu' : liftZ u ∈ F := subset_convexHull ℝ _ ⟨u,hu,rfl⟩
  have hv' : liftZ v ∈ F := subset_convexHull ℝ _ ⟨v,hv,rfl⟩
  have hc := (convex_convexHull ℝ (liftZ '' (existingShell : Set Z4))) hu' hv'
    (a := (1/2:ℝ)) (b := (1/2:ℝ)) (by norm_num) (by norm_num) (by norm_num)
  have he : liftZ z = (1/2:ℝ) • liftZ u+(1/2:ℝ) • liftZ v := by
    funext i
    have hh : (2:ℝ)*(z i:ℝ) = (u i:ℝ)+(v i:ℝ) := by exact_mod_cast hmid i
    simp [liftZ,Pi.smul_apply,smul_eq_mul]
    linarith
  rw [he]
  exact hc

theorem transformed_hull_equals_shell :
    convexHull ℝ (liftZ '' (catalogVerts.image (T (R:=ℤ)) : Set Z4)) =
      convexHull ℝ (liftZ '' (existingShell : Set Z4)) := by
  rw [transformed_generator_set]
  apply le_antisymm
  · apply convexHull_min _ (convex_convexHull ℝ _)
    rintro _ ⟨z,hz,rfl⟩
    change z ∈ existingShell ∪ extras at hz
    rcases Finset.mem_union.mp hz with hs|he
    · exact subset_convexHull ℝ _ ⟨z,hs,rfl⟩
    · exact extra_in_shell_hull z he
  · apply convexHull_mono
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨z,Finset.mem_union_left extras hz,rfl⟩

def TLinear : R4 →ₗ[ℝ] R4 where
  toFun := T
  map_add' x y := by
    funext i
    by_cases h : i=3 <;> simp [T,h,Pi.add_apply]
    all_goals ring
  map_smul' a x := by
    funext i
    by_cases h : i=3 <;> simp [T,h,Pi.smul_apply,smul_eq_mul]
    all_goals ring

theorem TLinear_lift (z : Z4) : TLinear (liftZ z) = liftZ (T z) := by
  funext i
  by_cases h : i=3 <;> simp [TLinear,T,liftZ,h]

theorem TLinear_injective : Function.Injective TLinear := by
  intro x y h
  have hlast := congrFun h 3
  have h3 : x 3 = y 3 := by simpa [TLinear,T] using hlast
  funext i
  by_cases hi : i=3
  · subst i; exact h3
  · have hv := congrFun h i
    simp [TLinear,T,hi] at hv
    linarith

theorem TLinear_catalog_hull :
    TLinear '' convexHull ℝ (liftZ '' (catalogVerts : Set Z4)) =
      convexHull ℝ (liftZ '' (existingShell : Set Z4)) := by
  rw [TLinear.image_convexHull,← transformed_hull_equals_shell]
  congr 1
  ext x
  constructor
  · rintro ⟨y,⟨z,hz,rfl⟩,rfl⟩
    rw [TLinear_lift]
    exact ⟨T z,Finset.mem_image.mpr ⟨z,hz,rfl⟩,rfl⟩
  · rintro ⟨v,hv,rfl⟩
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hv
    exact ⟨liftZ z,⟨z,hz,rfl⟩,TLinear_lift z⟩

/-- Candidate integer readings on the parity lattice, not just the
32 generators of the submitted certificate. -/
noncomputable def shellLatticeCandidates : Finset Z4 :=
  (Finset.Icc (fun _ => -2) (fun _ => 2)).filter
    (fun z : Z4 => sameParity z ∧ ∑ i, |z i| ≤ 4)

/-- Explicit recoverable midpoint witnesses for the remaining 25 lattice readings. -/
def midpointTable : List (Z4 × Z4 × Z4) := [
  (![-2,0,0,0],![-2,-2,0,0],![-2,2,0,0]),
  (![-1,-1,-1,-1],![-2,-2,0,0],![0,0,-2,-2]),
  (![-1,-1,-1,1],![-2,-2,0,0],![0,0,-2,2]),
  (![-1,-1,1,-1],![-2,-2,0,0],![0,0,2,-2]),
  (![-1,-1,1,1],![-2,-2,0,0],![0,0,2,2]),
  (![-1,1,-1,-1],![-2,0,-2,0],![0,2,0,-2]),
  (![-1,1,-1,1],![-2,0,-2,0],![0,2,0,2]),
  (![-1,1,1,-1],![-2,0,0,-2],![0,2,2,0]),
  (![-1,1,1,1],![-2,0,0,2],![0,2,2,0]),
  (![0,-2,0,0],![-2,-2,0,0],![2,-2,0,0]),
  (![0,0,-2,0],![-2,0,-2,0],![2,0,-2,0]),
  (![0,0,0,-2],![-2,0,0,-2],![2,0,0,-2]),
  (![0,0,0,0],![-2,-2,0,0],![2,2,0,0]),
  (![0,0,0,2],![-2,0,0,2],![2,0,0,2]),
  (![0,0,2,0],![-2,0,2,0],![2,0,2,0]),
  (![0,2,0,0],![-2,2,0,0],![2,2,0,0]),
  (![1,-1,-1,-1],![0,-2,-2,0],![2,0,0,-2]),
  (![1,-1,-1,1],![0,-2,-2,0],![2,0,0,2]),
  (![1,-1,1,-1],![0,-2,0,-2],![2,0,2,0]),
  (![1,-1,1,1],![0,-2,0,2],![2,0,2,0]),
  (![1,1,-1,-1],![0,0,-2,-2],![2,2,0,0]),
  (![1,1,-1,1],![0,0,-2,2],![2,2,0,0]),
  (![1,1,1,-1],![0,0,2,-2],![2,2,0,0]),
  (![1,1,1,1],![0,0,2,2],![2,2,0,0]),
  (![2,0,0,0],![2,-2,0,0],![2,2,0,0])]

def midpointReadings : Finset Z4 := (midpointTable.map Prod.fst).toFinset

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem shell_lattice_candidate_count :
    shellLatticeCandidates.card = 49 ∧
      shellLatticeCandidates = existingShell ∪ midpointReadings := by decide

set_option maxRecDepth 100000 in
theorem midpoint_table_valid :
    ∀ t ∈ midpointTable, t.2.1 ∈ existingShell ∧ t.2.2 ∈ existingShell ∧
      ∀ i : Fin 4, 2*t.1 i = t.2.1 i+t.2.2 i := by decide

theorem every_lattice_candidate_recovered (z : Z4) (hz : z ∈ shellLatticeCandidates) :
    liftZ z ∈ convexHull ℝ (liftZ '' (existingShell : Set Z4)) := by
  rw [shell_lattice_candidate_count.2] at hz
  rcases Finset.mem_union.mp hz with hroot|hz
  · exact subset_convexHull ℝ _ ⟨z,hroot,rfl⟩
  unfold midpointReadings at hz
  have hlist := List.mem_toFinset.mp hz
  obtain ⟨⟨p,u,v⟩,ht,rfl⟩ := List.mem_map.mp hlist
  obtain ⟨hu,hv,hsum⟩ := midpoint_table_valid (p,u,v) ht
  let F := convexHull ℝ (liftZ '' (existingShell : Set Z4))
  have hu' : liftZ u ∈ F := subset_convexHull ℝ _ ⟨u,hu,rfl⟩
  have hv' : liftZ v ∈ F := subset_convexHull ℝ _ ⟨v,hv,rfl⟩
  have hc := (convex_convexHull ℝ (liftZ '' (existingShell : Set Z4))) hu' hv'
    (a := (1/2:ℝ)) (b := (1/2:ℝ)) (by norm_num) (by norm_num) (by norm_num)
  have he' : liftZ p = (1/2:ℝ) • liftZ u+(1/2:ℝ) • liftZ v := by
    funext i
    have hh : (2:ℝ)*(p i:ℝ) = (u i:ℝ)+(v i:ℝ) := by exact_mod_cast hsum i
    simp [liftZ,Pi.smul_apply,smul_eq_mul]
    linarith
  rw [he']
  exact hc

def shellBounds (x : R4) : Prop :=
  (∀ i, |x i| ≤ 2) ∧ ∑ i, |x i| ≤ 4

theorem shell_bounds_convex : Convex ℝ {x : R4 | shellBounds x} := by
  intro u hu v hv a b ha hb hab
  change shellBounds u at hu
  change shellBounds v at hv
  change shellBounds (a • u+b • v)
  have hh (i : Fin 4) : |(a • u+b • v) i| ≤ a*|u i|+b*|v i| := by
    simpa [Pi.add_apply,Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb]
      using abs_add_le (a*u i) (b*v i)
  constructor
  · intro i
    exact (hh i).trans (by nlinarith [mul_le_mul_of_nonneg_left (hu.1 i) ha,
      mul_le_mul_of_nonneg_left (hv.1 i) hb])
  · have he := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hh i)
    rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum] at he
    exact he.trans (by nlinarith [mul_le_mul_of_nonneg_left hu.2 ha,
      mul_le_mul_of_nonneg_left hv.2 hb])

theorem shell_hull_bound (x : R4) (hx : x ∈ convexHull ℝ (liftZ '' (existingShell : Set Z4))) :
    shellBounds x := by
  apply (convexHull_min _ shell_bounds_convex) hx
  rintro _ ⟨z,hz,rfl⟩
  have he : ∀ z ∈ existingShell, (∀ i, |z i| ≤ 2) ∧ ∑ i, |z i| ≤ 4 := by decide
  obtain ⟨h1,h2⟩ := he z hz
  change (∀ i, |(z i:ℝ)| ≤ 2) ∧ ∑ i, |(z i:ℝ)| ≤ 4
  exact ⟨fun i => by exact_mod_cast h1 i,by exact_mod_cast h2⟩

theorem shell_lattice_membership_iff (z : Z4) :
    (sameParity z ∧ liftZ z ∈ convexHull ℝ (liftZ '' (existingShell : Set Z4))) ↔
      z ∈ shellLatticeCandidates := by
  constructor
  · rintro ⟨hpar,hz⟩
    obtain ⟨h1,h2⟩ := shell_hull_bound (liftZ z) hz
    have hh (i : Fin 4) : |z i| ≤ 2 := by
      have h : |(z i:ℝ)| ≤ 2 := h1 i
      exact_mod_cast h
    unfold shellLatticeCandidates
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_Icc.mpr ⟨fun i => (abs_le.mp (hh i)).1,fun i => (abs_le.mp (hh i)).2⟩,
      hpar,?_⟩
    change ∑ i, |(z i:ℝ)| ≤ 4 at h2
    exact_mod_cast h2
  · intro hz
    have hz' := hz
    unfold shellLatticeCandidates at hz'
    exact ⟨(Finset.mem_filter.mp hz').2.1,every_lattice_candidate_recovered z hz⟩

/-- The geometric chart is not a unimodular map onto the ambient integer
lattice: its image misses integer readings of mixed parity. -/
theorem T_not_surjective : ¬ Function.Surjective (T (R:=ℤ)) := by
  intro h
  obtain ⟨z,hz⟩ := h ![1,0,0,0]
  have hpar := T_sameParity z
  rw [hz] at hpar
  have h0 := hpar 0
  change ((1:ℤ)-0)%2 = 0 at h0
  norm_num at h0

#print axioms T_sub
#print axioms T_sameParity
#print axioms inverseT_T
#print axioms T_inverseT
#print axioms T_lattice_exact
#print axioms T_injective
#print axioms shell_and_extra_counts
#print axioms transformed_generator_set
#print axioms extra_midpoint_witness
#print axioms extra_in_shell_hull
#print axioms transformed_hull_equals_shell
#print axioms TLinear_lift
#print axioms TLinear_injective
#print axioms TLinear_catalog_hull
#print axioms shell_lattice_candidate_count
#print axioms midpoint_table_valid
#print axioms every_lattice_candidate_recovered
#print axioms shell_bounds_convex
#print axioms shell_hull_bound
#print axioms shell_lattice_membership_iff
#print axioms T_not_surjective
end SignalY.Cell24LatticeChart

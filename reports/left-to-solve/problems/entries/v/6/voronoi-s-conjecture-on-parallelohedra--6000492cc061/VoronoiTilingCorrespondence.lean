import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Convex.Hull
import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Tactic.Abel

/-!
Two catalog statements of Voronoi's conjecture, with their actual hypotheses.
The Venkov--McMullen retiling statement (the catalog R1.H1) is an explicit
input. The checked comparison does not assert the open Voronoi conjecture.
-/
namespace SignalY.Voronoi
open Set

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev LatticeBasis (d : ℕ) := Module.Basis (Fin d) ℝ (E d)

def lattice {d : ℕ} (b : LatticeBasis d) : Set (E d) :=
  Submodule.span ℤ (range b)

def translated {d : ℕ} (t : E d) (P : Set (E d)) : Set (E d) :=
  (fun x => t + x) '' P

/-- The general translational-tiling encoding. -/
def Tiling {d : ℕ} (P T : Set (E d)) : Prop :=
  (⋃ t ∈ T, translated t P) = univ ∧
    ∀ t ∈ T, ∀ u ∈ T, t ≠ u →
      Disjoint (interior (translated t P)) (interior (translated u P))

/-- The coverage/interior encoding used by the lattice statement. -/
def CoverWitness {d : ℕ} (P T : Set (E d)) : Prop :=
  (∀ x, ∃ t ∈ T, x - t ∈ P) ∧
    ∀ t ∈ T, ∀ u ∈ T, t ≠ u →
      Disjoint (translated t (interior P)) (translated u (interior P))

theorem translate_interior {d : ℕ} (P : Set (E d)) (t : E d) :
    translated t (interior P) = interior (translated t P) :=
  (Homeomorph.addLeft t).image_interior P

theorem cover_iff {d : ℕ} (P T : Set (E d)) :
    (⋃ t ∈ T, translated t P) = univ ↔ ∀ x, ∃ t ∈ T, x - t ∈ P := by
  constructor
  · intro h x
    have hx : x ∈ ⋃ t ∈ T, translated t P := by rw [h]; trivial
    obtain ⟨t, ht, y, hy, rfl⟩ := mem_iUnion₂.mp hx
    exact ⟨t, ht, by simpa only [add_sub_cancel_left] using hy⟩
  · intro h
    ext x
    simp only [mem_univ, iff_true]
    obtain ⟨t, ht, hx⟩ := h x
    exact mem_iUnion₂.mpr ⟨t, ht, x-t, hx, by abel⟩

theorem tiling_iff_witness {d : ℕ} (P T : Set (E d)) :
    Tiling P T ↔ CoverWitness P T := by
  unfold Tiling CoverWitness
  simp only [cover_iff, translate_interior]

theorem shift_translate {d : ℕ} (P : Set (E d)) (a t : E d) :
    translated (t - a) P = (Homeomorph.addLeft (-a)) '' translated t P := by
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨t+p, ⟨p, hp, rfl⟩, by change -a + (t+p) = t-a+p; abel⟩
  · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    exact ⟨p, hp, by change t-a+p = -a+(t+p); abel⟩

/-- A common shift changes the translation address, not the tile. -/
theorem normalize {d : ℕ} {P T : Set (E d)} (h : Tiling P T) :
    ∃ U : Set (E d), 0 ∈ U ∧ Tiling P U := by
  have hw := (tiling_iff_witness P T).mp h
  obtain ⟨a, ha, _⟩ := hw.1 0
  let U := (fun t : E d => t-a) '' T
  refine ⟨U, ⟨a, ha, sub_self a⟩, (tiling_iff_witness P U).mpr ⟨?_, ?_⟩⟩
  · intro x
    obtain ⟨t, ht, hxt⟩ := hw.1 (x+a)
    refine ⟨t-a, ⟨t, ht, rfl⟩, ?_⟩
    have heq : x-(t-a) = x+a-t := by abel
    rwa [heq]
  · rintro _ ⟨t, ht, rfl⟩ _ ⟨u, hu, rfl⟩ hne
    have htne : t ≠ u := fun e => hne (congrArg (fun z : E d => z-a) e)
    rw [shift_translate, shift_translate]
    exact disjoint_image_of_injective (Homeomorph.addLeft (-a)).injective
      (hw.2 t ht u hu htne)

/-- The first catalog's literal parallelohedron hypotheses. -/
def Parallelohedron {d : ℕ} (P : Set (E d)) : Prop :=
  (∃ F : Finset (E d), P = convexHull ℝ (F : Set (E d))) ∧
    (interior P).Nonempty ∧ ∃ b : LatticeBasis d, CoverWitness P (lattice b)

/-- The common target, retaining an actual affine map and lattice basis. -/
def AffinelyVoronoi {d : ℕ} (P : Set (E d)) : Prop :=
  ∃ (A : E d ≃ᵃ[ℝ] E d) (b : LatticeBasis d),
    A '' P = {x | ∀ v ∈ lattice b, ‖x‖ ≤ ‖x-v‖}

def LatticeConjecture (d : ℕ) : Prop :=
  ∀ P : Set (E d), Parallelohedron P → AffinelyVoronoi P

def GeneralConjecture (d : ℕ) : Prop :=
  ∀ F : Finset (E d), let P := convexHull ℝ (F : Set (E d))
    (interior P).Nonempty → (∃ T, Tiling P T) → AffinelyVoronoi P

/-- The external catalog reduction R1.H1, with its hypotheses exposed. -/
def Retile (d : ℕ) : Prop :=
  ∀ F : Finset (E d), let P := convexHull ℝ (F : Set (E d))
    (interior P).Nonempty → (∃ T, 0 ∈ T ∧ Tiling P T) →
      ∃ b : LatticeBasis d, Tiling P (lattice b)

theorem lattice_is_general {d : ℕ} {P : Set (E d)} (hp : Parallelohedron P) :
    ∃ F : Finset (E d), P = convexHull ℝ (F : Set (E d)) ∧
      (interior P).Nonempty ∧ ∃ T, Tiling P T := by
  obtain ⟨⟨F,hF⟩, hi, b,hb⟩ := hp
  exact ⟨F,hF,hi,lattice b,(tiling_iff_witness P (lattice b)).mpr hb⟩

theorem general_is_lattice {d : ℕ} (hr : Retile d) (F : Finset (E d))
    (hi : (interior (convexHull ℝ (F : Set (E d)))).Nonempty)
    (ht : ∃ T, Tiling (convexHull ℝ (F : Set (E d))) T) :
    Parallelohedron (convexHull ℝ (F : Set (E d))) := by
  obtain ⟨T,hT⟩ := ht
  obtain ⟨b,hb⟩ := hr F hi (normalize hT)
  exact ⟨⟨F,rfl⟩,hi,b,(tiling_iff_witness _ _).mp hb⟩

theorem general_implies_lattice {d : ℕ} (h : GeneralConjecture d) :
    LatticeConjecture d := by
  intro P hp
  obtain ⟨F,rfl,hi,T,ht⟩ := lattice_is_general hp
  exact h F hi ⟨T,ht⟩

theorem lattice_implies_general {d : ℕ} (hr : Retile d)
    (h : LatticeConjecture d) : GeneralConjecture d := by
  intro F P hi ht
  exact h P (general_is_lattice hr F hi ht)

theorem same_conjecture {d : ℕ} (hr : Retile d) :
    LatticeConjecture d ↔ GeneralConjecture d :=
  ⟨lattice_implies_general hr, general_implies_lattice⟩

/-- The remaining high-dimensional targets are identical under the retiling bridge. -/
theorem high_dimension_equivalence (hr : ∀ d, 6 ≤ d → Retile d) :
    (∀ d, 6 ≤ d → LatticeConjecture d) ↔
    (∀ d, 6 ≤ d → GeneralConjecture d) := by
  constructor
  · intro h d hd
    exact (same_conjecture (hr d hd)).mp (h d hd)
  · intro h d hd
    exact general_implies_lattice (h d hd)

#print axioms translate_interior
#print axioms cover_iff
#print axioms tiling_iff_witness
#print axioms shift_translate
#print axioms normalize
#print axioms lattice_is_general
#print axioms general_is_lattice
#print axioms general_implies_lattice
#print axioms lattice_implies_general
#print axioms same_conjecture
#print axioms high_dimension_equivalence
end SignalY.Voronoi

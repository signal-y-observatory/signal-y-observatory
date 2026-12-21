import QuotientFrequencyChart
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! For the standard ternary pairing, the fine spatial space is the
orthogonal complement of the given frequency subspace H. A coarse
complement is chosen independently; H need not complement H⊥. -/

noncomputable section
namespace FrequencyAnnihilator

open QuotientFrequencyChart
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
local notation "K" => ZMod 3

variable {ι : Type*} [Fintype ι]

abbrev Dot (ι : Type*) [Fintype ι] : LinearMap.BilinForm K (ι → K) :=
  dotPair ι

abbrev fineSpace (H : Submodule K (ι → K)) : Submodule K (ι → K) :=
  (Dot ι).orthogonal H

theorem dot_symm : (Dot ι).IsSymm := by
  constructor
  intro x y
  exact dotProduct_comm x y

theorem dot_nondegenerate : (Dot ι).Nondegenerate := by
  apply (LinearMap.IsRefl.nondegenerate_iff_separatingLeft (dot_symm (ι := ι)).isRefl).2
  intro x hx
  apply dotPair_injective ι
  apply LinearMap.ext
  intro y
  simpa only [map_zero, LinearMap.zero_apply] using hx y

theorem double_annihilator (H : Submodule K (ι → K)) : fineSpace (fineSpace H) = H :=
  LinearMap.BilinForm.orthogonal_orthogonal
    (dot_nondegenerate (ι := ι)) (dot_symm (ι := ι)).isRefl H

def splitting (H C : Submodule K (ι → K)) (hC : IsCompl C (fineSpace H)) :
    (C × fineSpace H) ≃ₗ[K] (ι → K) :=
  Submodule.prodEquivOfIsCompl C (fineSpace H) hC

theorem kernel_eq (H C : Submodule K (ι → K)) (hC : IsCompl C (fineSpace H)) :
    kernel (Dot ι) (splitting H C hC) = H := by
  have hs : ∀ v : fineSpace H, splitting H C hC (0, v) = (v : ι → K) := by
    intro v
    change (↑(0 : C) : ι → K) + (↑v : ι → K) = ↑v
    simp
  have he (x : ι → K) : x ∈ kernel (Dot ι) (splitting H C hC) ↔ x ∈ fineSpace (fineSpace H) := by
    change fine (Dot ι) (splitting H C hC) x = 0 ↔ _
    rw [LinearMap.ext_iff, LinearMap.BilinForm.mem_orthogonal_iff]
    constructor
    · intro hx y hy
      have hh := hx (⟨y, hy⟩ : fineSpace H)
      rw [fine_apply, hs] at hh
      exact ((dot_symm (ι := ι)).eq y x).trans hh
    · intro hx v
      rw [fine_apply, hs]
      exact ((dot_symm (ι := ι)).eq x v).trans (hx v v.property)
  ext x
  exact (he x).trans (by rw [double_annihilator H])

/-- The label is defined on the original quotient by H. -/
def label (H C : Submodule K (ι → K)) (hC : IsCompl C (fineSpace H)) :
    ((ι → K) ⧸ H) ↪ AddChar (fineSpace H) ℂ :=
  ((Submodule.quotEquivOfEq H _ (kernel_eq H C hC).symm).toEquiv.toEmbedding).trans
    (quotientLabel (Dot ι) (splitting H C hC))

@[simp] theorem label_mk (H C : Submodule K (ι → K)) (hC : IsCompl C (fineSpace H))
    (x : ι → K) : label H C hC (H.mkQ x) = charOf (fine (Dot ι) (splitting H C hC) x) := by
  change quotientLabel (Dot ι) (splitting H C hC)
    (Submodule.quotEquivOfEq H _ (kernel_eq H C hC).symm (Submodule.Quotient.mk x)) = _
  rw [Submodule.quotEquivOfEq_mk]
  rfl

theorem labels_agree (H C : Submodule K (ι → K)) (hC : IsCompl C (fineSpace H))
    (x : ι → K) :
    (bothLabels (Dot ι) (splitting H C hC) (dotPair_injective ι) x).1 =
      label H C hC (H.mkQ x) :=
  (label_mk H C hC x).symm

theorem zero_iff (H C : Submodule K (ι → K)) (hC : IsCompl C (fineSpace H))
    (x : ι → K) : label H C hC (H.mkQ x) = 0 ↔ x ∈ H := by
  rw [label_mk, ← charOf_zero, charOf_injective.eq_iff]
  exact (SetLike.ext_iff.mp (kernel_eq H C hC) x)

theorem has_splitting (H : Submodule K (ι → K)) :
    ∃ C : Submodule K (ι → K), IsCompl C (fineSpace H) := by
  obtain ⟨C, hC⟩ := (fineSpace H).exists_isCompl
  exact ⟨C, hC.symm⟩

#print axioms double_annihilator
#print axioms kernel_eq
#print axioms labels_agree
#print axioms zero_iff
#print axioms has_splitting
end FrequencyAnnihilator

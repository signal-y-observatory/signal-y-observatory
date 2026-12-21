import SpanFiberEnergy
import RetainedFiberInputs
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Prod
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Data.Matrix.Mul

/-! Fourier frequency labels for a split ambient space over F₃.
The kernel of restriction to the fine space, not an arbitrary projection,
determines the quotient. -/

open scoped BigOperators Classical
noncomputable section

namespace QuotientFrequencyChart
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
local notation "K" => ZMod 3

variable {E X U V : Type*}
  [AddCommGroup E] [Module K E] [AddCommGroup X] [Module K X]
  [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]

def fine (b : E →ₗ[K] X →ₗ[K] K) (σ : (U × V) ≃ₗ[K] X) : E →ₗ[K] V →ₗ[K] K where
  toFun k := (b k).comp (σ.toLinearMap.comp (LinearMap.inr K U V))
  map_add' a c := by ext v; simp
  map_smul' r a := by ext v; simp

def coarse (b : E →ₗ[K] X →ₗ[K] K) (σ : (U × V) ≃ₗ[K] X) : E →ₗ[K] U →ₗ[K] K where
  toFun k := (b k).comp (σ.toLinearMap.comp (LinearMap.inl K U V))
  map_add' a c := by ext u; simp
  map_smul' r a := by ext u; simp

def kernel (b : E →ₗ[K] X →ₗ[K] K) (σ : (U × V) ≃ₗ[K] X) : Submodule K E :=
  LinearMap.ker (fine b σ)

@[simp] theorem fine_apply (b : E →ₗ[K] X →ₗ[K] K) (σ : (U × V) ≃ₗ[K] X) (k : E) (v : V) :
    fine b σ k v = b k (σ (0, v)) := rfl

@[simp] theorem coarse_apply (b : E →ₗ[K] X →ₗ[K] K) (σ : (U × V) ≃ₗ[K] X) (k : E) (u : U) :
    coarse b σ k u = b k (σ (u, 0)) := rfl

def charOf {Y : Type*} [AddCommGroup Y] [Module K Y] (f : Y →ₗ[K] K) : AddChar Y ℂ :=
  (ZMod.stdAddChar (N := 3)).compAddMonoidHom f.toAddMonoidHom

theorem charOf_injective {Y : Type*} [AddCommGroup Y] [Module K Y] :
    Function.Injective (charOf (Y := Y)) := by
  intro a c h
  ext y
  apply ZMod.injective_stdAddChar (N := 3)
  exact congrArg (fun ψ : AddChar Y ℂ => ψ y) h

@[simp] theorem charOf_zero {Y : Type*} [AddCommGroup Y] [Module K Y] :
    charOf (0 : Y →ₗ[K] K) = 0 := by
  ext y
  simp [charOf]

theorem mem_kernel_iff (b : E →ₗ[K] X →ₗ[K] K) (σ : (U × V) ≃ₗ[K] X) (k : E) :
    k ∈ kernel b σ ↔ ∀ v, charOf (b k) (σ (0, v)) = 1 := by
  change fine b σ k = 0 ↔ _
  rw [← (charOf_injective (Y := V)).eq_iff, charOf_zero]
  constructor
  · intro h v
    exact congrArg (fun ψ : AddChar V ℂ => ψ v) h
  · intro h
    ext v
    exact h v

def quotientLabel (b : E →ₗ[K] X →ₗ[K] K) (σ : (U × V) ≃ₗ[K] X) :
    (E ⧸ kernel b σ) ↪ AddChar V ℂ where
  toFun z := charOf ((kernel b σ).liftQ (fine b σ) le_rfl z)
  inj' := charOf_injective.comp
    (LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot' _ _ rfl))

@[simp] theorem quotientLabel_zero (b : E →ₗ[K] X →ₗ[K] K) (σ : (U × V) ≃ₗ[K] X) :
    quotientLabel b σ 0 = 0 := by
  change charOf ((kernel b σ).liftQ (fine b σ) le_rfl 0) = 0
  rw [map_zero, charOf_zero]

@[simp] theorem quotientLabel_mk (b : E →ₗ[K] X →ₗ[K] K) (σ : (U × V) ≃ₗ[K] X) (k : E) :
    quotientLabel b σ ((kernel b σ).mkQ k) = charOf (fine b σ k) := rfl

theorem char_split (b : E →ₗ[K] X →ₗ[K] K) (σ : (U × V) ≃ₗ[K] X) (k : E) (u : U) (v : V) :
    charOf (b k) (σ (u,v)) = charOf (coarse b σ k) u * charOf (fine b σ k) v := by
  have h : (u,v) = (u,0) + (0,v) := by simp
  rw [h, map_add, (charOf (b k)).map_add_eq_mul]
  rfl

def bothLabels (b : E →ₗ[K] X →ₗ[K] K) (σ : (U × V) ≃ₗ[K] X) (hb : Function.Injective b) :
    E ↪ (AddChar V ℂ × AddChar U ℂ) where
  toFun k := (charOf (fine b σ k), charOf (coarse b σ k))
  inj' := by
    intro a c h
    apply hb
    apply charOf_injective
    ext x
    obtain ⟨⟨u,v⟩, rfl⟩ := σ.surjective x
    rw [char_split, char_split]
    have hf : charOf (fine b σ a) = charOf (fine b σ c) := congrArg Prod.fst h
    have hc : charOf (coarse b σ a) = charOf (coarse b σ c) := congrArg Prod.snd h
    rw [hf, hc]

theorem labels_agree (b : E →ₗ[K] X →ₗ[K] K) (σ : (U × V) ≃ₗ[K] X)
    (hb : Function.Injective b) (k : E) :
    (bothLabels b σ hb k).1 = quotientLabel b σ ((kernel b σ).mkQ k) := rfl

theorem ambient_coeff [Fintype U] [Fintype V] [Fintype X]
    (b : E →ₗ[K] X →ₗ[K] K) (σ : (U × V) ≃ₗ[K] X) (hb : Function.Injective b)
    (g : X → ℝ) (k : E) :
    SpanFiberEnergy.globalCoeff (RetainedFiberInputs.ambientSize U V)
      (fun z => g (σ z)) (bothLabels b σ hb k).2 (bothLabels b σ hb k).1 =
      (∑ x : X, (g x : ℂ) * charOf (b k) x) / (Fintype.card X : ℂ) := by
  have hc := Fintype.card_congr σ.toEquiv
  rw [Fintype.card_prod] at hc
  unfold SpanFiberEnergy.globalCoeff RetainedFiberInputs.ambientSize
  push_cast
  rw [← Nat.cast_mul, hc]
  congr 1
  apply Fintype.sum_equiv σ.toEquiv
  intro ⟨u,v⟩
  change (g (σ (u,v)) : ℂ) * (charOf (coarse b σ k) u * charOf (fine b σ k) v) =
    (g (σ (u,v)) : ℂ) * charOf (b k) (σ (u,v))
  rw [char_split]

def sourceFibers [Fintype V] (σ : (U × V) ≃ₗ[K] X) (T : Finset X) (u : U) : Finset V :=
  Finset.univ.filter fun v => σ (u,v) ∈ T

theorem ambient_set_coeff [Fintype U] [Fintype V] [Fintype X]
    (b : E →ₗ[K] X →ₗ[K] K) (σ : (U × V) ≃ₗ[K] X) (hb : Function.Injective b)
    (T : Finset X) (k : E) :
    SpanFiberEnergy.globalCoeff (RetainedFiberInputs.ambientSize U V)
      (RetainedFiberInputs.chart (sourceFibers σ T))
      (bothLabels b σ hb k).2 (bothLabels b σ hb k).1 =
      FourierRemoval.fourier T (charOf (b k)) := by
  have h : RetainedFiberInputs.chart (sourceFibers σ T) =
      fun p => if σ p ∈ T then (1 : ℝ) else 0 := by
    funext p
    simp [RetainedFiberInputs.chart, sourceFibers]
  rw [h, ambient_coeff b σ hb (fun x => if x ∈ T then (1 : ℝ) else 0) k]
  simp [FourierRemoval.fourier, apply_ite, ite_mul, ← Finset.sum_filter]

/-- The paper's dot product supplies an injective ambient frequency pairing. -/
def dotPair (ι : Type*) [Fintype ι] : (ι → K) →ₗ[K] (ι → K) →ₗ[K] K where
  toFun k :=
    { toFun := fun x => k ⬝ᵥ x
      map_add' := by intro x y; simp [dotProduct, mul_add, Finset.sum_add_distrib]
      map_smul' := by intro c x; simp [dotProduct, Finset.mul_sum, mul_left_comm] }
  map_add' a c := by ext x; simp [dotProduct, add_mul, Finset.sum_add_distrib]
  map_smul' r a := by ext x; simp [dotProduct, Finset.mul_sum, mul_assoc]

theorem dotPair_injective (ι : Type*) [Fintype ι] : Function.Injective (dotPair ι) := by
  classical
  intro a c h
  funext i
  have hi := congrArg (fun f : (ι → K) →ₗ[K] K => f (Pi.single i 1)) h
  change a ⬝ᵥ Pi.single i 1 = c ⬝ᵥ Pi.single i 1 at hi
  simpa only [dotProduct_single_one] using hi

#print axioms mem_kernel_iff
#print axioms labels_agree
#print axioms ambient_coeff
#print axioms ambient_set_coeff
#print axioms dotPair_injective
end QuotientFrequencyChart

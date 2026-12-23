import Green50DenseFlat
import Mathlib.LinearAlgebra.Dimension.RankNullity

/-! If a direction W is already inside 8A, the two remaining
summands can be used in the quotient by W. Entire fibers are
recovered from actual pairs of original points, not from a
projection-only assertion. -/
namespace Green50QuotientLift
open scoped Pointwise
open Finset Module
local notation "K" => ZMod 2
variable {n : ℕ}
local notation "X" => Fin n → K
variable {Y : Type*} [AddCommGroup Y] [Module K Y] [DecidableEq Y]

/-- An exact two-summand quotient witness lifts to a point of 10A
whenever the entire kernel is contained in 8A. -/
theorem recover_fiber (A : Finset X) (q : X →ₗ[K] Y)
    (hkernel : ∀ w∈LinearMap.ker q, w∈8 • A)
    (x : X) (hx : q x∈2 • (A.image q)) :
    ∃ b∈A, ∃ c∈A, x-(b+c)∈LinearMap.ker q ∧
      x-(b+c)∈8 • A ∧ x∈10 • A := by
  rw [two_nsmul] at hx
  obtain ⟨u,hu,v,hv,hq⟩ := Finset.mem_add.mp hx
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hu
  obtain ⟨c,hc,rfl⟩ := mem_image.mp hv
  have hk : x-(b+c)∈LinearMap.ker q := by
    rw [LinearMap.mem_ker,map_sub,map_add,hq,sub_self]
  have hw := hkernel _ hk
  have hp : b+c∈2 • A := by
    rw [two_nsmul]
    exact Finset.mem_add.mpr ⟨b,hb,c,hc,rfl⟩
  have ht : (x-(b+c))+(b+c)∈(8 • A)+(2 • A) :=
    Finset.mem_add.mpr ⟨_,hw,_,hp,rfl⟩
  rw [sub_add_cancel,← add_nsmul] at ht
  exact ⟨b,hb,c,hc,hk,hw,ht⟩

/-- Codimension is retained by preimage of a subspace under a
surjective linear map. This is the precise dimension accounting
for a nested affine flat. -/
theorem comap_codimension (q : X →ₗ[K] Y) (hq : Function.Surjective q)
    (U : Submodule K Y) :
    finrank K (X ⧸ U.comap q) = finrank K (Y ⧸ U) := by
  let f := U.mkQ.comp q
  have hker : LinearMap.ker f=U.comap q := by
    ext x
    simp [f,LinearMap.mem_ker]
  have hsurj : Function.Surjective f := U.mkQ_surjective.comp hq
  rw [← hker]
  exact (f.quotKerEquivOfSurjective hsurj).finrank_eq

/-- A flat in the doubled quotient sumset lifts to a flat in 10A
with exactly its quotient codimension, preserving its anchor. -/
theorem lift_affine_flat (A : Finset X) (q : X →ₗ[K] Y)
    (hq : Function.Surjective q) (hkernel : ∀ w∈LinearMap.ker q, w∈8 • A)
    (U : Submodule K Y) (v : Y)
    (hU : ∀ u∈U, v+u∈2 • (A.image q)) :
    ∃ a : X, q a=v ∧
      (∀ x∈U.comap q, a+x∈10 • A) ∧
      finrank K (X ⧸ U.comap q)=finrank K (Y ⧸ U) := by
  obtain ⟨a,ha⟩ := hq v
  refine ⟨a,ha,?_,comap_codimension q hq U⟩
  intro x hx
  have hm : q (a+x)∈2 • (A.image q) := by
    rw [map_add,ha]
    exact hU (q x) hx
  obtain ⟨b,hb,c,hc,hk,hw,ht⟩ := recover_fiber A q hkernel (a+x) hm
  exact ht

theorem quotient_add_self (y : Y) : y+y=0 := by
  have h : (2:K)=0 := by decide
  calc
    y+y = (2:ℕ) • y := (two_nsmul y).symm
    _ = (2:K) • y := (Nat.cast_smul_eq_nsmul K 2 y).symm
    _ = 0 := by rw [h,zero_smul]

/-- If the quotient of A is more than half full, the final two
summands fill every missing fiber, so codimension drops to zero. -/
theorem quotient_above_half [Fintype Y] (A : Finset X)
    (q : X →ₗ[K] Y) (hkernel : ∀ w∈LinearMap.ker q, w∈8 • A)
    (hd : Fintype.card Y<2*(A.image q).card) :
    10 • A=Finset.univ := by
  apply eq_univ_of_forall
  intro x
  obtain ⟨b,hb,c,hc,hbc⟩ := Green50DenseFlat.dense_difference (A.image q) hd (q x)
  have hneg : -c=c := neg_eq_of_add_eq_zero_left (quotient_add_self c)
  have hs : b+c=q x := by simpa only [sub_eq_add_neg,hneg] using hbc
  have hm : q x∈2 • (A.image q) := by
    rw [two_nsmul]
    exact Finset.mem_add.mpr ⟨b,hb,c,hc,hs⟩
  obtain ⟨b',hb',c',hc',hk,hw,ht⟩ := recover_fiber A q hkernel x hm
  exact ht

/-- The dense-fiber test can be applied in the smaller quotient
space. The resulting lifted direction has the quotient's codimension,
not the codimension of the original kernel. -/
theorem dense_quotient_fiber (A : Finset X) (q : X →ₗ[K] Y)
    (hq : Function.Surjective q) (hkernel : ∀ w∈LinearMap.ker q, w∈8 • A)
    (U : Submodule K Y) [Fintype U] (v : Y) (B : Finset U)
    (hd : Fintype.card U<2*B.card)
    (hB : ∀ b∈B, v+(b:Y)∈A.image q) :
    (∀ x∈U.comap q,x∈10 • A) ∧
      finrank K (X ⧸ U.comap q)=finrank K (Y ⧸ U) := by
  classical
  refine ⟨?_,comap_codimension q hq U⟩
  intro x hx
  obtain ⟨b,hb,c,hc,hbc⟩ := Green50DenseFlat.dense_difference B hd ⟨q x,hx⟩
  have hbc' : (b:Y)-(c:Y)=q x := congrArg Subtype.val hbc
  have hneg : -(c:Y)=(c:Y) := neg_eq_of_add_eq_zero_left (quotient_add_self (c:Y))
  have hsum : (b:Y)+(c:Y)=q x := by simpa only [sub_eq_add_neg,hneg] using hbc'
  have he : (v+(b:Y))+(v+(c:Y))=q x := by
    calc
      _ = (v+v)+((b:Y)+(c:Y)) := by abel
      _ = q x := by rw [quotient_add_self,zero_add,hsum]
  have hm : q x∈2 • (A.image q) := by
    rw [two_nsmul]
    exact Finset.mem_add.mpr ⟨_,hB b hb,_,hB c hc,he⟩
  obtain ⟨b',hb',c',hc',hk,hw,ht⟩ := recover_fiber A q hkernel x hm
  exact ht

#print axioms dense_quotient_fiber
#print axioms recover_fiber
#print axioms comap_codimension
#print axioms lift_affine_flat
#print axioms quotient_add_self
#print axioms quotient_above_half
end Green50QuotientLift

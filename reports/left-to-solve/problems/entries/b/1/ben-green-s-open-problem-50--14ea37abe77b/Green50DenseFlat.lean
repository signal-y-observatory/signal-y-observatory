import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

/-! Green 50: a dense affine fiber in the five-fold sumset
is sufficient to recover every direction in the ten-fold sumset.
Finding such a fiber with logarithmic codimension remains the
research obligation; the threshold is strictly more than one half. -/
namespace Green50DenseFlat
open scoped Pointwise
open Finset

theorem dense_difference {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (B : Finset G) (h : Fintype.card G < 2*B.card) (r : G) :
    ∃ b∈B, ∃ c∈B, b-c=r := by
  let T := B.map (Equiv.addLeft r).toEmbedding
  have hT : T.card=B.card := card_map _
  have hnd : ¬Disjoint B T := by
    intro hd
    have hu := card_le_univ (s:=B ∪ T)
    rw [card_union_of_disjoint hd,hT] at hu
    omega
  obtain ⟨b,hb,ht⟩ := not_disjoint_iff.mp hnd
  obtain ⟨c,hc,hbc⟩ := mem_map.mp ht
  have he : r+c=b := hbc
  refine ⟨b,hb,c,hc,?_⟩
  rw [← he]
  abel

local notation "K" => ZMod 2
variable {n : ℕ}
local notation "X" => Fin n → K

theorem binary_add_self (x : X) : x+x=0 := by
  ext i
  change x i+x i=0
  rw [← two_mul]
  have h : (2:K)=0 := by decide
  rw [h,zero_mul]

theorem binary_neg (x : X) : -x=x := by
  exact neg_eq_of_add_eq_zero_left (binary_add_self x)

/-- An actual pair of points in one dense affine fiber retains the
original address of each endpoint. Their common anchor cancels. -/
theorem dense_fiber_recovers (W : Submodule K X)
    [Fintype W] (v : X) (B : Finset W)
    (h : Fintype.card W < 2*B.card) :
    ∀ r∈W, ∃ b∈B, ∃ c∈B, (v+(b:X))+(v+(c:X))=r := by
  classical
  intro r hr
  obtain ⟨b,hb,c,hc,hd⟩ := dense_difference B h ⟨r,hr⟩
  have hd' : (b:X)-(c:X)=r := congrArg Subtype.val hd
  have hsum : (b:X)+(c:X)=r := by simpa only [sub_eq_add_neg,binary_neg] using hd'
  refine ⟨b,hb,c,hc,?_⟩
  calc
    _ = (v+v)+((b:X)+(c:X)) := by abel
    _ = r := by rw [binary_add_self, zero_add,hsum]

/-- The entire direction subspace belongs to the original ten-fold
sumset, not just to a projected or enlarged set. -/
theorem dense_fiber_tenfold {A : Finset X} (W : Submodule K X)
    [Fintype W] (v : X) (B : Finset W)
    (h : Fintype.card W < 2*B.card)
    (hB : ∀ b∈B, v+(b:X)∈5 • A) :
    (W:Set X)⊆(↑(10 • A):Set X) := by
  intro r hr
  obtain ⟨b,hb,c,hc,he⟩ := dense_fiber_recovers W v B h r hr
  have hm : r∈(5 • A)+(5 • A) :=
    Finset.mem_add.mpr ⟨_,hB b hb,_,hB c hc,he⟩
  rw [← add_nsmul] at hm
  exact hm

/-- In the ambient density-above-half case the doubled sumset
already fills the space. -/
theorem above_half_twofold (A : Finset X) (h : Fintype.card X < 2*A.card) :
    2 • A = Finset.univ := by
  apply eq_univ_of_forall
  intro r
  obtain ⟨b,hb,c,hc,hd⟩ := dense_difference A h r
  have hs : b+c=r := by simpa only [sub_eq_add_neg,binary_neg] using hd
  rw [two_nsmul]
  exact Finset.mem_add.mpr ⟨b,hb,c,hc,hs⟩

#print axioms dense_difference
#print axioms binary_add_self
#print axioms binary_neg
#print axioms dense_fiber_recovers
#print axioms dense_fiber_tenfold
#print axioms above_half_twofold
end Green50DenseFlat

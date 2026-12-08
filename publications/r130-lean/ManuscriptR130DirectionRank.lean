import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import SignalY.AffineProjection

/-! R130 §3.4, physical p. 29: dimensions on the existing ternary word
coordinates. Mathlib supplies linear algebra; the direction and projection
below are built from the project's actual ordered Word and truncate. -/
namespace SignalY.Manuscript.R130.Dimensions

open SignalY.Recovery
open Module

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

abbrev K := ZMod 3
abbrev V (n : Nat) := Fin n → K

def toCoords (n : Nat) (w : Word n) : V n := coords n w
def fromCoords (n : Nat) (v : V n) : Word n := word n v
@[simp] theorem to_from (n : Nat) (v : V n) : toCoords n (fromCoords n v) = v :=
  coords_word n v
@[simp] theorem from_to (n : Nat) (w : Word n) : fromCoords n (toCoords n w) = w :=
  word_coords n w

theorem toCoords_injective (n : Nat) : Function.Injective (toCoords n) := by
  intro x y h
  simpa only [from_to] using congrArg (fromCoords n) h

theorem to_third {n : Nat} (x y : Word n) :
    toCoords n (wordThird x y) = toCoords n x + toCoords n x - toCoords n y :=
  affine_transport x y

def displacement {n : Nat} (a b : Word n) : V n :=
  toCoords n b - toCoords n a

def directions {n : Nat} (a : Word n) (S : Word n → Prop) : Set (V n) :=
  {v | ∃ b, S b ∧ displacement a b = v}

def direction {n : Nat} (a : Word n) (S : Word n → Prop) : Submodule K (V n) :=
  Submodule.span K (directions a S)

theorem directions_insert {n : Nat} (a b : Word n) (S : Word n → Prop) :
    directions a (fun w => S w ∨ w = b) = insert (displacement a b) (directions a S) := by
  ext v
  constructor
  · rintro ⟨w,(hw | rfl),e⟩
    · exact Or.inr ⟨w,hw,e⟩
    · exact Or.inl e.symm
  · intro hv
    rcases hv with he | ⟨w,hw,he⟩
    · exact ⟨b,Or.inr rfl,he.symm⟩
    · exact ⟨w,Or.inl hw,he⟩

theorem direction_insert_same {n : Nat} (a b : Word n) (S : Word n → Prop)
    (h : displacement a b ∈ direction a S) :
    direction a (fun w => S w ∨ w = b) = direction a S := by
  unfold direction at *
  rw [directions_insert, Submodule.span_insert_eq_span h]

theorem direction_insert_add_one {n : Nat} (a b : Word n) (S : Word n → Prop)
    (h : displacement a b ∉ direction a S) :
    finrank K (direction a (fun w => S w ∨ w = b)) =
      finrank K (direction a S) + 1 := by
  let U := direction a S
  let v := displacement a b
  have hv : v ≠ 0 := by
    intro e
    apply h
    change v ∈ U
    rw [e]
    exact U.zero_mem
  have hi : (K ∙ v) ⊓ U = ⊥ := by
    apply le_antisymm _ bot_le
    intro x hx
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hx.1
    have hxU : x ∈ U := hx.2
    change x = 0
    by_cases hc0 : c = 0
    · simpa [hc0] using hc.symm
    · have hcU : c • v ∈ U := hc.symm ▸ hxU
      have inv := U.smul_mem c⁻¹ hcU
      rw [smul_smul, inv_mul_cancel₀ hc0, one_smul] at inv
      exact (h inv).elim
  have hs := Submodule.finrank_sup_add_finrank_inf_eq (K ∙ v) U
  rw [hi, finrank_bot, Nat.add_zero, finrank_span_singleton hv] at hs
  have head : direction a (fun w => S w ∨ w=b) = (K ∙ v) ⊔ U := by
    unfold direction
    rw [directions_insert, Submodule.span_insert]
    rfl
  rw [head, hs, Nat.add_comm]

def prefixMap (n k : Nat) : V (k+n) →ₗ[K] V n where
  toFun w i := w ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_left n k)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem prefix_is_truncate (n k : Nat) (x : Word (k+n)) :
    prefixMap n k (toCoords (k+n) x) = toCoords n (truncate n k x) :=
  (coord_parent n k x).symm

def projected {n k : Nat} (S : Word (k+n) → Prop) (w : Word n) : Prop :=
  ∃ x, S x ∧ truncate n k x = w

theorem projected_direction (n k : Nat) (a : Word (k+n)) (S : Word (k+n) → Prop) :
    (direction a S).map (prefixMap n k) = direction (truncate n k a) (projected S) := by
  unfold direction
  rw [Submodule.map_span]
  congr 1
  ext y
  constructor
  · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
    refine ⟨truncate n k x,⟨x,hx,rfl⟩,?_⟩
    unfold displacement
    rw [map_sub, prefix_is_truncate, prefix_is_truncate]
  · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
    refine ⟨displacement a x,⟨x,hx,rfl⟩,?_⟩
    unfold displacement
    rw [map_sub, prefix_is_truncate, prefix_is_truncate]

theorem rank_nullity_actual_projection (n k : Nat) (U : Submodule K (V (k+n))) :
    finrank K (U.map (prefixMap n k)) + finrank K ↥(U ⊓ (prefixMap n k).ker) = finrank K U := by
  let f := (prefixMap n k).domRestrict U
  let e : f.ker ≃ₗ[K] ↥(U ⊓ (prefixMap n k).ker) :=
    { toFun := fun x => ⟨x.val.val,x.val.property,x.property⟩
      invFun := fun x => ⟨⟨x.val,x.property.1⟩,x.property.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have h := LinearMap.finrank_range_add_finrank_ker f
  have hr : f.range = U.map (prefixMap n k) := LinearMap.range_domRestrict _ _
  rw [hr, e.finrank_eq] at h
  exact h

theorem projected_rank_from_seeds (n k : Nat) (a : Word (k+n)) (S : Word (k+n) → Prop) :
    finrank K (direction (truncate n k a) (projected S)) =
      finrank K (direction a S) - finrank K ↥(direction a S ⊓ (prefixMap n k).ker) := by
  have h := rank_nullity_actual_projection n k (direction a S)
  rw [projected_direction] at h
  omega

#print axioms direction_insert_same
#print axioms direction_insert_add_one
#print axioms prefix_is_truncate
#print axioms projected_direction
#print axioms projected_rank_from_seeds

open SignalY.RecursiveAffine

private theorem shifted_third {n : Nat} (o u v : V n) :
    wordThird (fromCoords n (o+u)) (fromCoords n (o+v)) = fromCoords n (o+(u+u-v)) := by
  apply toCoords_injective n
  simp only [to_third, to_from]
  abel

private theorem displacement_third {n : Nat} (a x y : Word n) :
    displacement a (wordThird x y) =
      displacement a x + displacement a x - displacement a y := by
  unfold displacement
  rw [to_third]
  abel

private theorem make_shifted_word {n : Nat} (a b : Word n) :
    fromCoords n (toCoords n a + displacement a b) = b := by
  unfold displacement
  have e : toCoords n a + (toCoords n b - toCoords n a) = toCoords n b := by abel
  rw [e, from_to]

private theorem closed_neg {n : Nat} {T : Word n → Prop}
    (hT : Closed T) (a : Word n) (ha : T a) (u : V n)
    (hu : T (fromCoords n (toCoords n a+u))) :
    T (fromCoords n (toCoords n a+ -u)) := by
  have ha' : T (fromCoords n (toCoords n a+0)) := by simpa [from_to] using ha
  have ht := hT _ _ ha' hu
  rw [shifted_third, zero_add, zero_sub] at ht
  exact ht

private def translatedClosed {n : Nat} (T : Word n → Prop) (hT : Closed T)
    (a : Word n) (ha : T a) : Submodule K (V n) where
  carrier := {v | T (fromCoords n (toCoords n a+v))}
  zero_mem' := by simpa [from_to] using ha
  add_mem' {x y} hx hy := by
    have h := hT _ _ (closed_neg hT a ha x hx) (closed_neg hT a ha y hy)
    rw [shifted_third] at h
    have e : -x + -x - -y = x+y := by
      funext i
      exact (by decide : ∀ a b : K, -a + -a - -b = a+b) (x i) (y i)
    rw [e] at h
    exact h
  smul_mem' c v hv := by
    have hc : c = 0 ∨ c = 1 ∨ c = -1 :=
      (by decide : ∀ a : K, a=0 ∨ a=1 ∨ a= -1) c
    change T (fromCoords n (toCoords n a+(c • v)))
    rcases hc with rfl | rfl | rfl
    · simpa [from_to] using ha
    · simpa using hv
    · simpa using closed_neg hT a ha v hv

theorem direction_describes_original_hull {n : Nat} (S : Word n → Prop) (a b : Word n)
    (ha : S a) : Hull S b ↔ displacement a b ∈ direction a S := by
  constructor
  · intro hb
    apply hb (fun x => displacement a x ∈ direction a S)
    · intro x y hx hy
      rw [displacement_third]
      exact (direction a S).sub_mem ((direction a S).add_mem hx hx) hy
    · intro x hx
      exact Submodule.subset_span ⟨x,hx,rfl⟩
  · intro hb
    let U := translatedClosed (Hull S) (closed S) a (extensive S a ha)
    have hs : direction a S ≤ U := by
      apply Submodule.span_le.mpr
      rintro _ ⟨w,hw,rfl⟩
      change Hull S (fromCoords n (toCoords n a+displacement a w))
      rw [make_shifted_word]
      exact extensive S w hw
    have h := hs hb
    change Hull S (fromCoords n (toCoords n a+displacement a b)) at h
    rwa [make_shifted_word] at h

theorem outside_hull_dimension_inc {n : Nat} (S : Word n → Prop) (a b : Word n)
    (ha : S a) (hb : ¬ Hull S b) :
    finrank K (direction a (fun x => S x ∨ x=b)) = finrank K (direction a S)+1 :=
  direction_insert_add_one a b S (fun h => hb ((direction_describes_original_hull S a b ha).mpr h))

theorem inside_hull_dimension_same {n : Nat} (S : Word n → Prop) (a b : Word n)
    (ha : S a) (hb : Hull S b) :
    finrank K (direction a (fun x => S x ∨ x=b)) = finrank K (direction a S) := by
  rw [direction_insert_same a b S ((direction_describes_original_hull S a b ha).mp hb)]

#print axioms direction_describes_original_hull
#print axioms outside_hull_dimension_inc
#print axioms inside_hull_dimension_same

end SignalY.Manuscript.R130.Dimensions

import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Tactic.Ring

/-! A single form, recovered from actual spanning facet displacements and
reciprocal scaled normals. The scalar orbit condition is separate from the
positive-definite metric and the geometric assertion that the data exist. -/
namespace SignalY.Voronoi.SymmetricForm

open scoped BigOperators
variable {ι V : Type*} [Fintype ι] [AddCommGroup V] [Module ℝ V]

abbrev Normal (V : Type*) [AddCommGroup V] [Module ℝ V] := V →ₗ[ℝ] ℝ
abbrev Form (V : Type*) [AddCommGroup V] [Module ℝ V] := V →ₗ[ℝ] Normal V

variable (v : ι → V) (n : ι → Normal V)

def Reciprocal : Prop := ∀ i j, n i (v j) = n j (v i)

noncomputable def vectorSum : (ι → ℝ) →ₗ[ℝ] V :=
  Fintype.linearCombination ℝ v

noncomputable def normalSum : (ι → ℝ) →ₗ[ℝ] Normal V :=
  Fintype.linearCombination ℝ n

theorem cross_eval (hr : Reciprocal v n) (a : ι → ℝ) (j : ι) :
    normalSum n a (v j) = n j (vectorSum v a) := by
  simp only [normalSum, vectorSum, Fintype.linearCombination_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, map_sum, map_smul, smul_eq_mul]
  exact Finset.sum_congr rfl (fun i _ => congrArg (fun z : ℝ => a i * z) (hr i j))

theorem sum_surjective (hs : Submodule.span ℝ (Set.range v) = ⊤) :
    Function.Surjective (vectorSum v) :=
  (span_range_eq_top_iff_surjective_fintypeLinearCombination ℝ v).mp hs

-- Reciprocity tests a zero displacement against every spanning generator.
theorem zero_dependency (hs : Submodule.span ℝ (Set.range v) = ⊤)
    (hr : Reciprocal v n) {a : ι → ℝ} (ha : vectorSum v a = 0) :
    normalSum n a = 0 := by
  apply LinearMap.ext_on_range hs
  intro j
  rw [cross_eval v n hr a j, ha, map_zero]
  rfl

theorem same_vector_same_normal (hs : Submodule.span ℝ (Set.range v) = ⊤)
    (hr : Reciprocal v n) {a b : ι → ℝ}
    (h : vectorSum v a = vectorSum v b) : normalSum n a = normalSum n b := by
  have hz : vectorSum v (a - b) = 0 := by rw [map_sub, h, sub_self]
  have hn := zero_dependency v n hs hr hz
  rw [map_sub] at hn
  exact sub_eq_zero.mp hn

theorem dependency_kernel (hs : Submodule.span ℝ (Set.range v) = ⊤)
    (hr : Reciprocal v n) :
    LinearMap.ker (vectorSum v) ≤ LinearMap.ker (normalSum n) := by
  intro a ha
  exact LinearMap.mem_ker.mpr (zero_dependency v n hs hr (LinearMap.mem_ker.mp ha))

-- Descend the normal map through the exact kernel of the original displacement map.
noncomputable def recoveredForm (hs : Submodule.span ℝ (Set.range v) = ⊤)
    (hr : Reciprocal v n) : Form V :=
  ((LinearMap.ker (vectorSum v)).liftQ (normalSum n) (dependency_kernel v n hs hr)).comp
    ((vectorSum v).quotKerEquivOfSurjective (sum_surjective v hs)).symm.toLinearMap

theorem recovered_sum (hs : Submodule.span ℝ (Set.range v) = ⊤)
    (hr : Reciprocal v n) (a : ι → ℝ) :
    recoveredForm v n hs hr (vectorSum v a) = normalSum n a := by
  simp [recoveredForm]

theorem recovered_facet (hs : Submodule.span ℝ (Set.range v) = ⊤)
    (hr : Reciprocal v n) (i : ι) : recoveredForm v n hs hr (v i) = n i := by
  classical
  have h := recovered_sum v n hs hr (Pi.single i 1)
  simpa [vectorSum, normalSum] using h

theorem recovered_symmetric (hs : Submodule.span ℝ (Set.range v) = ⊤)
    (hr : Reciprocal v n) (x y : V) :
    recoveredForm v n hs hr x y = recoveredForm v n hs hr y x := by
  have h : (recoveredForm v n hs hr).flip = recoveredForm v n hs hr := by
    apply LinearMap.ext_on_range hs
    intro i
    apply LinearMap.ext_on_range hs
    intro j
    change recoveredForm v n hs hr (v j) (v i) =
      recoveredForm v n hs hr (v i) (v j)
    rw [recovered_facet v n hs hr, recovered_facet v n hs hr]
    exact hr j i
  exact (congrArg (fun Q : Form V => Q y x) h)

theorem recovered_unique (hs : Submodule.span ℝ (Set.range v) = ⊤)
    (hr : Reciprocal v n) (Q : Form V) (hQ : ∀ i, Q (v i) = n i) :
    Q = recoveredForm v n hs hr := by
  apply LinearMap.ext_on_range hs
  intro i
  rw [hQ, recovered_facet v n hs hr]

omit [Fintype ι] in
theorem reciprocal_of_form {Q : Form V} (hQ : ∀ i, Q (v i) = n i)
    (hy : ∀ x y, Q x y = Q y x) : Reciprocal v n := by
  intro i j
  rw [← hQ i, ← hQ j]
  exact hy _ _

theorem exact_form_criterion (hs : Submodule.span ℝ (Set.range v) = ⊤) :
    Reciprocal v n ↔ ∃! Q : Form V, (∀ i, Q (v i) = n i) ∧
      ∀ x y, Q x y = Q y x := by
  constructor
  · intro hr
    exact ⟨recoveredForm v n hs hr,
      ⟨recovered_facet v n hs hr, recovered_symmetric v n hs hr⟩,
      fun Q hQ => recovered_unique v n hs hr Q hQ.1⟩
  · rintro ⟨Q, hQ, _⟩
    exact reciprocal_of_form v n hQ.1 hQ.2

-- A fixed choice of positive normal scales plugs directly into the recovered form.
theorem from_scaled_normals (p : ι → Normal V) (s : ι → ℝ)
    (hs : Submodule.span ℝ (Set.range v) = ⊤)
    (hr : ∀ i j, s i * p i (v j) = s j * p j (v i)) :
    ∃! Q : Form V, (∀ i y, Q (v i) y = s i * p i y) ∧
      ∀ x y, Q x y = Q y x := by
  have hn : Reciprocal v (fun i => s i • p i) := by
    intro i j
    simpa [LinearMap.smul_apply, smul_eq_mul] using hr i j
  obtain ⟨Q,hQ,hu⟩ := (exact_form_criterion v (fun i => s i • p i) hs).mp hn
  refine ⟨Q, ⟨?_,hQ.2⟩, ?_⟩
  · intro i y
    rw [hQ.1 i]
    rfl
  · intro R hR
    apply hu R
    refine ⟨?_,hR.2⟩
    intro i
    ext y
    exact hR.1 i y

-- Every coefficient reading retains its original displacement, not just a class label.
theorem gram_reading (hs : Submodule.span ℝ (Set.range v) = ⊤)
    (hr : Reciprocal v n) (a b : ι → ℝ) :
    recoveredForm v n hs hr (vectorSum v a) (vectorSum v b) =
      ∑ i, ∑ j, a i * b j * n i (v j) := by
  rw [recovered_sum v n hs hr]
  simp only [normalSum, vectorSum, Fintype.linearCombination_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, map_sum, map_smul, smul_eq_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem positive_iff_coefficient_test (hs : Submodule.span ℝ (Set.range v) = ⊤)
    (hr : Reciprocal v n) :
    (∀ x : V, x ≠ 0 → 0 < recoveredForm v n hs hr x x) ↔
      ∀ a : ι → ℝ, vectorSum v a ≠ 0 →
        0 < ∑ i, ∑ j, a i * a j * n i (v j) := by
  constructor
  · intro hp a ha
    rw [← gram_reading v n hs hr a a]
    exact hp _ ha
  · intro hp x hx
    obtain ⟨a,ha⟩ := sum_surjective v hs x
    rw [← ha, gram_reading v n hs hr]
    exact hp a (fun hz => hx (ha.symm.trans hz))

-- Even positive diagonal evaluations on a spanning pair are insufficient
-- for positivity on all displacements; this is not a geometric tile example.
noncomputable def indefiniteExample : Form (ℝ × ℝ) :=
  LinearMap.mk₂ ℝ (fun x y : ℝ × ℝ =>
    x.1 * y.1 + 2 * x.1 * y.2 + 2 * x.2 * y.1 + x.2 * y.2)
    (by intros; simp [Prod.fst_add, Prod.snd_add]; ring)
    (by intros; simp [smul_eq_mul]; ring)
    (by intros; simp [Prod.fst_add, Prod.snd_add]; ring)
    (by intros; simp [smul_eq_mul]; ring)

theorem indefinite_symmetric (x y : ℝ × ℝ) :
    indefiniteExample x y = indefiniteExample y x := by
  simp [indefiniteExample]
  ring

theorem indefinite_pairings :
    indefiniteExample (1,0) (1,0) = 1 ∧
    indefiniteExample (0,1) (0,1) = 1 ∧
    indefiniteExample (1,0) (0,1) = 2 ∧
    indefiniteExample (0,1) (1,0) = 2 := by
  norm_num [indefiniteExample]

theorem indefinite_negative :
    indefiniteExample (1,-1) (1,-1) = -2 := by
  norm_num [indefiniteExample]

theorem indefinite_not_positive :
    ¬ (∀ x : ℝ × ℝ, x ≠ 0 → 0 < indefiniteExample x x) := by
  intro h
  have hn : ((1,-1) : ℝ × ℝ) ≠ 0 := by
    intro he
    have hf := congrArg Prod.fst he
    norm_num at hf
  have bad := h _ hn
  rw [indefinite_negative] at bad
  norm_num at bad
  exact (not_lt_of_ge (zero_le_two : (0 : ℝ) ≤ 2)) bad

#print axioms cross_eval
#print axioms sum_surjective
#print axioms zero_dependency
#print axioms same_vector_same_normal
#print axioms dependency_kernel
#print axioms recovered_sum
#print axioms recovered_facet
#print axioms recovered_symmetric
#print axioms recovered_unique
#print axioms reciprocal_of_form
#print axioms exact_form_criterion
#print axioms from_scaled_normals
#print axioms gram_reading
#print axioms positive_iff_coefficient_test
#print axioms indefinite_symmetric
#print axioms indefinite_pairings
#print axioms indefinite_negative
#print axioms indefinite_not_positive

end SignalY.Voronoi.SymmetricForm

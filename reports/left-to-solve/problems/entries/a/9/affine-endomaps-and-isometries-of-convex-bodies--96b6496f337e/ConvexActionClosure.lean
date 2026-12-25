import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Algebra.MulAction
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Analysis.Convex.Basic

open Set Topology

namespace ConvexAction

-- Composition rather than pointwise multiplication.
def End (X : Type*) [TopologicalSpace X] := C(X, X)

namespace End

variable {X : Type*} [TopologicalSpace X]

def toCM (f : End X) : C(X, X) := f
def ofCM (f : C(X, X)) : End X := f

instance : TopologicalSpace (End X) := inferInstanceAs (TopologicalSpace C(X, X))
instance [T2Space X] : T2Space (End X) := inferInstanceAs (T2Space C(X, X))
instance [SecondCountableTopology X] [LocallyCompactSpace X] :
    SecondCountableTopology (End X) := inferInstanceAs (SecondCountableTopology C(X, X))

instance : Monoid (End X) where
  one := ofCM (ContinuousMap.id X)
  mul f g := ofCM (f.toCM.comp g.toCM)
  one_mul f := by change (ContinuousMap.id X).comp f.toCM = f.toCM; ext x; rfl
  mul_one f := by change f.toCM.comp (ContinuousMap.id X) = f.toCM; ext x; rfl
  mul_assoc f g h := by
    change (f.toCM.comp g.toCM).comp h.toCM = f.toCM.comp (g.toCM.comp h.toCM)
    ext x; rfl

instance [LocallyCompactSpace X] : ContinuousMul (End X) where
  continuous_mul := by
    change Continuous (fun p : C(X, X) × C(X, X) => p.1.comp p.2)
    exact continuous_fst.compCM continuous_snd

instance : MulAction (End X) X where
  smul f x := f.toCM x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

instance [LocallyCompactSpace X] : ContinuousSMul (End X) X where
  continuous_smul := by
    change Continuous (fun p : C(X, X) × X => p.1 p.2)
    exact continuous_eval

instance [LocallyCompactSpace X] [SecondCountableTopology X] :
    SecondCountableTopology (End X)ˣ := by
  let : SecondCountableTopology (End X)ᵐᵒᵖ :=
    (MulOpposite.opHomeomorph : End X ≃ₜ (End X)ᵐᵒᵖ).symm.isEmbedding.secondCountableTopology
  exact Units.isEmbedding_embedProduct.secondCountableTopology

end End

section Closure
variable {X G : Type*} [MetricSpace X] [CompactSpace X] [Group G]
variable [MulAction G X] [ContinuousConstSMul G X]

def actCM (g : G) : C(X, X) := ⟨(g • ·), continuous_const_smul g⟩

def actEnd (g : G) : End X := End.ofCM (actCM g)

def actUnit : G →* (End X)ˣ where
  toFun g :=
    { val := actEnd g
      inv := actEnd g⁻¹
      val_inv := by
        change (actCM g).comp (actCM g⁻¹) = ContinuousMap.id X
        ext x; simp [actCM, smul_smul]
      inv_val := by
        change (actCM g⁻¹).comp (actCM g) = ContinuousMap.id X
        ext x; simp [actCM, smul_smul] }
  map_one' := by
    apply Units.ext
    change actCM (1 : G) = ContinuousMap.id X
    ext x; simp [actCM]
  map_mul' g h := by
    apply Units.ext
    change actCM (g * h) = (actCM g).comp (actCM h)
    ext x; simp [actCM, mul_smul]

def actionClosure : Subgroup (End X)ˣ :=
  (actUnit (X := X) (G := G)).range.topologicalClosure

theorem action_range_compact
    (h : UniformEquicontinuous (fun g : G => (g • · : X → X))) :
    IsCompact (closure (Set.range (actCM (X := X) (G := G)))) := by
  let : T2Space (UniformOnFun X X {K : Set X | IsCompact K}) :=
    UniformOnFun.t2Space_of_covering Set.sUnion_isCompact_eq_univ
  apply ArzelaAscoli.isCompact_closure_of_isClosedEmbedding
    (𝔖 := {K : Set X | IsCompact K})
    (F := fun f : C(X, X) => (f : X → X))
    (fun _ hK => hK)
  · exact ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.isClosedEmbedding
  · intro K hK
    have hu : UniformEquicontinuous
        (fun f : Set.range (actCM (X := X) (G := G)) => ((f : C(X, X)) : X → X)) := by
      rw [Metric.uniformEquicontinuous_iff] at h ⊢
      intro ε hε
      obtain ⟨δ, hδ, hh⟩ := h ε hε
      refine ⟨δ, hδ, fun x y hxy f => ?_⟩
      obtain ⟨g, hg⟩ := f.property
      rw [← hg]
      exact hh x y hxy g
    exact hu.equicontinuous.equicontinuousOn K
  · intro K hK x hx
    exact ⟨Set.univ, isCompact_univ, fun _ _ => Set.mem_univ _⟩

theorem action_closure_compact
    (h : UniformEquicontinuous (fun g : G => (g • · : X → X))) :
    IsCompact (actionClosure (X := X) (G := G) : Set (End X)ˣ) := by
  let K : Set (End X) := closure (Set.range (actEnd (X := X) (G := G)))
  have hK : IsCompact K := action_range_compact h
  let P : Set (End X × (End X)ᵐᵒᵖ) := K ×ˢ (MulOpposite.op '' K)
  have hP : IsCompact P := hK.prod (hK.image MulOpposite.continuous_op)
  have hc : IsCompact ((Units.embedProduct (End X)) ⁻¹' P) :=
    Units.isClosedEmbedding_embedProduct.isCompact_preimage hP
  rw [actionClosure, Subgroup.topologicalClosure_coe]
  refine hc.of_isClosed_subset isClosed_closure (closure_minimal ?_ hc.isClosed)
  rintro _ ⟨g, rfl⟩
  change actEnd g ∈ K ∧ MulOpposite.op (actEnd g⁻¹) ∈ MulOpposite.op '' K
  exact ⟨subset_closure ⟨g, rfl⟩, ⟨actEnd g⁻¹, subset_closure ⟨g⁻¹, rfl⟩, rfl⟩⟩

-- Every original move is represented in its closure, with exactly the same effect.
def liftAction : G →* actionClosure (X := X) (G := G) where
  toFun g := ⟨actUnit g, Subgroup.le_topologicalClosure _ ⟨g, rfl⟩⟩
  map_one' := Subtype.ext (map_one actUnit)
  map_mul' g h := Subtype.ext (map_mul actUnit g h)

theorem liftAction_smul (g : G) (x : X) :
    liftAction (X := X) g • x = g • x := rfl

theorem closure_inverse_recovers (u : actionClosure (X := X) (G := G)) (x : X) :
    u⁻¹ • (u • x) = x ∧ u • (u⁻¹ • x) = x := by
  constructor <;> simp [← mul_smul]

-- The carrier is not changed. Every equality of the original convex combinations
-- is closed under limits of the simultaneous forward/inverse action.
theorem closure_affine {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (i : X → H) (hi : Continuous i)
    (ha : ∀ (g : G) (x y z : X) (a b : ℝ), 0 ≤ a → 0 ≤ b → a + b = 1 →
      i z = a • i x + b • i y →
      i (g • z) = a • i (g • x) + b • i (g • y))
    (u : actionClosure (X := X) (G := G)) (x y z : X) (a b : ℝ)
    (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hab : a + b = 1)
    (hz : i z = a • i x + b • i y) :
    i (u • z) = a • i (u • x) + b • i (u • y) := by
  let F : Set (End X)ˣ := {v | i (v • z) = a • i (v • x) + b • i (v • y)}
  have hc (w : X) : Continuous (fun v : (End X)ˣ => i (v • w)) :=
    hi.comp (continuous_id.smul continuous_const)
  have hf : IsClosed F := isClosed_eq (hc z) ((continuous_const.smul (hc x)).add
    (continuous_const.smul (hc y)))
  have hsub : Set.range (actUnit (X := X) (G := G)) ⊆ F := by
    rintro _ ⟨g, rfl⟩
    exact ha g x y z a b ha0 hb0 hab hz
  have hu : u.val ∈ closure (Set.range (actUnit (X := X) (G := G))) := u.property
  exact closure_minimal hsub hf hu

#print axioms action_range_compact
#print axioms action_closure_compact
#print axioms liftAction_smul
#print axioms closure_inverse_recovers
#print axioms closure_affine

end Closure
end ConvexAction

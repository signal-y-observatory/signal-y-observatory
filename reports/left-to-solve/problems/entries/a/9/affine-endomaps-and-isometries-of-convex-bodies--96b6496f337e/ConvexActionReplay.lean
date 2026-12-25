/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Guillaume Baud and the Left to Solve contributors.
Original proof credit: @marcusbuffett.
Source: lefttosolve2/open-math-agents at 3211839da681b6e2eb741bb15065194e640d95f4,
statements/mo-102080.lean and proofs/mo-102080.lean.
Modified for independent replay: replaced omnibus imports with precise modules;
removed the unproved statement stub by joining its exact proposition with the
original proof body, and renamed the theorem. Added an axiom check.
See LICENSE-APACHE-2.0 and NOTICE-LEFT-TO-SOLVE.md in this directory.
-/
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.Algebra.MulAction
import Mathlib.Topology.CompactOpen

open MeasureTheory

/- Original proposition and proof from lefttosolve2/open-math-agents at 3211839da681b6e2eb741bb15065194e640d95f4; credit @marcusbuffett. -/
namespace ConvexAction

theorem catalog_solution :
    ∀ {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [T2Space G] [SecondCountableTopology G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
      [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      (B : Set H) (hB : Convex ℝ B) (_ : IsCompact B)
      [MulAction G B] [ContinuousSMul G B]
      (hAff : ∀ (g : G) (x y z : B) (a b : ℝ), 0 ≤ a → 0 ≤ b → a + b = 1 →
        (z : H) = a • (x : H) + b • (y : H) →
        ((g • z : B) : H) = a • ((g • x : B) : H) + b • ((g • y : B) : H)),
      ∃ e : B → Lp H 2 (Measure.haar : Measure G),
        Continuous e ∧ Function.Injective e ∧
        (∀ (x y z : B) (a b : ℝ), 0 ≤ a → 0 ≤ b → a + b = 1 →
          (z : H) = a • (x : H) + b • (y : H) →
          e z = a • e x + b • e y) ∧
        (∀ (g : G) (x y : B), dist (e (g • x)) (e (g • y)) = dist (e x) (e y)) := by
  intro G H _ _ _ _ _ _ _ _ _ _ _ B hB hcompact _ _ hAff
  let μ : Measure G := Measure.haar
  let F : C(B × G, H) := ⟨fun p => ((p.2⁻¹ • p.1 : B) : H), by fun_prop⟩
  let T := ContinuousMap.toLp (E := H) 2 μ ℝ
  let e : B → Lp H 2 μ := fun x => T (F.curry x)
  refine ⟨e, T.continuous.comp F.curry.continuous, ?_, ?_, ?_⟩
  · intro x y h
    have h' : F.curry x = F.curry y := ContinuousMap.toLp_injective μ h
    have h'' := DFunLike.congr_fun h' (1 : G)
    change (((1 : G)⁻¹ • x : B) : H) = ((1⁻¹ • y : B) : H) at h''
    exact Subtype.ext (by simpa using h'')
  · intro x y z a b ha hb hab hz
    have hf : F.curry z = a • F.curry x + b • F.curry y := by
      ext k
      exact hAff k⁻¹ x y z a b ha hb hab hz
    change T (F.curry z) = a • T (F.curry x) + b • T (F.curry y)
    rw [hf, map_add, map_smul, map_smul]
  · intro g x y
    let t : G → G := fun k => g⁻¹ * k
    have ht : MeasurePreserving t μ μ := measurePreserving_mul_left μ g⁻¹
    have he (w : B) : e (g • w) = Lp.compMeasurePreserving t ht (e w) := by
      apply Lp.ext
      refine (ContinuousMap.coeFn_toLp (𝕜 := ℝ) (p := 2) μ (F.curry (g • w))).trans ?_
      apply Filter.EventuallyEq.trans _ (Lp.coeFn_compMeasurePreserving (e w) ht).symm
      have hw := (ContinuousMap.coeFn_toLp (𝕜 := ℝ) (p := 2) μ (F.curry w)).comp_tendsto ht.quasiMeasurePreserving.tendsto_ae
      apply Filter.EventuallyEq.trans _ hw.symm
      filter_upwards with k
      change ((k⁻¹ • (g • w) : B) : H) = (((g⁻¹ * k)⁻¹ • w : B) : H)
      simp [mul_smul]
    rw [he x, he y]
    exact (Lp.isometry_compMeasurePreserving ht).dist_eq _ _

#print axioms catalog_solution
end ConvexAction

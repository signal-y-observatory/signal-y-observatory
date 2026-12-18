import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! PDF §8.4 (PDF pp. 340–341, printed pp. 264–265).
Time component stores ct. The future orientation and spatial norm are supplied. -/
namespace SignalY.PhysicsCausalChains

abbrev Event (E : Type*) := ℝ × E

variable {E : Type*} [NormedAddCommGroup E]

def FutureCausal (r : Event E) : Prop := ‖r.2‖ ≤ r.1

def FutureTimelike (r : Event E) : Prop := ‖r.2‖ < r.1

theorem future_iff_oriented_nonnegative_interval (r : Event E) :
    FutureCausal r ↔ 0 ≤ r.1 ∧ 0 ≤ r.1 ^ 2 - ‖r.2‖ ^ 2 := by
  unfold FutureCausal
  constructor
  · intro h
    have h0 := norm_nonneg r.2
    have ht := le_trans h0 h
    exact ⟨ht, sub_nonneg.mpr ((sq_le_sq₀ h0 ht).mpr h)⟩
  · rintro ⟨ht,h⟩
    exact (sq_le_sq₀ (norm_nonneg r.2) ht).mp (sub_nonneg.mp h)

theorem future_add {u v : Event E} (hu : FutureCausal u) (hv : FutureCausal v) :
    FutureCausal (u + v) := by
  exact (norm_add_le u.2 v.2).trans (add_le_add hu hv)

theorem future_sum (rs : List (Event E)) (h : ∀ r ∈ rs, FutureCausal r) :
    FutureCausal rs.sum := by
  induction rs with
  | nil => simp [FutureCausal]
  | cons r rs ih =>
      rw [List.sum_cons]
      exact future_add (h r (by simp)) (ih fun u hu => h u (by simp [hu]))

def steps (A : Event E) : List (Event E) → List (Event E)
  | [] => []
  | B :: rest => (B - A) :: steps B rest

def terminal (A : Event E) (rest : List (Event E)) : Event E :=
  rest.foldl (fun _ B => B) A

theorem telescope (A : Event E) (rest : List (Event E)) :
    (steps A rest).sum = terminal A rest - A := by
  induction rest generalizing A with
  | nil => simp [steps, terminal]
  | cons B rest ih =>
      simp only [steps, List.sum_cons, ih, terminal, List.foldl_cons]
      abel

theorem future_chain (A : Event E) (rest : List (Event E))
    (h : ∀ r ∈ steps A rest, FutureCausal r) :
    FutureCausal (terminal A rest - A) := by
  rw [← telescope]
  exact future_sum _ h

variable [NormedSpace ℝ E]

/-- Two strictly timelike two-step histories have the same total but different
first steps. The second reaches a nonzero intermediate spatial coordinate. -/
theorem timelike_step_histories_share_total (e : E) (he : ‖e‖ = 1) :
    ∃ xs ys : List (Event E), xs ≠ ys ∧
      xs.sum = (2, 0) ∧ ys.sum = (2, 0) ∧
      (∀ r ∈ xs, FutureTimelike r) ∧ (∀ r ∈ ys, FutureTimelike r) := by
  let d : E := (1 / 2 : ℝ) • e
  have hd : ‖d‖ = (1 / 2 : ℝ) := by norm_num [d, norm_smul, he]
  have hd0 : d ≠ 0 := by
    intro h
    rw [h, norm_zero] at hd
    norm_num at hd
  refine ⟨[(1,0),(1,0)], [(1,d),(1,-d)], ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have first := congrArg (fun xs : List (Event E) => (xs.headD 0).2) h
    exact hd0 first.symm
  · norm_num
  · norm_num
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> norm_num [FutureTimelike]
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> norm_num [FutureTimelike, hd]

theorem timelike_histories_in_three_space :
    ∃ xs ys : List (Event (EuclideanSpace ℝ (Fin 3))), xs ≠ ys ∧
      xs.sum = (2, 0) ∧ ys.sum = (2, 0) ∧
      (∀ r ∈ xs, FutureTimelike r) ∧ (∀ r ∈ ys, FutureTimelike r) := by
  apply timelike_step_histories_share_total (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
  simp

end SignalY.PhysicsCausalChains

#print axioms SignalY.PhysicsCausalChains.future_iff_oriented_nonnegative_interval
#print axioms SignalY.PhysicsCausalChains.future_add
#print axioms SignalY.PhysicsCausalChains.future_sum
#print axioms SignalY.PhysicsCausalChains.telescope
#print axioms SignalY.PhysicsCausalChains.future_chain
#print axioms SignalY.PhysicsCausalChains.timelike_step_histories_share_total
#print axioms SignalY.PhysicsCausalChains.timelike_histories_in_three_space

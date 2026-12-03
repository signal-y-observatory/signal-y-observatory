import AuditTernaryComplement
namespace SignalY.Audit.TernaryRule
open Tracework.RecursiveGrowth

abbrev Columns (n k : Nat) := Fin n → Fin k → Fin 3

theorem extend_unique {n k : Nat} (v u : Columns n k) (w z : Space n)
    (h : extend v w = extend u z) : v=u ∧ w=z := by
  constructor
  · funext i j
    exact congrFun (congrFun h i) j.succ
  · funext i
    exact congrFun (congrFun h i) 0

theorem extend_tail_independent {n k : Nat} (v : Columns n k) (w : Space n)
    (h : independent (extend v w)) : independent v := by
  intro x y e
  have q : spanMap (extend v w) (prepend 0 x) =
      spanMap (extend v w) (prepend 0 y) := by
    funext i
    rw [extend_eval,extend_eval]
    change w i*0 + spanMap v x i = w i*0+spanMap v y i
    rw [show spanMap v x = spanMap v y from e]
  have t : prepend 0 x = prepend 0 y := h q
  funext j
  exact congrFun t j.succ

noncomputable def bundles (n : Nat) : (k : Nat) → List (Columns n k)
  | 0 => [fun _ j => Fin.elim0 j]
  | k+1 => (bundles n k).flatMap (fun v => (extensionList v).map (extend v))

theorem bundles_exact (n k : Nat) (v : Columns n k) :
    v ∈ bundles n k ↔ independent v := by
  induction k with
  | zero =>
    have e : v = (fun _ j => Fin.elim0 j) := by funext i j; exact Fin.elim0 j
    constructor
    · intro _ x y _
      funext j
      exact Fin.elim0 j
    · intro _
      simp [bundles,e]
  | succ k ih =>
    change v ∈ (bundles n k).flatMap (fun u => (extensionList u).map (extend u)) ↔ independent v
    rw [List.mem_flatMap]
    constructor
    · rintro ⟨u,hu,hm⟩
      obtain ⟨w,hw,e⟩ := List.mem_map.mp hm
      rw [← e]
      exact (extension_admission u (ih u |>.1 hu) w).1 hw
    · intro h
      let u : Columns n k := fun i j => v i j.succ
      let w : Space n := fun i => v i 0
      have e : extend u w = v := by
        funext i j
        refine Fin.cases ?_ (fun j => ?_) j <;> rfl
      have he : independent (extend u w) := by rw [e]; exact h
      have hu := extend_tail_independent u w he
      exact ⟨u,(ih u).2 hu,List.mem_map.mpr ⟨w,(extension_admission u hu w).2 he,e⟩⟩

theorem flatMap_uniform {α β : Type} (xs : List α) (f : α → List β) (m : Nat)
    (h : ∀ x ∈ xs, (f x).length=m) :
    (xs.flatMap f).length=xs.length*m := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
    rw [h x (by simp),ih (fun y hy => h y (by simp [hy]))]
    omega

theorem bundle_recurrence (n k : Nat) :
    (bundles n (k+1)).length=(bundles n k).length*(3^n-3^k) := by
  change ((bundles n k).flatMap (fun v => (extensionList v).map (extend v))).length = _
  apply flatMap_uniform
  intro v hv
  rw [List.length_map,(extension_count v ((bundles_exact n k v).1 hv)).2]

#print axioms bundles_exact
#print axioms bundle_recurrence
end SignalY.Audit.TernaryRule
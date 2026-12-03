import AuditTernaryBundleUnique
namespace SignalY.Audit.TernaryRule
open Tracework.RecursiveGrowth

noncomputable def reversibleRules (n : Nat) : List (Rule n) :=
  (bundles n n).flatMap (fun m => (ambientList n).map (fun t => (⟨m,t⟩ : Rule n)))

theorem matrix_independent_iff {n : Nat} (p : Rule n) :
    independent p.matrix ↔ Function.Injective (eval p) := by
  constructor
  · intro h a b e
    have q := (collision_kernel p a b).1 e
    have hz : linear p (zero n) = zero n := span_zero p.matrix
    have r : displacement a b = zero n := h (q.trans hz.symm)
    exact (displacement_zero a b).1 r
  · intro h a b e
    apply h
    funext i
    change linear p a i + p.translation i = linear p b i + p.translation i
    exact congrArg (fun x : Fin 3 => x + p.translation i) (congrFun e i)

theorem reversible_exact (n : Nat) (p : Rule n) :
    p ∈ reversibleRules n ↔ Function.Injective (eval p) := by
  unfold reversibleRules
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨m,hm,hp⟩
    obtain ⟨t,ht,e⟩ := List.mem_map.mp hp
    rw [← e]
    exact (matrix_independent_iff _).1 ((bundles_exact n n m).1 hm)
  · intro h
    refine ⟨p.matrix,(bundles_exact n n p.matrix).2 ((matrix_independent_iff p).2 h),?_⟩
    exact List.mem_map.mpr ⟨p.translation,ambient_exact n _,by cases p; rfl⟩

theorem reversible_distinct (n : Nat) : (reversibleRules n).Nodup := by
  unfold reversibleRules
  apply flatMap_distinct _ _ (bundles_distinct n n)
  · intro m hm
    exact map_distinct _ _ (ambient_distinct n) (fun a b e => congrArg Rule.translation e)
  · intro a ha b hb hne z hz e
    obtain ⟨t,ht,he⟩ := List.mem_map.mp hz
    obtain ⟨u,hu,he'⟩ := List.mem_map.mp e
    exact hne (congrArg Rule.matrix (he.trans he'.symm))

def columnProduct (n : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => columnProduct n k * (3^n-3^k)

theorem bundle_product (n k : Nat) : (bundles n k).length = columnProduct n k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [bundle_recurrence,ih]; rfl

theorem reversible_count (n : Nat) :
    (reversibleRules n).length = 3^n * columnProduct n n := by
  unfold reversibleRules
  have h := flatMap_uniform (bundles n n)
    (fun m => (ambientList n).map (fun t => (⟨m,t⟩ : Rule n))) (3^n)
    (by intro m hm; rw [List.length_map]; exact List.length_ofFn)
  rw [h,bundle_product,Nat.mul_comm]

#print axioms matrix_independent_iff
#print axioms reversible_exact
#print axioms reversible_distinct
#print axioms reversible_count
end SignalY.Audit.TernaryRule
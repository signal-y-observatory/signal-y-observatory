import AuditTernaryBundleCount
namespace SignalY.Audit.TernaryRule
open Tracework.RecursiveGrowth
theorem map_distinct {α β : Type} (f : α → β) (xs : List α)
    (h : xs.Nodup) (hf : Function.Injective f) : (xs.map f).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hh := List.nodup_cons.mp h
    apply List.nodup_cons.mpr
    constructor
    · intro e
      obtain ⟨y,hy,he⟩ := List.mem_map.mp e
      have q := hf he
      subst y
      exact hh.1 hy
    · exact ih hh.2
theorem append_distinct {α : Type} (xs ys : List α) (hx : xs.Nodup) (hy : ys.Nodup)
    (hd : ∀ x ∈ xs, x ∉ ys) : (xs++ys).Nodup := by
  induction xs with
  | nil => exact hy
  | cons x xs ih =>
    have h := List.nodup_cons.mp hx
    apply List.nodup_cons.mpr
    constructor
    · intro e
      exact (List.mem_append.mp e).elim h.1 (hd x (by simp))
    · exact ih h.2 (fun y hy => hd y (by simp [hy]))
theorem flatMap_distinct {α β : Type} (xs : List α) (f : α → List β)
    (hx : xs.Nodup) (hf : ∀ x ∈ xs, (f x).Nodup)
    (hd : ∀ a ∈ xs, ∀ b ∈ xs, a ≠ b → ∀ z ∈ f a, z ∉ f b) :
    (xs.flatMap f).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have h := List.nodup_cons.mp hx
    rw [List.flatMap_cons]
    apply append_distinct
    · exact hf x (by simp)
    · exact ih h.2 (fun y hy => hf y (by simp [hy]))
        (fun a ha b hb => hd a (by simp [ha]) b (by simp [hb]))
    · intro z hz e
      obtain ⟨y,hy,hyz⟩ := List.mem_flatMap.mp e
      exact hd x (by simp) y (by simp [hy]) (fun q => h.1 (q ▸ hy)) z hz hyz
theorem bundles_distinct (n k : Nat) : (bundles n k).Nodup := by
  induction k with
  | zero => simp [bundles]
  | succ k ih =>
    change ((bundles n k).flatMap (fun v => (extensionList v).map (extend v))).Nodup
    apply flatMap_distinct _ _ ih
    · intro v hv
      exact map_distinct _ _ (extension_count v ((bundles_exact n k v).1 hv)).1
        (fun a b e => (extend_unique v v a b e).2)
    · intro a ha b hb hne z hz e
      obtain ⟨w,hw,he⟩ := List.mem_map.mp hz
      obtain ⟨u,hu,he'⟩ := List.mem_map.mp e
      exact hne (extend_unique a b w u (he.trans he'.symm)).1
#print axioms bundles_distinct
end SignalY.Audit.TernaryRule
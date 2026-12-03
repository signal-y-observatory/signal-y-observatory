import AuditTernaryReversible
namespace SignalY.Audit.TernaryRule
open Tracework.RecursiveGrowth
theorem finite_surjective {n : Nat} (f : Space n → Space n)
    (hf : Function.Injective f) : Function.Surjective f := by
  have ha := ambient_distinct n
  have hm := map_distinct f (ambientList n) ha hf
  intro y
  apply Classical.byContradiction
  intro hn
  have hmissing : y ∉ (ambientList n).map f := by
    intro h
    obtain ⟨x,_,e⟩ := List.mem_map.mp h
    exact hn ⟨x,e⟩
  have hd : (y :: (ambientList n).map f).Nodup := List.nodup_cons.mpr ⟨hmissing,hm⟩
  have hsub : (y :: (ambientList n).map f) ⊆ ambientList n := fun x _ => ambient_exact n x
  have hlen := List.Nodup.length_le_of_subset hd hsub
  simp only [List.length_cons,List.length_map] at hlen
  omega
noncomputable def inverse {n : Nat} (p : Rule n) (h : Function.Injective (eval p)) :
    Space n → Space n := fun y => Classical.choose (finite_surjective (eval p) h y)
theorem inverse_right {n : Nat} (p : Rule n) (h : Function.Injective (eval p)) (y : Space n) :
    eval p (inverse p h y) = y := Classical.choose_spec (finite_surjective (eval p) h y)
theorem inverse_left {n : Nat} (p : Rule n) (h : Function.Injective (eval p)) (x : Space n) :
    inverse p h (eval p x) = x := h (inverse_right p h (eval p x))
#print axioms finite_surjective
#print axioms inverse_right
#print axioms inverse_left
end SignalY.Audit.TernaryRule
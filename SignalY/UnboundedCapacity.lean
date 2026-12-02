import SignalY.GeneratedCoverage
namespace SignalY.UnboundedCapacity
open SignalY.PeriodicFilling SignalY.GeneratedSequence SignalY.GeneratedCoverage
 theorem member_capacity (s : Subshell) (ss : List Subshell) (h : s ∈ ss) : capacity s ≤ (ss.map capacity).sum := by
  induction ss with
  | nil => simp at h
  | cons a as ih =>
    simp only [List.mem_cons] at h
    simp only [List.map_cons,List.sum_cons]
    rcases h with he | hm
    · subst a; omega
    · have hb := ih hm; omega
 theorem sufficient_depth (e : Nat) : e ≤ ((generate (2*e+1)).map capacity).sum := by
  let s : Subshell := ⟨e+1,e,by omega⟩
  have hm : s ∈ generate (2*e+1) := generated_coverage s _ (by dsimp [s]; omega)
  have hb := member_capacity s _ hm
  change 2*(2*e+1) ≤ _ at hb
  omega
 theorem arbitrary_population (e : Nat) : (configuration e (generate (2*e+1))).sum = e := generated_capacity _ _ (sufficient_depth e)
end SignalY.UnboundedCapacity
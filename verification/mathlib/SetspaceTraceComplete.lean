import SetspaceTraceRegroup
namespace SignalY.SetspaceTraceComplete
open scoped BigOperators
open SignalY.SetspaceMasterTrace SignalY.SetspaceTraceRegroup
open SignalY.SetspaceDivisorCharacter
def fiberEquiv (n : ℕ) :
    {x : ℕ × ℕ // index x = n} ≃ {x : ℕ × ℕ // x ∈ n.divisorsAntidiagonal} where
  toFun x := ⟨(x.val.1+1,x.val.2+1),
    (SetspaceTraceFiber.fiber_membership _ _ (Nat.succ_ne_zero _) (Nat.succ_ne_zero _) n).2 x.property⟩
  invFun x := ⟨(x.val.1-1,x.val.2-1), by
    obtain ⟨ha,hb⟩ := Nat.ne_zero_of_mem_divisorsAntidiagonal x.property
    have he := (Nat.mem_divisorsAntidiagonal.mp x.property).1
    unfold index
    simp only
    rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr ha),
        Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hb)]
    exact he⟩
  left_inv x := by
    apply Subtype.ext
    simp
  right_inv x := by
    obtain ⟨ha,hb⟩ := Nat.ne_zero_of_mem_divisorsAntidiagonal x.property
    apply Subtype.ext
    simp only
    exact Prod.ext (Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr ha))
      (Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hb))
theorem fiber_tsum (n : ℕ) (w z : ℂ) :
    (∑' x : {x : ℕ × ℕ // index x = n}, f w z x.val) =
      character n (2*z) * power n (-w) := by
  calc
    _ = ∑' x : {x : ℕ × ℕ // x ∈ n.divisorsAntidiagonal},
      power x.val.1 (-(w-z)) * power x.val.2 (-(w+z)) :=
        (fiberEquiv n).tsum_eq _
    _ = _ := by
      rw [Finset.tsum_subtype n.divisorsAntidiagonal (fun x : ℕ × ℕ => power x.1 (-(w-z)) * power x.2 (-(w+z)))]
      exact SetspaceTraceFiber.fiber_sum n w z
theorem master_trace (w z : ℂ) (h : 1 + |z.re| < w.re) :
    (∑' n : ℕ, character n (2*z) * power n (-w)) =
      riemannZeta (w-z) * riemannZeta (w+z) := by
  simp_rw [← fiber_tsum]
  exact regroup w z h
#print axioms fiberEquiv
#print axioms fiber_tsum
#print axioms master_trace
end SignalY.SetspaceTraceComplete

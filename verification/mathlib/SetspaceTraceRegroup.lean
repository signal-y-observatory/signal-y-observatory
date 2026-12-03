import SetspaceTraceFiber
import SetspaceTraceProduct
namespace SignalY.SetspaceTraceRegroup
open scoped BigOperators
open SignalY.SetspaceMasterTrace SignalY.SetspaceTraceSummable
noncomputable def f (w z : ℂ) (x : ℕ × ℕ) : ℂ :=
  power (x.1+1) (-(w-z)) * power (x.2+1) (-(w+z))
def index (x : ℕ × ℕ) : ℕ := (x.1+1)*(x.2+1)
theorem regroup (w z : ℂ) (h : 1 + |z.re| < w.re) :
    (∑' n : ℕ, ∑' x : {x : ℕ × ℕ // index x = n}, f w z x.val) =
      riemannZeta (w-z) * riemannZeta (w+z) := by
  have hs : Summable (f w z) := (double_norm w z h).of_norm
  have hh := hs.hasSum.tsum_fiberwise index
  exact hh.tsum_eq.trans (SetspaceTraceProduct.product_zeta w z h)
#print axioms regroup
end SignalY.SetspaceTraceRegroup

import SignalY.AffineRankCertificate
import SignalY.AffineEuclideanRecovery
namespace SignalY.AffineMetric
open EuclideanFamilies
theorem polarization (xs ys : List Int) :
    norm (add xs ys) = norm xs + norm ys + 2*dot xs ys := by
  rw [← dot_self (add xs ys), dot_add]
  rw [dot_symm xs (add xs ys), dot_symm ys (add xs ys)]
  rw [dot_add, dot_add, dot_self, dot_self, dot_symm ys xs]
  omega
theorem orthogonal_energy {n : Nat} (u v : Fixed n) (h : dot u.val v.val = 0) :
    norm (fixedAdd u v).val = norm u.val + norm v.val := by
  change norm (add u.val v.val) = _
  rw [polarization, h]
  omega
theorem complementary_energy {n : Nat} (r u v : Fixed n)
    (hr : fixedAdd u v = r) (h : dot u.val v.val = 0) :
    norm r.val = norm u.val + norm v.val := by
  rw [← hr]
  exact orthogonal_energy u v h
theorem metric_positive {n : Nat} (r : Fixed n) (h : r ≠ fixedZero n) : 0 < norm r.val :=
  fixed_positive r h
theorem metric_symmetry (a b : List Int) : dot a b = dot b a := dot_symm a b
#print axioms polarization
#print axioms orthogonal_energy
#print axioms complementary_energy
#print axioms metric_positive
end SignalY.AffineMetric

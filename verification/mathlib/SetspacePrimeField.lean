import SetspacePrimeOrdered
import SetspaceFieldGeometry
namespace SignalY.SetspacePrimeField
open SignalY.SetspacePrimeBinding SignalY.SetspacePrimeOrdered
open SignalY.SetspaceFieldGeometry SignalY.SetspaceFieldFiberBinding
open SignalY.SetspaceMasterTrace
def count (n : ℕ) := (coordinates n).length
def primeAt (n : ℕ) (i : Fin (count n)) : ℕ := ((coordinates n).get i).1
def exponentAt (n : ℕ) (i : Fin (count n)) : ℕ := ((coordinates n).get i).2
theorem primeAt_prime (n : ℕ) (i : Fin (count n)) : (primeAt n i).Prime :=
  coordinate_prime n ((coordinates n).get i) (List.get_mem _ _)
theorem count_exact (n : ℕ) : count n = n.primeFactors.card := ordered_length n
noncomputable def actualChannel (n d : ℕ) (u v : ℝ) : ℝ :=
  channel (exponentAt n) (primeAt n) n d u v
theorem actual_channel_bound (n d : ℕ) (u v : ℝ) (hu : -1 ≤ u ∧ u ≤ 1) :
    |actualChannel n d u v| < 5 :=
  geometry_bound (exponentAt n) (primeAt n) n d u v hu
theorem actual_field_absolute (u v : ℝ) (hu : -1 ≤ u ∧ u ≤ 1)
    (s : ℂ) (hs : 1 < s.re) :
    Summable (fun n : ℕ => ‖((∑ d ∈ depths (n+1), actualChannel (n+1) d u v : ℝ) : ℂ) * power (n+1) (-s)‖) :=
  geometry_field_absolute count exponentAt primeAt u v hu s hs
#print axioms primeAt_prime
#print axioms count_exact
#print axioms actual_channel_bound
#print axioms actual_field_absolute
end SignalY.SetspacePrimeField

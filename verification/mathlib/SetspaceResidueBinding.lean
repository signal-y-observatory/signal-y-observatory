import SetspaceMasterInfinite
import SignalY.ResidueCylinder
namespace SignalY.SetspaceResidueBinding
open SignalY.SetspaceFieldFiberBinding
open Tracework.ResidueGrowth
theorem divisor_bounded (n d : ℕ) (hn : 0 < n) (hd : d ∈ n.divisors) :
    d ≤ n :=
  Nat.le_of_dvd hn (Nat.mem_divisors.mp hd).1

theorem depth_bounded (n d : ℕ) (hd : d ∈ depths n) : d ≤ n := by
  classical
  have h := Finset.mem_filter.mp hd
  have h' := Finset.mem_range.mp h.1
  omega

theorem bounded_residue_recovery (k a b : ℕ) (ha : a < 3^k) (hb : b < 3^k)
    (h : a % 3^k = b % 3^k) : a = b := by
  simpa only [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using h

theorem divisor_residue_injective (n k a b : ℕ) (hn : 0 < n) (hk : n < 3^k)
    (ha : a ∈ n.divisors) (hb : b ∈ n.divisors)
    (h : a % 3^k = b % 3^k) : a = b :=
  bounded_residue_recovery k a b
    (lt_of_le_of_lt (divisor_bounded n a hn ha) hk)
    (lt_of_le_of_lt (divisor_bounded n b hn hb) hk) h

theorem depth_residue_injective (n k a b : ℕ) (hk : n < 3^k)
    (ha : a ∈ depths n) (hb : b ∈ depths n)
    (h : a % 3^k = b % 3^k) : a = b :=
  bounded_residue_recovery k a b
    (lt_of_le_of_lt (depth_bounded n a ha) hk)
    (lt_of_le_of_lt (depth_bounded n b hb) hk) h

theorem nested_observation (k m x : ℕ) (h : k ≤ m) (S : ℕ → Prop) :
    cylinder k S (x % 3^m) ↔ cylinder k S x := by
  unfold cylinder
  rw [projection k m x h]

#print axioms divisor_bounded
#print axioms depth_bounded
#print axioms bounded_residue_recovery
#print axioms divisor_residue_injective
#print axioms depth_residue_injective
#print axioms nested_observation
open SignalY.SetspaceDivisorCharacter SignalY.SetspaceMasterFiberBundle
open SignalY.SetspaceMasterInfinite

theorem divisor_residue_exact (n k d : ℕ) (hn : 0 < n) (hk : n < 3^k)
    (hd : d ∈ n.divisors) : d % 3^k = d :=
  Nat.mod_eq_of_lt (lt_of_le_of_lt (divisor_bounded n d hn hd) hk)

theorem depth_residue_exact (n k d : ℕ) (hk : n < 3^k)
    (hd : d ∈ depths n) : d % 3^k = d :=
  Nat.mod_eq_of_lt (lt_of_le_of_lt (depth_bounded n d hd) hk)

theorem displacement_preserved (n k d : ℕ) (hn : 0 < n) (hk : n < 3^k)
    (hd : d ∈ n.divisors) :
    Real.log ((d % 3^k : ℕ) : ℝ) - Real.log (n : ℝ)/2 =
      Real.log (d : ℝ) - Real.log (n : ℝ)/2 := by
  rw [divisor_residue_exact n k d hn hk hd]

theorem weight_preserved (n k d : ℕ) (hn : 0 < n) (hk : n < 3^k)
    (hd : d ∈ n.divisors) (z : ℂ) :
    weight n (d % 3^k) z = weight n d z := by
  rw [divisor_residue_exact n k d hn hk hd]

theorem character_preserved (n k : ℕ) (hn : 0 < n) (hk : n < 3^k) (z : ℂ) :
    (∑ d ∈ n.divisors, weight n (d % 3^k) z) = character n z := by
  unfold character
  exact Finset.sum_congr rfl (fun d hd => weight_preserved n k d hn hk hd z)

theorem observation_preserved (n k d : ℕ) (hk : n < 3^k)
    (hd : d ∈ depths n) (u v : ℝ) (z : ℂ) :
    observation n (d % 3^k) u v z = observation n d u v z := by
  rw [depth_residue_exact n k d hk hd]

theorem bundle_preserved (n k : ℕ) (hk : n < 3^k) (u v : ℝ) (z : ℂ) :
    (∑ d ∈ depths n, observation n (d % 3^k) u v z) =
    ((field n u v : ℂ), (SignalY.SetspaceMultiplicityTrace.multiplicity n : ℂ),
      character n (2*z)) := by
  calc
    _ = ∑ d ∈ depths n, observation n d u v z :=
      Finset.sum_congr rfl (fun d hd => observation_preserved n k d hk hd u v z)
    _ = _ := fiber_bundle n u v z

#print axioms divisor_residue_exact
#print axioms depth_residue_exact
#print axioms displacement_preserved
#print axioms weight_preserved
#print axioms character_preserved
#print axioms observation_preserved
#print axioms bundle_preserved
def Admissible (k : ℕ → ℕ) : Prop := ∀ n : ℕ, n + 1 < 3^(k (n+1))

theorem admissible_exists : ∃ k : ℕ → ℕ, Admissible k := by
  refine ⟨fun n => n+1, ?_⟩
  intro n
  change n+1 < 3^(n+1+1)
  induction n with
  | zero => norm_num
  | succ n ih =>
    have hpow : 3^(n+1+1+1) = 3^(n+1+1) * 3 := pow_succ 3 (n+1+1)
    rw [hpow]
    have hpos : 0 < (3 : ℕ)^(n+1+1) := by positivity
    omega

noncomputable def residueTerm (k : ℕ → ℕ) (n : ℕ) (u v : ℝ) (w z : ℂ) :
    ℂ × ℂ × ℂ :=
  SignalY.SetspaceMasterTrace.power (n+1) (-w) •
    (∑ d ∈ depths (n+1), observation (n+1) (d % 3^(k (n+1))) u v z)

theorem residue_term_exact (k : ℕ → ℕ) (hk : Admissible k) (n : ℕ)
    (u v : ℝ) (w z : ℂ) :
    residueTerm k n u v w z = term n u v w z := by
  have he : (∑ d ∈ depths (n+1), observation (n+1) (d % 3^(k (n+1))) u v z) =
      ∑ d ∈ depths (n+1), observation (n+1) d u v z :=
    Finset.sum_congr rfl (fun d hd => observation_preserved (n+1) (k (n+1)) d (hk n) hd u v z)
  unfold residueTerm term
  rw [he]

noncomputable def residueMaster (k : ℕ → ℕ) (u v : ℝ) (w z : ℂ) :
    ℂ × ℂ × ℂ := ∑' n : ℕ, residueTerm k n u v w z

theorem residue_master_exact (k : ℕ → ℕ) (hk : Admissible k)
    (u v : ℝ) (w z : ℂ) :
    residueMaster k u v w z = master u v w z := by
  unfold residueMaster master
  simp_rw [residue_term_exact k hk]

theorem residue_schedule_independent (k l : ℕ → ℕ)
    (hk : Admissible k) (hl : Admissible l) (u v : ℝ) (w z : ℂ) :
    residueMaster k u v w z = residueMaster l u v w z := by
  rw [residue_master_exact k hk, residue_master_exact l hl]

#print axioms admissible_exists
#print axioms residue_term_exact
#print axioms residue_master_exact
#print axioms residue_schedule_independent
end SignalY.SetspaceResidueBinding
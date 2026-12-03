import SetspaceResidueBinding
import SetspaceMasterComplete

namespace SignalY.SetspaceResidueComplete
open SignalY.SetspaceResidueBinding SignalY.SetspaceMasterComplete
open SignalY.SetspaceMasterFiberBundle SignalY.SetspaceMasterTrace

theorem residue_master_hasSum (k : ℕ → ℕ) (hk : Admissible k)
    (u v : ℝ) (hu : -1 ≤ u ∧ u ≤ 1)
    (w z : ℂ) (h : 1 + |z.re| < w.re) :
    HasSum (fun n : ℕ => residueTerm k n u v w z)
      ((∑' n : ℕ, (field (n+1) u v : ℂ) * power (n+1) (-w)),
       (∑' n : ℕ, (SignalY.SetspaceMultiplicityTrace.multiplicity (n+1) : ℂ) * power (n+1) (-w)),
       (∑' n : ℕ, SignalY.SetspaceDivisorCharacter.character (n+1) (2*z) * power (n+1) (-w))) := by
  simp_rw [residue_term_exact k hk]
  exact master_hasSum u v hu w z h

theorem residue_master_summable (k : ℕ → ℕ) (hk : Admissible k)
    (u v : ℝ) (hu : -1 ≤ u ∧ u ≤ 1)
    (w z : ℂ) (h : 1 + |z.re| < w.re) :
    Summable (fun n : ℕ => residueTerm k n u v w z) :=
  (residue_master_hasSum k hk u v hu w z h).summable

theorem residue_master_identity (k : ℕ → ℕ) (hk : Admissible k)
    (u v : ℝ) (hu : -1 ≤ u ∧ u ≤ 1)
    (w z : ℂ) (h : 1 + |z.re| < w.re) :
    residueMaster k u v w z =
      ((∑' n : ℕ, (field (n+1) u v : ℂ) * power (n+1) (-w)),
       riemannZeta w + ∑' d : ℕ, power (2^(d+1)-1) (-w),
       riemannZeta (w-z) * riemannZeta (w+z)) := by
  rw [residue_master_exact k hk]
  exact master_identity u v hu w z h

#print axioms residue_master_hasSum
#print axioms residue_master_summable
#print axioms residue_master_identity
end SignalY.SetspaceResidueComplete
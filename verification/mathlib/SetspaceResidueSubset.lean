import SetspaceResidueComplete

namespace SignalY.SetspaceResidueSubset
open SignalY.SetspaceResidueBinding
open SignalY.SetspaceFieldFiberBinding

def Separates (S : Finset ℕ) (k : ℕ) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, a % 3^k = b % 3^k → a = b

theorem separates_of_bound (S : Finset ℕ) (n k : ℕ)
    (hS : ∀ a ∈ S, a ≤ n) (hk : n < 3^k) : Separates S k := by
  intro a ha b hb he
  exact bounded_residue_recovery k a b
    (lt_of_le_of_lt (hS a ha) hk) (lt_of_le_of_lt (hS b hb) hk) he

theorem separates_mono (S : Finset ℕ) (k m : ℕ)
    (hkm : k ≤ m) (hk : Separates S k) : Separates S m := by
  intro a ha b hb he
  apply hk a ha b hb
  have h := congrArg (fun x : ℕ => x % 3^k) he
  simpa only [Tracework.ResidueGrowth.projection k m _ hkm] using h

noncomputable def decode (S : Finset ℕ) (k r : ℕ) : Option ℕ :=
  if h : ∃ a ∈ S, a % 3^k = r then some (Classical.choose h) else none

theorem decode_exact (S : Finset ℕ) (k : ℕ) (hk : Separates S k)
    (a : ℕ) (ha : a ∈ S) : decode S k (a % 3^k) = some a := by
  unfold decode
  split
  · rename_i h
    have hs := Classical.choose_spec h
    rw [hk _ hs.1 a ha hs.2]
  · rename_i h
    exact False.elim (h ⟨a,ha,rfl⟩)

theorem decode_absent (S : Finset ℕ) (k r : ℕ)
    (h : ¬ ∃ a ∈ S, a % 3^k = r) : decode S k r = none := by
  simp [decode,h]

theorem divisor_separates (n k : ℕ) (hn : 0 < n) (hk : n < 3^k) :
    Separates n.divisors k :=
  separates_of_bound _ n k (fun a ha => divisor_bounded n a hn ha) hk

theorem depth_separates (n k : ℕ) (hk : n < 3^k) :
    Separates (depths n) k :=
  separates_of_bound _ n k (fun a ha => depth_bounded n a ha) hk

#print axioms separates_of_bound
#print axioms separates_mono
#print axioms decode_exact
#print axioms decode_absent
#print axioms divisor_separates
#print axioms depth_separates
end SignalY.SetspaceResidueSubset
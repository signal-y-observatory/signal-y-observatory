import SignalY.SetspaceBinary
namespace SignalY.SetspaceSaturation
open SignalY.SetspaceHorizon SignalY.SetspaceBinary
def bit (n i : Nat) : Nat := (n / 2^i) % 2
def allOnes (n d : Nat) : Prop := ∀ i, i < d → bit n i = 1
theorem bit_zero (n : Nat) : bit n 0 = n % 2 := by simp [bit]
theorem bit_shift (n i : Nat) : bit (n / 2) i = bit n (i+1) := by
  unfold bit
  rw [Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm 2]
theorem saturation (d n : Nat) (hn : n < 2^d) :
    allOnes n d ↔ n = horizon d := by
  induction d generalizing n with
  | zero =>
    have hz : n = 0 := by simp at hn; omega
    subst n
    simp [allOnes, horizon]
  | succ d ih =>
    have hp : 0 < 2^d := Nat.pow_pos (by decide)
    rw [Nat.pow_succ] at hn
    have hq : n / 2 < 2^d := by omega
    have he : horizon (d+1) = 2 * horizon d + 1 := by
      unfold horizon
      rw [Nat.pow_succ]
      omega
    constructor
    · intro h
      have hb := h 0 (by omega)
      rw [bit_zero] at hb
      have hall : allOnes (n/2) d := by
        intro i hi
        rw [bit_shift]
        exact h (i+1) (by omega)
      have hrec := (ih (n/2) hq).mp hall
      rw [he]
      omega
    · intro h
      rw [he] at h
      have hqeq : n/2 = horizon d := by omega
      have hall := (ih (n/2) hq).mpr hqeq
      intro i hi
      cases i with
      | zero => rw [bit_zero]; omega
      | succ i => rw [← bit_shift]; exact hall i (by omega)
theorem saturation_gate (n k : Nat) (h : valid n k) :
    allOnes n (k+1) ↔ n = horizon (k+1) := by
  have hm := horizon_modulus (k+1)
  have hu := h.2
  exact saturation (k+1) n (by omega)
#print axioms bit_zero
#print axioms bit_shift
#print axioms saturation
#print axioms saturation_gate
end SignalY.SetspaceSaturation

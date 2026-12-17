import Lean

namespace BroadcastFeedbackFamily

-- Weights for both, each exclusive delivery (same weight), and neither.
structure MaskWeights where
  both : Nat
  oneOnly : Nat
  neither : Nat

def MaskWeights.total (w : MaskWeights) := w.both + 2*w.oneOnly + w.neither
def MaskWeights.single (w : MaskWeights) := w.both + w.oneOnly
def MaskWeights.either (w : MaskWeights) := w.both + 2*w.oneOnly

theorem mask_bounds (w : MaskWeights) :
    w.single ≤ w.either ∧ w.either ≤ 2*w.single ∧ w.either ≤ w.total := by
  unfold MaskWeights.single MaskWeights.either MaskWeights.total
  omega

-- Scaled upper bounds coincide on the symmetric sum. The Genie bounds
-- themselves are information-theoretic assumptions here, not Lean theorems.
theorem combine_genie_bounds (p q r1 r2 bound : Nat)
    (h1 : q*r1 + p*r2 ≤ bound) (h2 : p*r1 + q*r2 ≤ bound) :
    (p+q)*(r1+r2) ≤ bound+bound := by
  calc
    _ = (q*r1 + p*r2) + (p*r1 + q*r2) := by
      simp only [Nat.add_mul, Nat.mul_add]
      ac_rfl
    _ ≤ _ := Nat.add_le_add h1 h2

-- q = p + w. Denominator p*q (in probability units).
-- Phase 1 costs 2/pool; phase 2 costs w/(single*pool), per bit per user.
theorem phase_cost (p w m : Nat) :
    2*m*p + m*w = m*(p+(p+w)) := by
  simp only [Nat.add_mul, Nat.mul_add, Nat.two_mul]
  ac_rfl

-- Denominator D*(p+q) for the sum of the two private bits and
-- the surviving shared rate. Compare to 2 + p/D and 2 + q/D.
def sumNum (d p q : Nat) := 2*d*(p+q) + 2*p*q
def sumDen (d p q : Nat) := d*(p+q)

theorem gain_over_no_feedback (d p w : Nat) :
    sumNum d p (p+w) = (2*d+p)*(p+(p+w)) + p*w := by
  simp only [sumNum, Nat.add_mul, Nat.mul_add, Nat.two_mul]
  ac_rfl

theorem gap_to_pooled (d p w : Nat) :
    (2*d+(p+w))*(p+(p+w)) = sumNum d p (p+w) + (p+w)*w := by
  simp only [sumNum, Nat.add_mul, Nat.mul_add, Nat.two_mul]
  ac_rfl

theorem feedback_strictly_helps (d p w : Nat) (hp : 0 < p) (hw : 0 < w) :
    (2*d+p)*(p+(p+w)) < sumNum d p (p+w) := by
  rw [gain_over_no_feedback]
  exact Nat.lt_add_of_pos_right (Nat.mul_pos hp hw)

-- Cross-multiply the two shared rates at equal p and union weights q, q+w.
theorem shared_rate_cross_gap (p q w : Nat) :
    (2*p*(q+w))*(p+q) = (2*p*q)*(p+(q+w)) + 2*p*p*w := by
  simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc, Nat.two_mul]
  ac_rfl

theorem shared_rate_strictly_increases (p q w : Nat) (hp : 0 < p) (hw : 0 < w) :
    (2*p*q)*(p+(q+w)) < (2*p*(q+w))*(p+q) := by
  rw [shared_rate_cross_gap]
  have h : 0 < 2*p*p*w :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hp) hp) hw
  omega

-- One receiver succeeds with probability 1/2 in each case.
theorem half_marginal_examples :
    2*sumNum 4 2 2 = 5*sumDen 4 2 2 ∧
    5*sumNum 4 2 3 = 13*sumDen 4 2 3 ∧
    3*sumNum 4 2 4 = 8*sumDen 4 2 4 := by decide

#print axioms mask_bounds
#print axioms combine_genie_bounds
#print axioms phase_cost
#print axioms gain_over_no_feedback
#print axioms gap_to_pooled
#print axioms feedback_strictly_helps
#print axioms shared_rate_cross_gap
#print axioms shared_rate_strictly_increases
#print axioms half_marginal_examples
end BroadcastFeedbackFamily

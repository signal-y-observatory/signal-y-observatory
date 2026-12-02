import SignalY.LeechFullRankAudit
namespace SignalY.Leech
theorem residue_last_bit_unique (m w free a b : Int)
    (ha : 0 ≤ a ∧ a < 2) (hb : 0 ≤ b ∧ b < 2)
    (h₁ : (24*m+2*w+4*(free+a))%8=4*m)
    (h₂ : (24*m+2*w+4*(free+b))%8=4*m) : a=b := by omega
theorem residue_last_bit_exists (m w free : Int)
    (hm : m=0 ∨ m=1) (hw : w%2=0) :
    ∃ a : Int, (0 ≤ a ∧ a < 2) ∧ (24*m+2*w+4*(free+a))%8=4*m := by
  refine ⟨(-(20*m+2*w)/4-free)%2, by omega, ?_⟩
  omega
#print axioms residue_last_bit_unique
#print axioms residue_last_bit_exists
end SignalY.Leech

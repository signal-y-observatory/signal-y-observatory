import SignalY.LeechGolayAdditionAudit
namespace SignalY.Leech
open SignalY.Recovery SignalY.RecursiveAffine SignalY.AffineProjection SignalY.ThreeLatticeSequence SignalY.AffineLockedLattice SignalY.AffineEuclideanRecovery
theorem golay_inherited_bundle (c d : Nat) (hc : GolayMember c) (hd : GolayMember d)
    {n k : Nat} (s : LockedState Nat Int (coefficientRoot (packMessage (recoverMessage c))) (k+n))
    (p : Word n) (i : Nat) (a b : Int)
    (h : (advance s).relation i a)
    (he : encode (SignalY.FastWidth.width (signedCode a))
      (SignalY.ExtendedCarrier.carrier (SignalY.FastWidth.width (signedCode a)) (signedCode a)) = signedCode b) :
    GolayMember (c ^^^ d) ∧ GolayMember (complementCode c) ∧
    encode24 (recoverMessage (c ^^^ d)) = c ^^^ d ∧
    encode24 (recoverMessage c) = c ∧
    (advance s).relation = coefficientRoot (packMessage (recoverMessage c)) ∧
    (exactStage n k s.carrier p ↔ (advance s).carrier p) ∧
    ((advance s).carrier p ↔ Hull (Image n k s.carrier) p) ∧
    (packMessage (recoverMessage c))[i]? = some b :=
  ⟨golay_add_member c d hc hd, golay_complement c hc,
    codeword_roundtrip _ (golay_add_member c d hc hd),
    locked_member_cycle c hc s p i a b h he⟩
#print axioms golay_inherited_bundle
end SignalY.Leech

import SignalY.NiemeierRecovery
namespace SignalY.NiemeierGlue
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem span_glue (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 : Int)
    (h : (x1 - 5*x0 - 0*x6) % 3 = 0 /\
      (x2 - 6*x0 - 0*x6) % 3 = 0 /\
      (x3 - 3*x0 - 0*x6) % 3 = 0 /\
      (x4 - 4*x0 - 0*x6) % 3 = 0 /\
      (x5 - 2*x0 - 0*x6) % 3 = 0 /\
      (x7 - 0*x0 - 5*x6) % 3 = 0 /\
      (x8 - 0*x0 - 6*x6) % 3 = 0 /\
      (x9 - 0*x0 - 3*x6) % 3 = 0 /\
      (x10 - 0*x0 - 4*x6) % 3 = 0 /\
      (x11 - 0*x0 - 2*x6) % 3 = 0 /\
      (x12 - 1*x0 - 1*x6) % 3 = 0 /\
      (x13 - 5*x0 - 5*x6) % 3 = 0 /\
      (x14 - 6*x0 - 6*x6) % 3 = 0 /\
      (x15 - 3*x0 - 3*x6) % 3 = 0 /\
      (x16 - 4*x0 - 4*x6) % 3 = 0 /\
      (x17 - 2*x0 - 2*x6) % 3 = 0 /\
      (x18 - 1*x0 - 2*x6) % 3 = 0 /\
      (x19 - 5*x0 - 10*x6) % 3 = 0 /\
      (x20 - 6*x0 - 12*x6) % 3 = 0 /\
      (x21 - 3*x0 - 6*x6) % 3 = 0 /\
      (x22 - 4*x0 - 8*x6) % 3 = 0 /\
      (x23 - 2*x0 - 4*x6) % 3 = 0) :
    rowCombination (recoverRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15,x16,x17,x18,x19,x20,x21,x22,x23]) = [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15,x16,x17,x18,x19,x20,x21,x22,x23] := by
  simp [recoverRows, rows, glueRow, q, unit, entry, List.range, List.range.loop]
  rw [row_formula]
  simp only [List.cons.injEq]
  simp only [true_and]
  rcases h with ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22⟩
  repeat' apply And.intro
  all_goals first | trivial | omega

#print axioms span_glue
end SignalY.NiemeierGlue

namespace SignalY.NiemeierGlue
open SignalY.Recovery SignalY.RecursiveAffine SignalY.AffineProjection SignalY.ThreeLatticeSequence SignalY.AffineLockedLattice SignalY.AffineEuclideanRecovery
theorem locked_glue_cycle (v : List Int) (hv : rowCombination (recoverRows v) = v)
    {n k : Nat} (s : LockedState Nat Int (coefficientRoot (recoverRows v)) (k+n))
    (p : Word n) (i : Nat) (a b : Int)
    (h : (advance s).relation i a)
    (hc : encode (SignalY.FastWidth.width (signedCode a))
      (SignalY.ExtendedCarrier.carrier (SignalY.FastWidth.width (signedCode a)) (signedCode a)) = signedCode b) :
    rowCombination (recoverRows v) = v ∧
    (advance s).relation = coefficientRoot (recoverRows v) ∧
    (exactStage n k s.carrier p ↔ (advance s).carrier p) ∧
    ((advance s).carrier p ↔ Hull (Image n k s.carrier) p) ∧
    (recoverRows v)[i]? = some b :=
  recovered_family_cycle rowCombination recoverRows id v hv s p i a b h hc
#print axioms locked_glue_cycle
end SignalY.NiemeierGlue

namespace SignalY.NiemeierGlue
open SignalY.Recovery SignalY.RecursiveAffine SignalY.AffineProjection SignalY.ThreeLatticeSequence SignalY.AffineLockedLattice SignalY.AffineEuclideanRecovery
theorem locked_span_glue_cycle (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 : Int)
    (hspan : (x1 - 5*x0 - 0*x6) % 3 = 0 ∧
      (x2 - 6*x0 - 0*x6) % 3 = 0 ∧
      (x3 - 3*x0 - 0*x6) % 3 = 0 ∧
      (x4 - 4*x0 - 0*x6) % 3 = 0 ∧
      (x5 - 2*x0 - 0*x6) % 3 = 0 ∧
      (x7 - 0*x0 - 5*x6) % 3 = 0 ∧
      (x8 - 0*x0 - 6*x6) % 3 = 0 ∧
      (x9 - 0*x0 - 3*x6) % 3 = 0 ∧
      (x10 - 0*x0 - 4*x6) % 3 = 0 ∧
      (x11 - 0*x0 - 2*x6) % 3 = 0 ∧
      (x12 - 1*x0 - 1*x6) % 3 = 0 ∧
      (x13 - 5*x0 - 5*x6) % 3 = 0 ∧
      (x14 - 6*x0 - 6*x6) % 3 = 0 ∧
      (x15 - 3*x0 - 3*x6) % 3 = 0 ∧
      (x16 - 4*x0 - 4*x6) % 3 = 0 ∧
      (x17 - 2*x0 - 2*x6) % 3 = 0 ∧
      (x18 - 1*x0 - 2*x6) % 3 = 0 ∧
      (x19 - 5*x0 - 10*x6) % 3 = 0 ∧
      (x20 - 6*x0 - 12*x6) % 3 = 0 ∧
      (x21 - 3*x0 - 6*x6) % 3 = 0 ∧
      (x22 - 4*x0 - 8*x6) % 3 = 0 ∧
      (x23 - 2*x0 - 4*x6) % 3 = 0)
    {n k : Nat} (s : LockedState Nat Int (coefficientRoot (recoverRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15,x16,x17,x18,x19,x20,x21,x22,x23])) (k+n))
    (p : Word n) (i : Nat) (a b : Int)
    (h : (advance s).relation i a)
    (hc : encode (SignalY.FastWidth.width (signedCode a))
      (SignalY.ExtendedCarrier.carrier (SignalY.FastWidth.width (signedCode a)) (signedCode a)) = signedCode b) :
    rowCombination (recoverRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15,x16,x17,x18,x19,x20,x21,x22,x23]) = [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15,x16,x17,x18,x19,x20,x21,x22,x23] ∧
    (advance s).relation = coefficientRoot (recoverRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15,x16,x17,x18,x19,x20,x21,x22,x23]) ∧
    (exactStage n k s.carrier p ↔ (advance s).carrier p) ∧
    ((advance s).carrier p ↔ Hull (Image n k s.carrier) p) ∧
    (recoverRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15,x16,x17,x18,x19,x20,x21,x22,x23])[i]? = some b :=
  locked_glue_cycle [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15,x16,x17,x18,x19,x20,x21,x22,x23] (span_glue x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 hspan) s p i a b h hc
#print axioms locked_span_glue_cycle
end SignalY.NiemeierGlue

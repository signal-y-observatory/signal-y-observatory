import SignalY.NiemeierBinding
open SignalY.Recovery SignalY.ThreeLatticeSequence
namespace SignalY.NiemeierGlue

-- Exact coefficient decoding for the actual scaled 24-row basis.
def recoverRows (x : List Int) : List Int :=
  (List.range 24).map fun j =>
    if j = 0 then entry [x] 0 0 else if j = 6 then entry [x] 0 6 else
    (entry [x] 0 j - entry [x] 0 0 * entry rows 0 j -
      entry [x] 0 6 * entry rows 6 j) / 3

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem row_formula (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 c16 c17 c18 c19 c20 c21 c22 c23 : Int) :
    rowCombination [c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c21,c22,c23] = [c0,3*c1 + 5*c0 + 0*c6,3*c2 + 6*c0 + 0*c6,3*c3 + 3*c0 + 0*c6,3*c4 + 4*c0 + 0*c6,3*c5 + 2*c0 + 0*c6,c6,3*c7 + 0*c0 + 5*c6,3*c8 + 0*c0 + 6*c6,3*c9 + 0*c0 + 3*c6,3*c10 + 0*c0 + 4*c6,3*c11 + 0*c0 + 2*c6,3*c12 + 1*c0 + 1*c6,3*c13 + 5*c0 + 5*c6,3*c14 + 6*c0 + 6*c6,3*c15 + 3*c0 + 3*c6,3*c16 + 4*c0 + 4*c6,3*c17 + 2*c0 + 2*c6,3*c18 + 1*c0 + 2*c6,3*c19 + 5*c0 + 10*c6,3*c20 + 6*c0 + 12*c6,3*c21 + 3*c0 + 6*c6,3*c22 + 4*c0 + 8*c6,3*c23 + 2*c0 + 4*c6] := by
  simp [rowCombination, rows, glueRow, q, unit, entry, List.range, List.range.loop]
  <;> omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem recover_row_coefficients (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 c16 c17 c18 c19 c20 c21 c22 c23 : Int) :
    recoverRows (rowCombination [c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c21,c22,c23]) = [c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c21,c22,c23] := by
  rw [row_formula]
  simp [recoverRows, rows, glueRow, q, unit, entry, List.range, List.range.loop]
  <;> omega

-- A coefficient is recovered from an exact original witness, not from
-- a lossy projection alone. The affine shape remains unchanged.
def coefficientCarrier {m : Nat} (f : Nat -> Int -> Word m) (cs : List Int) :
    Word m -> Prop := fun w => Exists fun i => Exists fun z =>
      cs[i]? = some z /\ f i z = w

theorem coefficient_witness {m n : Nat} (path : GuardedHistory.Path m n)
    (f : Nat -> Int -> Word m) (cs : List Int) (x : Word n) :
    GuardedHistory.exactMove path (coefficientCarrier f cs) x <->
    Exists fun i => Exists fun z => cs[i]? = some z /\ GuardedHistory.move path (f i z) = x := by
  rw [GuardedHistory.recover]
  constructor
  · rintro ⟨w,⟨i,z,h,rfl⟩,e⟩
    exact ⟨i,z,h,e⟩
  · rintro ⟨i,z,h,e⟩
    exact ⟨f i z,⟨i,z,h,rfl⟩,e⟩

#print axioms row_formula
#print axioms recover_row_coefficients
#print axioms coefficient_witness
end SignalY.NiemeierGlue

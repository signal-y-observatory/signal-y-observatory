import SignalY.AffineEuclideanRecovery
namespace SignalY.Construction
open SignalY.AffineEuclideanRecovery EuclideanFamilies
def e8Coefficients (v : List Int) : List Int :=
  coeffE8 v[0]! v[1]! v[2]! v[3]! v[4]! v[5]! v[6]! v[7]!
def e8Synthesis (v : List Int) : List Int :=
  synthE8 v[0]! v[1]! v[2]! v[3]! v[4]! v[5]! v[6]! v[7]!
theorem e8_block_span (a b c d e f g h : Int) (hm : E8 [a,b,c,d,e,f,g,h]) :
    e8Synthesis (e8Coefficients [a,b,c,d,e,f,g,h]) = [a,b,c,d,e,f,g,h] := by
  simpa [e8Synthesis,e8Coefficients,coeffE8] using spanE8 a b c d e f g h hm
theorem e8_block_recover (a b c d e f g h : Int) :
    e8Coefficients (e8Synthesis [a,b,c,d,e,f,g,h]) = [a,b,c,d,e,f,g,h] := by
  simpa [e8Coefficients,e8Synthesis,synthE8] using recoverE8 a b c d e f g h
#print axioms e8_block_span
#print axioms e8_block_recover
end SignalY.Construction

namespace SignalY.Construction
open SignalY.AffineEuclideanRecovery EuclideanFamilies
theorem e8_blocks_span (xs : List (List Int))
    (h : ∀ x ∈ xs, ∃ a b c d e f g j : Int, x = [a,b,c,d,e,f,g,j] ∧ E8 x) :
    (xs.map e8Coefficients).map e8Synthesis = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨a,b,c,d,e,f,g,j,rfl,hm⟩ := h x (by simp)
    simp only [List.map_cons]
    rw [e8_block_span a b c d e f g j hm, ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]
theorem e8_blocks_recover (xs : List (List Int))
    (h : ∀ x ∈ xs, ∃ a b c d e f g j : Int, x = [a,b,c,d,e,f,g,j]) :
    (xs.map e8Synthesis).map e8Coefficients = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨a,b,c,d,e,f,g,j,rfl⟩ := h x (by simp)
    simp only [List.map_cons]
    rw [e8_block_recover a b c d e f g j, ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]
#print axioms e8_blocks_span
#print axioms e8_blocks_recover
end SignalY.Construction

namespace SignalY.Construction
open SignalY.AffineEuclideanRecovery EuclideanFamilies SignalY.Recovery SignalY.RecursiveAffine SignalY.AffineProjection SignalY.ThreeLatticeSequence SignalY.AffineLockedLattice
theorem e8_blocks_locked (xs : List (List Int))
    (hm : ∀ x ∈ xs, ∃ a b c d e f g j : Int, x = [a,b,c,d,e,f,g,j] ∧ E8 x)
    {n k : Nat} (l : LockedState Nat Int (coefficientRoot (xs.map e8Coefficients).flatten) (k+n))
    (p : Word n) (i : Nat) (a b : Int)
    (h : (advance l).relation i a)
    (hc : encode (SignalY.FastWidth.width (signedCode a))
      (SignalY.ExtendedCarrier.carrier (SignalY.FastWidth.width (signedCode a)) (signedCode a)) = signedCode b) :
    (xs.map e8Coefficients).map e8Synthesis = xs ∧
    (advance l).relation = coefficientRoot (xs.map e8Coefficients).flatten ∧
    (exactStage n k l.carrier p ↔ (advance l).carrier p) ∧
    ((advance l).carrier p ↔ Hull (Image n k l.carrier) p) ∧
    (xs.map e8Coefficients).flatten[i]? = some b :=
  recovered_family_cycle (fun cs : List (List Int) => cs.map e8Synthesis)
    (fun vs : List (List Int) => vs.map e8Coefficients) List.flatten xs
    (e8_blocks_span xs hm) l p i a b h hc
#print axioms e8_blocks_locked
end SignalY.Construction

namespace SignalY.Construction
open SignalY.AffineEuclideanRecovery EuclideanFamilies
theorem e8_coeff_length (x : List Int) : (e8Coefficients x).length = 8 := by
  simp [e8Coefficients,coeffE8]
theorem e8_flatten_recover (xs ys : List (List Int))
    (hx : ∀ x ∈ xs, x.length = 8) (hy : ∀ y ∈ ys, y.length = 8)
    (h : xs.flatten = ys.flatten) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys =>
      have hl := hy y (by simp)
      have hz := congrArg List.length h
      simp [List.flatten, hl] at hz <;> omega
  | cons x xs ih =>
    cases ys with
    | nil =>
      have hl := hx x (by simp)
      have hz := congrArg List.length h
      simp [List.flatten, hl] at hz <;> omega
    | cons y ys =>
      have hl := hx x (by simp)
      have hr := hy y (by simp)
      have hh := congrArg (List.take 8) h
      simp [List.flatten, hl, hr] at hh
      have ht := congrArg (List.drop 8) h
      simp [List.flatten, hl, hr] at ht
      have he := ih ys (fun z hz => hx z (List.mem_cons_of_mem _ hz)) (fun z hz => hy z (List.mem_cons_of_mem _ hz)) ht
      rw [hh, he]
#print axioms e8_flatten_recover
end SignalY.Construction

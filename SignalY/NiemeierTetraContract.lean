import SignalY.NiemeierRustContract
import SignalY.Tetracode
import SignalY.GuardedHistory
open SignalY.Recovery SignalY.ThreeLatticeSequence
namespace SignalY.GlueAB
theorem locked_tetra_arithmetic {A B : Type} {root : Tracework.Rel A B} {m n : Nat}
    (path : GuardedHistory.Path m n) (s : LockedState A B root m)
    (a b c d : Fin 3) (i j : Fin 4) (hij : i ≠ j)
    (hi : tetra a b i = tetra c d i) (hj : tetra a b j = tetra c d j)
    (z g q : Int) :
    (GuardedHistory.lockedMove path s).relation = root ∧
    (a = c ∧ b = d) ∧ decodeCoeff (3*z+q*g) q g = z := by
  exact ⟨GuardedHistory.locked_history path s, tetra_two_positions a b c d i j hij hi hj, coeff_contract z g q⟩
#print axioms locked_tetra_arithmetic
theorem decode_block (c : Fin 6 -> Int) (g : Int) (lo : 0 <= g) (hi : g < 3) :
    decodePivot (3*c 0+g) = g ∧
    (∀ j : Fin 6, decodeCoeff (3*c j+q j.val*g) (q j.val) (decodePivot (3*c 0+g)) = c j) := by
  have h := pivot_contract (c 0) g lo hi
  refine ⟨h, ?_⟩
  intro j
  rw [h]
  exact coeff_contract (c j) g (q j.val)
#print axioms decode_block
theorem decode_tetra_blocks (c : Fin 4 -> Fin 6 -> Int) (a b : Fin 3) :
    ∀ i : Fin 4,
    let g : Int := (tetra a b i).val
    decodePivot (3*c i 0+g) = g ∧
    (∀ j : Fin 6, decodeCoeff (3*c i j+q j.val*g) (q j.val) (decodePivot (3*c i 0+g)) = c i j) := by
  intro i
  apply decode_block
  · omega
  · have h := (tetra a b i).isLt
    omega
#print axioms decode_tetra_blocks
theorem locked_decode_all {A B : Type} {root : Tracework.Rel A B} {m n : Nat}
    (path : GuardedHistory.Path m n) (s : LockedState A B root m)
    (c : Fin 4 -> Fin 6 -> Int) (a b : Fin 3) :
    (GuardedHistory.lockedMove path s).relation = root ∧
    (∀ i : Fin 4,
      let g : Int := (tetra a b i).val
      decodePivot (3*c i 0+g) = g ∧
      (∀ j : Fin 6, decodeCoeff (3*c i j+q j.val*g) (q j.val) (decodePivot (3*c i 0+g)) = c i j)) :=
  ⟨GuardedHistory.locked_history path s, decode_tetra_blocks c a b⟩
#print axioms locked_decode_all
theorem locked_decoded_witness {m n : Nat} (cs : List Int)
    (path : GuardedHistory.Path m n)
    (s : LockedState Nat Int (SignalY.AffineEuclideanRecovery.coefficientRoot cs) m)
    (c : Fin 6 -> Int) (g : Int) (lo : 0 <= g) (hi : g < 3)
    (j : Fin 6) (offset : Nat)
    (h : cs[offset+j.val]? = some (c j)) :
    (GuardedHistory.lockedMove path s).relation (offset+j.val)
      (decodeCoeff (3*c j+q j.val*g) (q j.val) (decodePivot (3*c 0+g))) := by
  rw [(decode_block c g lo hi).2 j, GuardedHistory.locked_history path s]
  exact h
#print axioms locked_decoded_witness
theorem locked_witness_iff {m n : Nat} (cs : List Int)
    (path : GuardedHistory.Path m n)
    (s : LockedState Nat Int (SignalY.AffineEuclideanRecovery.coefficientRoot cs) m)
    (c : Fin 6 -> Int) (g : Int) (lo : 0 <= g) (hi : g < 3)
    (j : Fin 6) (offset : Nat) :
    (GuardedHistory.lockedMove path s).relation (offset+j.val)
      (decodeCoeff (3*c j+q j.val*g) (q j.val) (decodePivot (3*c 0+g))) ↔
    cs[offset+j.val]? = some (c j) := by
  rw [(decode_block c g lo hi).2 j, GuardedHistory.locked_history path s]
  rfl
#print axioms locked_witness_iff
theorem locked_tetra_witnesses {m n : Nat} (cs : List Int)
    (path : GuardedHistory.Path m n)
    (s : LockedState Nat Int (SignalY.AffineEuclideanRecovery.coefficientRoot cs) m)
    (c : Fin 4 -> Fin 6 -> Int) (a b : Fin 3) :
    ∀ (i : Fin 4) (j : Fin 6),
      let g : Int := (tetra a b i).val
      (GuardedHistory.lockedMove path s).relation (6*i.val+j.val)
        (decodeCoeff (3*c i j+q j.val*g) (q j.val) (decodePivot (3*c i 0+g))) ↔
      cs[6*i.val+j.val]? = some (c i j) := by
  intro i j
  apply locked_witness_iff
  · omega
  · have h := (tetra a b i).isLt
    omega
#print axioms locked_tetra_witnesses
set_option maxHeartbeats 2000000 in
open SignalY.AffineEuclideanRecovery in
theorem affine_e6_decode {m n : Nat} (cs : List Int)
    (path : GuardedHistory.Path m n)
    (s : LockedState Nat Int (coefficientRoot cs) m)
    (c : Fin 6 -> Int) (g : Int) (lo : 0 <= g) (hi : g < 3)
    (j : Fin 6) (offset : Nat) :
    (GuardedHistory.lockedMove path s).relation = coefficientRoot cs ∧
    (∀ x0 x1 x2 x3 x4 x5 x6 x7 : Int,
      synthE6 (3*c 0+g) (3*c 1+5*g) (3*c 2+6*g)
        (3*c 3+3*g) (3*c 4+4*g) (3*c 5+2*g) =
        [x0,x1,x2,x3,x4,x5,x6,x7] →
      coeffE6 x0 x1 x2 x3 x4 x5 x6 x7 =
        [3*c 0+g,3*c 1+5*g,3*c 2+6*g,3*c 3+3*g,3*c 4+4*g,3*c 5+2*g]) ∧
    ((GuardedHistory.lockedMove path s).relation (offset+j.val)
      (decodeCoeff (3*c j+q j.val*g) (q j.val) (decodePivot (3*c 0+g))) ↔
      cs[offset+j.val]? = some (c j)) := by
  refine ⟨GuardedHistory.locked_history path s, ?_, locked_witness_iff cs path s c g lo hi j offset⟩
  intro x0 x1 x2 x3 x4 x5 x6 x7 h
  simp only [synthE6, List.cons.injEq, and_true] at h
  rcases h with ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩
  subst x0; subst x1; subst x2; subst x3; subst x4; subst x5; subst x6; subst x7
  exact recoverE6 (3*c 0+g) (3*c 1+5*g) (3*c 2+6*g) (3*c 3+3*g) (3*c 4+4*g) (3*c 5+2*g)
#print axioms affine_e6_decode
theorem e6_extraction_bounds (a e f g h i : Int)
    (ha : -2^63 <= a ∧ a < 2^63) (he : -2^63 <= e ∧ e < 2^63)
    (hf : -2^63 <= f ∧ f < 2^63) (hg : -2^63 <= g ∧ g < 2^63)
    (hh : -2^63 <= h ∧ h < 2^63) (hi : -2^63 <= i ∧ i < 2^63) :
    ∀ z ∈ [-a-e+f+g+h+3*i,a+e+f+g+h+3*i,
      2*(g+h+2*i),2*(h+i),2*(a+i),2*(-a+i)],
      -2^127 <= z ∧ z < 2^127 := by
  intro z hz
  simp at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
#print axioms e6_extraction_bounds
theorem e6_exact_division (z : Int) (h : z % 4 = 0) :
    4 * (z / 4) = z := by omega
theorem e6_checked_quotient (z : Int) (h : z % 4 = 0) :
    (-2^63 <= z / 4 ∧ z / 4 < 2^63) ↔
    (-4 * 2^63 <= z ∧ z < 4 * 2^63) := by omega
#print axioms e6_exact_division
#print axioms e6_checked_quotient
theorem affine_checked_extraction {m n : Nat} (cs : List Int)
    (path : GuardedHistory.Path m n)
    (s : LockedState Nat Int (SignalY.AffineEuclideanRecovery.coefficientRoot cs) m)
    (z : Int) (h : z % 4 = 0) :
    (GuardedHistory.lockedMove path s).relation =
      SignalY.AffineEuclideanRecovery.coefficientRoot cs ∧
    4 * (z / 4) = z ∧
    ((-2^63 <= z / 4 ∧ z / 4 < 2^63) ↔
      (-4 * 2^63 <= z ∧ z < 4 * 2^63)) :=
  ⟨GuardedHistory.locked_history path s, e6_exact_division z h, e6_checked_quotient z h⟩
#print axioms affine_checked_extraction
theorem affine_reject_nondivisible {m n : Nat} (cs : List Int)
    (path : GuardedHistory.Path m n)
    (s : LockedState Nat Int (SignalY.AffineEuclideanRecovery.coefficientRoot cs) m)
    (z : Int) :
    (GuardedHistory.lockedMove path s).relation =
      SignalY.AffineEuclideanRecovery.coefficientRoot cs ∧
    (z % 4 ≠ 0 ↔ ¬ ∃ k : Int, z = 4*k) := by
  refine ⟨GuardedHistory.locked_history path s, ?_⟩
  constructor
  · intro h ⟨k,hk⟩
    omega
  · intro h hz
    exact h ⟨z/4, by omega⟩
#print axioms affine_reject_nondivisible
theorem checked_extraction_iff (z : Int) :
    (z % 4 = 0 ∧ -2^63 <= z / 4 ∧ z / 4 < 2^63) ↔
    ∃ k : Int, z = 4*k ∧ -2^63 <= k ∧ k < 2^63 := by
  constructor
  · intro h
    exact ⟨z/4, by omega, h.2⟩
  · intro ⟨k,hk,lo,hi⟩
    omega
#print axioms checked_extraction_iff
theorem checked_glue_iff (k q g : Int) :
    ((k-q*g)%3 = 0 ∧ -2^63 <= decodeCoeff k q g ∧ decodeCoeff k q g < 2^63) ↔
    ∃ c : Int, k = 3*c+q*g ∧ -2^63 <= c ∧ c < 2^63 := by
  unfold decodeCoeff
  constructor
  · intro h
    exact ⟨(k-q*g)/3, by omega, h.2⟩
  · intro ⟨c,hc,lo,hi⟩
    omega
#print axioms checked_glue_iff
theorem checked_glue_unique (k q g : Int)
    (h : (k-q*g)%3 = 0 ∧ -2^63 <= decodeCoeff k q g ∧ decodeCoeff k q g < 2^63) :
    ∃ c : Int, (k = 3*c+q*g ∧ -2^63 <= c ∧ c < 2^63) ∧
      ∀ d : Int, k = 3*d+q*g → d = c := by
  obtain ⟨c,hc,lo,hi⟩ := (checked_glue_iff k q g).mp h
  exact ⟨c,⟨hc,lo,hi⟩,fun d hd => by omega⟩
#print axioms checked_glue_unique
theorem checked_block_unique (k : Fin 6 -> Int) (g : Int)
    (h : ∀ j, (k j-q j.val*g)%3 = 0 ∧
      -2^63 <= decodeCoeff (k j) (q j.val) g ∧
      decodeCoeff (k j) (q j.val) g < 2^63) :
    ∃ c : Fin 6 -> Int,
      (∀ j, k j = 3*c j+q j.val*g ∧ -2^63 <= c j ∧ c j < 2^63) ∧
      ∀ d : Fin 6 -> Int, (∀ j, k j = 3*d j+q j.val*g) → d = c := by
  refine ⟨fun j => decodeCoeff (k j) (q j.val) g, ?_, ?_⟩
  · intro j
    have hj := h j
    have hs := coeff_sound (k j) (q j.val) g hj.1
    exact ⟨hs.symm,hj.2⟩
  · intro d hd
    funext j
    rw [hd j]
    exact (coeff_contract (d j) g (q j.val)).symm
#print axioms checked_block_unique
theorem affine_block_recovery {m n : Nat} (cs : List Int)
    (path : GuardedHistory.Path m n)
    (s : LockedState Nat Int (SignalY.AffineEuclideanRecovery.coefficientRoot cs) m)
    (k : Fin 6 -> Int) (g : Int) (offset : Nat)
    (h : ∀ j, (k j-q j.val*g)%3 = 0 ∧
      -2^63 <= decodeCoeff (k j) (q j.val) g ∧
      decodeCoeff (k j) (q j.val) g < 2^63)
    (hw : ∀ j, cs[offset+j.val]? = some (decodeCoeff (k j) (q j.val) g)) :
    (GuardedHistory.lockedMove path s).relation =
      SignalY.AffineEuclideanRecovery.coefficientRoot cs ∧
    ∃ c : Fin 6 -> Int,
      (∀ j, k j = 3*c j+q j.val*g ∧
        (GuardedHistory.lockedMove path s).relation (offset+j.val) (c j)) ∧
      ∀ d : Fin 6 -> Int, (∀ j, k j = 3*d j+q j.val*g) → d = c := by
  refine ⟨GuardedHistory.locked_history path s, fun j => decodeCoeff (k j) (q j.val) g, ?_, ?_⟩
  · intro j
    refine ⟨(coeff_sound (k j) (q j.val) g (h j).1).symm, ?_⟩
    rw [GuardedHistory.locked_history path s]
    exact hw j
  · intro d hd
    funext j
    rw [hd j]
    exact (coeff_contract (d j) g (q j.val)).symm
#print axioms affine_block_recovery
def packedWitness (c : Fin 4 -> Fin 6 -> Int) (a b : Fin 3) : List Int :=
  List.ofFn (fun i : Fin 28 =>
    if h : i.val < 24 then c ⟨i.val/6, by omega⟩ ⟨i.val%6, by omega⟩
    else ((tetra a b ⟨i.val-24, by omega⟩).val : Int))
theorem packed_coefficient (c : Fin 4 -> Fin 6 -> Int) (a b : Fin 3)
    (i : Fin 4) (j : Fin 6) :
    (packedWitness c a b)[6*i.val+j.val]? = some (c i j) := by
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
  rcases hi with rfl | rfl | rfl | rfl <;>
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
#print axioms packed_coefficient
end SignalY.GlueAB

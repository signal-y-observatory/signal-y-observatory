import SignalY.AffineLockBundle
namespace SignalY.Leech
-- Binary cyclic Golay generator: x^11 + x^9 + x^7 + x^6 + x^5 + x + 1.
def generator : Nat := 2787
private def encodedPrefix (m k : Nat) : Nat :=
  (List.range k).foldl (fun a i => if m.testBit i then a ^^^ (generator <<< i) else a) 0

def encode23 (m : Nat) : Nat := encodedPrefix m 12
def weight (x : Nat) : Nat := (List.range 24).foldl (fun a i => a + if x.testBit i then 1 else 0) 0
def encode24 (m : Nat) : Nat :=
  let c := encode23 m
  c + (weight c % 2) * 2^23
theorem zero_code : encode24 0 = 0 := by decide
theorem generator_weight : weight (encode24 1) = 8 := by decide
#print axioms zero_code
#print axioms generator_weight
end SignalY.Leech
namespace SignalY.Leech
def messages : List Nat := List.range 4096
def codewords : List Nat := messages.map encode24
end SignalY.Leech
namespace SignalY.Leech
private def reverseStep (a : Nat × Nat) (i : Nat) : Nat × Nat :=
  if a.1.testBit (i+11) then (a.1 ^^^ (generator <<< i), a.2 + 2^i) else a

private def decodeFrom (k c acc : Nat) : Nat :=
  ((List.range k).reverse.foldl reverseStep (c, acc)).2

def recoverMessage (c : Nat) : Nat := decodeFrom 12 (c % 2^23) 0

namespace KernelDecoder
private theorem prefix_succ (m k : Nat) :
    encodedPrefix m (k+1) = if m.testBit k then encodedPrefix m k ^^^ (generator <<< k) else encodedPrefix m k := by
  simp only [encodedPrefix, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem prefix_bound (m k : Nat) : encodedPrefix m k < 2^(k+11) := by
  induction k with
  | zero => change 0 < 2048; decide
  | succ k ih =>
    rw [prefix_succ]
    have hle : 2^(k+11) ≤ 2^(k+1+11) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have ha := Nat.lt_of_lt_of_le ih hle
    split
    · apply Nat.xor_lt_two_pow ha
      rw [Nat.shiftLeft_eq, show k+1+11 = 12+k by omega, Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right (by decide : generator < 2^12) (Nat.two_pow_pos _)
    · exact ha

private theorem generator_pivot (k : Nat) : (generator <<< k).testBit (k+11) = true := by
  rw [Nat.testBit_shiftLeft]
  have hk : k ≤ k+11 := by omega
  have hs : k+11-k = 11 := by omega
  simp only [hk, hs, decide_true, Bool.true_and]
  decide

private theorem prefix_pivot (m k : Nat) :
    (encodedPrefix m (k+1)).testBit (k+11) = m.testBit k := by
  have hlo := Nat.testBit_lt_two_pow (prefix_bound m k)
  rw [prefix_succ]
  cases m.testBit k
  · exact hlo
  · rw [show (if true then encodedPrefix m k ^^^ (generator <<< k) else encodedPrefix m k) =
          encodedPrefix m k ^^^ (generator <<< k) by rfl,
        Nat.testBit_xor, hlo, generator_pivot]
    rfl

private theorem reverse_prefix_step (m k acc : Nat) :
    reverseStep (encodedPrefix m (k+1), acc) k =
      (encodedPrefix m k, acc + if m.testBit k then 2^k else 0) := by
  unfold reverseStep
  dsimp only
  rw [prefix_pivot, prefix_succ]
  cases m.testBit k <;> simp [Nat.xor_assoc]

private theorem retained_increment (m k : Nat) :
    (if m.testBit k then 2^k else 0) + m % 2^k = m % 2^(k+1) := by
  rw [Nat.mod_pow_succ, Nat.testBit_eq_decide_div_mod_eq]
  have h : m / 2^k % 2 < 2 := Nat.mod_lt _ (by decide)
  have e : m / 2^k % 2 = 0 ∨ m / 2^k % 2 = 1 := by omega
  rcases e with e | e <;> simp [e, Nat.add_comm]

-- Only the highest remaining generator can contribute this pivot bit.
-- Cancellation restores the lower prefix and retains the recovered bit in acc.
theorem reverse_prefix (m k acc : Nat) :
    (List.range k).reverse.foldl reverseStep (encodedPrefix m k, acc) =
      (0, acc + m % 2^k) := by
  induction k generalizing acc with
  | zero => simp [encodedPrefix, Nat.mod_one]
  | succ k ih =>
    simp only [List.range_succ, List.reverse_append, List.reverse_singleton,
      List.singleton_append, List.foldl_cons, reverse_prefix_step, ih, Nat.add_assoc,
      retained_increment]

private theorem recover_prefix_result (m k acc : Nat) :
    decodeFrom k (encodedPrefix m k) acc = acc + m % 2^k :=
  congrArg (fun p : Nat × Nat => p.2) (reverse_prefix m k acc)

theorem roundtrip (m : Nat) (hm : m < 4096) : recoverMessage (encode24 m) = m := by
  have h : encode23 m < 2^23 := prefix_bound m 12
  have hp : encode24 m % 2^23 = encode23 m :=
    (Nat.add_mul_mod_self_right (encode23 m) (weight (encode23 m) % 2) (2^23)).trans
      (Nat.mod_eq_of_lt h)
  have first : recoverMessage (encode24 m) = decodeFrom 12 (encode23 m) 0 :=
    congrArg (fun c : Nat => decodeFrom 12 c 0) hp
  have last : 0 + m % 2^12 = m :=
    (Nat.zero_add _).trans (Nat.mod_eq_of_lt (show m < 2^12 from hm))
  exact first.trans ((recover_prefix_result m 12 0).trans last)

#print axioms reverse_prefix
#print axioms roundtrip
end KernelDecoder

theorem golay_recovery : messages.all (fun m => recoverMessage (encode24 m) == m) = true := by
  apply List.all_eq_true.mpr
  intro m hm
  exact beq_iff_eq.mpr (KernelDecoder.roundtrip m (List.mem_range.mp hm))
#print axioms golay_recovery

-- A common encoded endpoint has only one admissible message witness.
theorem encode24_eq_iff (m n : Nat) (hm : m < 4096) (hn : n < 4096) :
    encode24 m = encode24 n ↔ m = n := by
  constructor
  · intro h
    exact (KernelDecoder.roundtrip m hm).symm.trans
      ((congrArg recoverMessage h).trans (KernelDecoder.roundtrip n hn))
  · exact congrArg encode24

private theorem eraseDups_preserves_nodup {xs : List Nat} (hx : xs.Nodup) :
    xs.eraseDups = xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    obtain ⟨ha, ht⟩ := List.nodup_cons.mp hx
    have hf : xs.filter (fun b => !(b == a)) = xs := by
      apply List.filter_eq_self.mpr
      intro b hb
      have hne : b ≠ a := fun h => ha (h ▸ hb)
      simpa using hne
    rw [List.eraseDups_cons, hf, ih ht]

theorem codewords_nodup : codewords.Nodup := by
  unfold codewords
  apply List.pairwise_map.mpr
  exact (List.nodup_range (n := 4096)).imp_of_mem (fun hm hn hne he =>
    hne ((encode24_eq_iff _ _ (List.mem_range.mp hm) (List.mem_range.mp hn)).mp he))

theorem golay_distinct : codewords.eraseDups.length = 4096 :=
  (congrArg List.length (eraseDups_preserves_nodup codewords_nodup)).trans
    ((List.length_map _).trans List.length_range)

#print axioms encode24_eq_iff
#print axioms codewords_nodup
#print axioms golay_distinct
end SignalY.Leech
namespace SignalY.Leech.KernelMovement
private def step (message accum i : Nat) : Nat :=
  if message.testBit i then accum ^^^ (generator <<< i) else accum

private theorem step_xor (m n a b i : Nat) :
    step (m ^^^ n) (a ^^^ b) i = step m a i ^^^ step n b i := by
  apply Nat.eq_of_testBit_eq
  intro j
  unfold step
  rw [Nat.testBit_xor m n i]
  cases hm : m.testBit i <;> cases hn : n.testBit i <;>
    simp only [Bool.false_xor, Bool.true_xor, Bool.not_true,
      Bool.not_false, Bool.false_eq_true, ↓reduceIte, Nat.testBit_xor] <;>
    cases ha : a.testBit j <;> cases hb : b.testBit j <;>
    cases hg : (generator <<< i).testBit j <;> simp_all

private theorem fold_xor (is : List Nat) (m n a b : Nat) :
    is.foldl (step (m ^^^ n)) (a ^^^ b) =
      is.foldl (step m) a ^^^ is.foldl (step n) b := by
  induction is generalizing a b with
  | nil => rfl
  | cons i is ih =>
    simp only [List.foldl_cons, step_xor]
    exact ih _ _

theorem encode23_xor (m n : Nat) :
    encode23 (m ^^^ n) = encode23 m ^^^ encode23 n :=
  fold_xor (List.range 12) m n 0 0

#print axioms encode23_xor

private theorem stepWidth (m acc i : Nat) (ha : acc < 2^23) (hi : i < 12) :
    step m acc i < 2^23 := by
  unfold step
  split
  · apply Nat.xor_lt_two_pow ha
    rw [Nat.shiftLeft_eq]
    calc
      generator * 2^i ≤ generator * 2^11 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
      _ < 2^23 := by decide
  · exact ha

private theorem foldWidth (is : List Nat) (m a : Nat) (ha : a < 2^23)
    (hi : ∀ i ∈ is, i < 12) : is.foldl (step m) a < 2^23 := by
  induction is generalizing a with
  | nil => exact ha
  | cons i is ih =>
    simp only [List.foldl_cons]
    exact ih _ (stepWidth m a i ha (hi i (by simp))) (by
      intro j hj
      exact hi j (by simp [hj]))

theorem encode23_width (m : Nat) : encode23 m < 2^23 :=
  foldWidth (List.range 12) m 0 (by decide) (fun _ h => List.mem_range.mp h)

private def weightStep (w a i : Nat) : Nat := a + if w.testBit i then 1 else 0

private theorem foldParity (is : List Nat) (x y a b c : Nat)
    (h : c % 2 = (a+b) % 2) :
    (is.foldl (weightStep (x ^^^ y)) c) % 2 =
      (is.foldl (weightStep x) a + is.foldl (weightStep y) b) % 2 := by
  induction is generalizing a b c with
  | nil => exact h
  | cons i is ih =>
    simp only [List.foldl_cons]
    apply ih
    unfold weightStep
    rw [Nat.testBit_xor x y i]
    cases x.testBit i <;> cases y.testBit i <;> simp <;> omega

theorem weight_parity_xor (x y : Nat) :
    weight (x ^^^ y) % 2 = (weight x % 2) ^^^ (weight y % 2) := by
  have h : weight (x ^^^ y) % 2 = (weight x + weight y) % 2 :=
    foldParity (List.range 24) x y 0 0 0 rfl
  rw [h, Nat.add_mod (weight x) (weight y)]
  have hx : weight x % 2 < 2 := Nat.mod_lt _ (by decide)
  have hy : weight y % 2 < 2 := Nat.mod_lt _ (by decide)
  have ex : weight x % 2 = 0 ∨ weight x % 2 = 1 := by omega
  have ey : weight y % 2 = 0 ∨ weight y % 2 = 1 := by omega
  rcases ex with ex | ex <;> rcases ey with ey | ey <;> rw [ex, ey] <;> rfl

private theorem encode24_bit (m i : Nat) :
    (encode24 m).testBit i =
      if i < 23 then (encode23 m).testBit i else (weight (encode23 m) % 2).testBit (i-23) := by
  unfold encode24
  rw [Nat.add_comm, Nat.mul_comm (weight (encode23 m) % 2)]
  exact Nat.testBit_two_pow_mul_add _ (encode23_width m) i

theorem encode24_xor (m n : Nat) :
    encode24 (m ^^^ n) = encode24 m ^^^ encode24 n := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor, encode24_bit, encode24_bit, encode24_bit, encode23_xor]
  by_cases hi : i < 23
  · simp [hi]
  · simp [hi, weight_parity_xor]

#print axioms encode23_width
#print axioms weight_parity_xor
#print axioms encode24_xor
theorem encode24_width (m : Nat) : encode24 m < 2^24 := by
  have hc := encode23_width m
  have hp : weight (encode23 m) % 2 < 2 := Nat.mod_lt _ (by decide)
  change encode23 m + (weight (encode23 m) % 2) * 8388608 < 16777216
  omega

#print axioms encode24_width
end SignalY.Leech.KernelMovement

namespace SignalY.Leech
def basisCodewords : List Nat := (List.range 12).map (fun i => encode24 (2^i))
def binaryStep (m i : Nat) : Bool :=
  encode24 (m ^^^ (2^i)) == (encode24 m ^^^ encode24 (2^i))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem golay_basis_closure : messages.all (fun m => (List.range 12).all (binaryStep m)) = true := by
  apply List.all_eq_true.mpr
  intro m _
  apply List.all_eq_true.mpr
  intro i _
  exact beq_iff_eq.mpr (KernelMovement.encode24_xor m (2^i))
#print axioms golay_basis_closure
end SignalY.Leech
namespace SignalY.Leech
open SignalY.Recovery SignalY.RecursiveAffine SignalY.AffineProjection SignalY.ThreeLatticeSequence SignalY.AffineLockedLattice SignalY.AffineEuclideanRecovery
def packMessage (m : Nat) : List Int := [Int.ofNat m]
theorem locked_golay_cycle (c : Nat) (hv : encode24 (recoverMessage c) = c)
    {n k : Nat} (s : LockedState Nat Int (coefficientRoot (packMessage (recoverMessage c))) (k+n))
    (p : Word n) (i : Nat) (a b : Int)
    (h : (advance s).relation i a)
    (hc : encode (SignalY.FastWidth.width (signedCode a))
      (SignalY.ExtendedCarrier.carrier (SignalY.FastWidth.width (signedCode a)) (signedCode a)) = signedCode b) :
    encode24 (recoverMessage c) = c ∧
    (advance s).relation = coefficientRoot (packMessage (recoverMessage c)) ∧
    (exactStage n k s.carrier p ↔ (advance s).carrier p) ∧
    ((advance s).carrier p ↔ Hull (Image n k s.carrier) p) ∧
    (packMessage (recoverMessage c))[i]? = some b :=
  recovered_family_cycle encode24 recoverMessage packMessage c hv s p i a b h hc
#print axioms locked_golay_cycle
end SignalY.Leech
namespace SignalY.Leech
theorem message_roundtrip (m : Nat) (hm : m < 4096) : recoverMessage (encode24 m) = m := by
  have h := List.all_eq_true.mp golay_recovery m (by simpa [messages] using hm)
  exact beq_iff_eq.mp h
def GolayMember (c : Nat) : Prop := ∃ m : Nat, m < 4096 ∧ encode24 m = c
theorem codeword_roundtrip (c : Nat) (h : GolayMember c) : encode24 (recoverMessage c) = c := by
  obtain ⟨m,hm,rfl⟩ := h
  rw [message_roundtrip m hm]
#print axioms message_roundtrip
#print axioms codeword_roundtrip
end SignalY.Leech
namespace SignalY.Leech
open SignalY.Recovery SignalY.RecursiveAffine SignalY.AffineProjection SignalY.ThreeLatticeSequence SignalY.AffineLockedLattice SignalY.AffineEuclideanRecovery
theorem locked_member_cycle (c : Nat) (hv : GolayMember c)
    {n k : Nat} (s : LockedState Nat Int (coefficientRoot (packMessage (recoverMessage c))) (k+n))
    (p : Word n) (i : Nat) (a b : Int)
    (h : (advance s).relation i a)
    (hc : encode (SignalY.FastWidth.width (signedCode a))
      (SignalY.ExtendedCarrier.carrier (SignalY.FastWidth.width (signedCode a)) (signedCode a)) = signedCode b) :
    encode24 (recoverMessage c) = c ∧
    (advance s).relation = coefficientRoot (packMessage (recoverMessage c)) ∧
    (exactStage n k s.carrier p ↔ (advance s).carrier p) ∧
    ((advance s).carrier p ↔ Hull (Image n k s.carrier) p) ∧
    (packMessage (recoverMessage c))[i]? = some b :=
  locked_golay_cycle c (codeword_roundtrip c hv) s p i a b h hc
#print axioms locked_member_cycle
end SignalY.Leech
namespace SignalY.Leech
-- Integer coordinates scaled by sqrt(8).
def residueWord (x : Fin 24 → Int) (m : Int) : Nat :=
  (List.range 24).foldl (fun a i =>
    if (x ⟨i % 24, Nat.mod_lt _ (by decide)⟩ - m) % 4 = 2 then a + 2^i else a) 0
def LeechMember (x : Fin 24 → Int) : Prop :=
  ∃ m : Int, (m = 0 ∨ m = 1) ∧
    (∀ i, x i % 2 = m) ∧
    GolayMember (residueWord x m) ∧
    ((List.range 24).foldl (fun a i => a + x ⟨i % 24, Nat.mod_lt _ (by decide)⟩) 0) % 8 = 4*m
theorem leech_zero : LeechMember (fun _ => 0) := by
  refine ⟨0, Or.inl rfl, ?_, ?_, ?_⟩
  · intro i; rfl
  · exact ⟨0, by decide, by decide⟩
  · decide
#print axioms leech_zero
end SignalY.Leech
namespace SignalY.Leech
theorem parity_add (a b m n : Int) (ha : a % 2 = m) (hb : b % 2 = n) :
    (a+b)%2 = (m+n)%2 := by rw [Int.add_emod,ha,hb]
theorem parity_neg (a m : Int) (ha : a%2=m) (hm : m=0 ∨ m=1) :
    (-a)%2=m := by omega
theorem leech_common_parity (x y : Fin 24 → Int) (hx : LeechMember x) (hy : LeechMember y) :
    ∃ p : Int, (p=0 ∨ p=1) ∧ ∀ i, (x i+y i)%2=p := by
  obtain ⟨m,hm,hx,_,_⟩ := hx
  obtain ⟨n,hn,hy,_,_⟩ := hy
  refine ⟨(m+n)%2, by omega, ?_⟩
  intro i
  exact parity_add (x i) (y i) m n (hx i) (hy i)
#print axioms parity_add
#print axioms parity_neg
#print axioms leech_common_parity
end SignalY.Leech
namespace SignalY.Leech
def affineThird (a b : Fin 24 → Int) : Fin 24 → Int := fun i => 2*a i-b i
theorem affine_parity (a b : Fin 24 → Int) (ha : LeechMember a) (hb : LeechMember b) :
    ∃ m : Int, (m=0 ∨ m=1) ∧
      (∀ i, b i % 2=m) ∧ (∀ i, affineThird a b i % 2=m) := by
  obtain ⟨m,hm,hb,_,_⟩ := hb
  refine ⟨m,hm,hb,?_⟩
  intro i
  have h := hb i
  unfold affineThird
  omega
#print axioms affine_parity
end SignalY.Leech
namespace SignalY.Leech
theorem affine_sum_residue (a b m n : Int) (ha : a%8=4*m) (hb : b%8=4*n)
    (hm : m=0 ∨ m=1) (hn : n=0 ∨ n=1) :
    (2*a-b)%8=4*n := by omega
theorem affine_coordinate_residue (a b m n : Int) (ha : a%2=m) (hb : b%2=n)
    (hm : m=0 ∨ m=1) (hn : n=0 ∨ n=1) :
    (2*a-b-n)%4 = (2*(m-n)-(b-n))%4 := by omega
#print axioms affine_sum_residue
#print axioms affine_coordinate_residue
end SignalY.Leech
namespace SignalY.Leech
def complementCode (c : Nat) : Nat := (2^24-1) ^^^ c

namespace KernelMovement
theorem complement_witness : encode24 (recoverMessage (2^24-1)) = 2^24-1 := by
  have h : recoverMessage (2^24-1) = 3189 := by decide
  rw [h]
  decide

theorem encode_complement (m : Nat) :
    encode24 (m ^^^ recoverMessage (2^24-1)) = complementCode (encode24 m) := by
  rw [encode24_xor, complement_witness, complementCode, Nat.xor_comm]

private theorem mask_sub (x : Nat) (hx : x < 2^24) :
    complementCode x = 2^24 - (x+1) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [complementCode, Nat.testBit_xor, Nat.testBit_two_pow_sub_one,
      Nat.testBit_two_pow_sub_succ hx]
  by_cases hi : i < 24
  · simp [hi]
  · have hx' : x < 2^i := Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega))
    simp [hi, Nat.testBit_lt_two_pow hx']

theorem encoded_complement_sum (m : Nat) :
    complementCode (encode24 m) + encode24 m = 2^24-1 := by
  have h := encode24_width m
  rw [mask_sub _ h]
  omega

#print axioms complement_witness
#print axioms encode_complement
#print axioms encoded_complement_sum
end KernelMovement

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem golay_complement_check : messages.all (fun m =>
  encode24 (m ^^^ recoverMessage (2^24-1)) == complementCode (encode24 m)) = true := by
  apply List.all_eq_true.mpr
  intro m _
  exact beq_iff_eq.mpr (KernelMovement.encode_complement m)
theorem golay_complement (c : Nat) (hc : GolayMember c) : GolayMember (complementCode c) := by
  obtain ⟨m,hm,rfl⟩ := hc
  refine ⟨m ^^^ recoverMessage (2^24-1), ?_, ?_⟩
  · apply Nat.xor_lt_two_pow (n := 12)
    · omega
    · decide
  · exact beq_iff_eq.mp (List.all_eq_true.mp golay_complement_check m (by simpa [messages] using hm))
#print axioms golay_complement
end SignalY.Leech
namespace SignalY.Leech
theorem affine_residue_membership (a b : Fin 24 → Int) (m n : Int)
    (hb : GolayMember (residueWord b n))
    (h : residueWord (affineThird a b) n =
      if m = n then residueWord b n else complementCode (residueWord b n)) :
    GolayMember (residueWord (affineThird a b) n) := by
  rw [h]
  split
  · exact hb
  · exact golay_complement _ hb
#print axioms affine_residue_membership
end SignalY.Leech
namespace SignalY.Leech
theorem affine_same_residue (a b : Fin 24 → Int) (m : Int)
    (ha : ∀ i, a i % 2 = m) (hb : ∀ i, b i % 2 = m)
    (hm : m=0 ∨ m=1) :
    residueWord (affineThird a b) m = residueWord b m := by
  unfold residueWord
  congr 1
  funext acc i
  have h := affine_coordinate_residue (a ⟨i%24, Nat.mod_lt _ (by decide)⟩)
    (b ⟨i%24, Nat.mod_lt _ (by decide)⟩) m m (ha _) (hb _) hm hm
  unfold affineThird
  have e : (2*a ⟨i%24, Nat.mod_lt _ (by decide)⟩-b ⟨i%24, Nat.mod_lt _ (by decide)⟩-m)%4 = 2 ↔
      (b ⟨i%24, Nat.mod_lt _ (by decide)⟩-m)%4 = 2 := by omega
  by_cases hb2 : (b ⟨i%24, Nat.mod_lt _ (by decide)⟩-m)%4 = 2
  · simp only [if_pos hb2, if_pos (e.mpr hb2)]
  · have hn := fun h2 => hb2 (e.mp h2)
    simp only [if_neg hb2, if_neg hn]
#print axioms affine_same_residue
end SignalY.Leech
namespace SignalY.Leech
theorem affine_opposite_coordinate (a b m n : Int)
    (ha : a%2=m) (hb : b%2=n)
    (hm : m=0 ∨ m=1) (hn : n=0 ∨ n=1) (hne : m ≠ n) :
    (2*a-b-n)%4=2 ↔ (b-n)%4≠2 := by omega
theorem affine_same_membership (a b : Fin 24 → Int) (m : Int)
    (ha : ∀ i, a i%2=m) (hb : ∀ i, b i%2=m)
    (hm : m=0 ∨ m=1) (hc : GolayMember (residueWord b m)) :
    GolayMember (residueWord (affineThird a b) m) := by
  rw [affine_same_residue a b m ha hb hm]
  exact hc
#print axioms affine_opposite_coordinate
#print axioms affine_same_membership
end SignalY.Leech
namespace SignalY.Leech
def coordinateSum (x : Fin 24 → Int) : Int :=
  (List.range 24).foldl (fun a i => a + x ⟨i%24, Nat.mod_lt _ (by decide)⟩) 0
theorem sum_fold_affine (a b : Fin 24 → Int) (l : List Nat) (u v : Int) :
    l.foldl (fun z i => z + affineThird a b ⟨i%24, Nat.mod_lt _ (by decide)⟩) (2*u-v) =
    2*l.foldl (fun z i => z+a ⟨i%24, Nat.mod_lt _ (by decide)⟩) u -
    l.foldl (fun z i => z+b ⟨i%24, Nat.mod_lt _ (by decide)⟩) v := by
  induction l generalizing u v with
  | nil => rfl
  | cons i l ih =>
    simp only [List.foldl_cons]
    unfold affineThird
    rw [show 2*u-v+(2*a ⟨i%24, Nat.mod_lt _ (by decide)⟩-b ⟨i%24, Nat.mod_lt _ (by decide)⟩) =
      2*(u+a ⟨i%24, Nat.mod_lt _ (by decide)⟩)-(v+b ⟨i%24, Nat.mod_lt _ (by decide)⟩) by omega]
    exact ih _ _
theorem affine_sum (a b : Fin 24 → Int) : coordinateSum (affineThird a b) = 2*coordinateSum a-coordinateSum b := by
  exact sum_fold_affine a b (List.range 24) 0 0
#print axioms affine_sum
end SignalY.Leech
namespace SignalY.Leech
theorem affine_closed_same (a b : Fin 24 → Int) (m : Int)
    (hm : m=0 ∨ m=1)
    (ha : ∀ i, a i%2=m) (hb : ∀ i, b i%2=m)
    (hc : GolayMember (residueWord b m))
    (sa : coordinateSum a%8=4*m) (sb : coordinateSum b%8=4*m) :
    LeechMember (affineThird a b) := by
  refine ⟨m,hm,?_,affine_same_membership a b m ha hb hm hc,?_⟩
  · intro i
    have h := hb i
    unfold affineThird
    omega
  · change coordinateSum (affineThird a b)%8=4*m
    rw [affine_sum]
    exact affine_sum_residue _ _ m m sa sb hm hm
#print axioms affine_closed_same
end SignalY.Leech
namespace SignalY.Leech
theorem affine_closed_of_residue (a b : Fin 24 → Int) (ha : LeechMember a) (hb : LeechMember b)
    (hr : ∀ m n : Int, (∀ i, a i%2=m) → (∀ i, b i%2=n) →
      GolayMember (residueWord (affineThird a b) n)) :
    LeechMember (affineThird a b) := by
  obtain ⟨m,hm,pa,ca,sa⟩ := ha
  obtain ⟨n,hn,pb,cb,sb⟩ := hb
  refine ⟨n,hn,?_,hr m n pa pb,?_⟩
  · intro i
    have h := pb i
    unfold affineThird
    omega
  · change coordinateSum (affineThird a b)%8=4*n
    rw [affine_sum]
    exact affine_sum_residue _ _ m n sa sb hm hn
#print axioms affine_closed_of_residue
end SignalY.Leech
namespace SignalY.Leech
def residueBit (x : Fin 24 → Int) (m : Int) (i : Nat) : Nat :=
  if (x ⟨i%24, Nat.mod_lt _ (by decide)⟩-m)%4=2 then 1 else 0
theorem opposite_bit (a b : Fin 24 → Int) (m n : Int)
    (ha : ∀ i, a i%2=m) (hb : ∀ i, b i%2=n)
    (hm : m=0 ∨ m=1) (hn : n=0 ∨ n=1) (hne : m ≠ n) (i : Nat) :
    residueBit (affineThird a b) n i + residueBit b n i = 1 := by
  have h := affine_opposite_coordinate (a ⟨i%24, Nat.mod_lt _ (by decide)⟩)
    (b ⟨i%24, Nat.mod_lt _ (by decide)⟩) m n (ha _) (hb _) hm hn hne
  unfold residueBit affineThird
  split <;> split <;> omega
#print axioms opposite_bit
end SignalY.Leech
namespace SignalY.Leech
theorem complement_fold (f g : Nat → Nat) (l : List Nat) (u v : Nat)
    (h : ∀ i, f i + g i = 1) :
    l.foldl (fun z i => z+f i*2^i) u +
    l.foldl (fun z i => z+g i*2^i) v =
    l.foldl (fun z i => z+2^i) (u+v) := by
  induction l generalizing u v with
  | nil => rfl
  | cons i l ih =>
    simp only [List.foldl_cons]
    rw [ih]
    have e := congrArg (fun t : Nat => t*2^i) (h i)
    rw [Nat.add_mul, Nat.one_mul] at e
    congr 1
    omega
#print axioms complement_fold
end SignalY.Leech
namespace SignalY.Leech
theorem residue_fold (x : Fin 24 → Int) (m : Int) :
    residueWord x m = (List.range 24).foldl (fun z i => z+residueBit x m i*2^i) 0 := by
  unfold residueWord
  congr 1
  funext z i
  unfold residueBit
  split <;> simp
theorem opposite_word_sum (a b : Fin 24 → Int) (m n : Int)
    (ha : ∀ i, a i%2=m) (hb : ∀ i, b i%2=n)
    (hm : m=0 ∨ m=1) (hn : n=0 ∨ n=1) (hne : m ≠ n) :
    residueWord (affineThird a b) n + residueWord b n = 2^24-1 := by
  rw [residue_fold, residue_fold]
  rw [complement_fold _ _ _ _ _ (opposite_bit a b m n ha hb hm hn hne)]
  decide
#print axioms opposite_word_sum
end SignalY.Leech
namespace SignalY.Leech
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem complement_arithmetic_check : messages.all (fun m =>
  complementCode (encode24 m) + encode24 m == 2^24-1) = true := by
  apply List.all_eq_true.mpr
  intro m _
  exact beq_iff_eq.mpr (KernelMovement.encoded_complement_sum m)
theorem complement_arithmetic (c : Nat) (hc : GolayMember c) :
    complementCode c + c = 2^24-1 := by
  obtain ⟨m,hm,rfl⟩ := hc
  exact beq_iff_eq.mp (List.all_eq_true.mp complement_arithmetic_check m (by simpa [messages] using hm))
theorem affine_closed (a b : Fin 24 → Int) (ha : LeechMember a) (hb : LeechMember b) :
    LeechMember (affineThird a b) := by
  apply affine_closed_of_residue a b ha hb
  intro m n pa pb
  obtain ⟨m',hm,pa',_,_⟩ := ha
  obtain ⟨n',hn,pb',cb,_⟩ := hb
  have em : m=m' := (pa 0).symm.trans (pa' 0)
  have en : n=n' := (pb 0).symm.trans (pb' 0)
  subst m'
  subst n'
  by_cases e : m=n
  · subst m
    exact affine_same_membership a b n pa pb hn cb
  · have h := opposite_word_sum a b m n pa pb hm hn e
    have h' := complement_arithmetic (residueWord b n) cb
    have eq : residueWord (affineThird a b) n = complementCode (residueWord b n) := by omega
    rw [eq]
    exact golay_complement _ cb
#print axioms affine_closed
end SignalY.Leech
namespace SignalY.Leech
theorem affine_reverse (a b : Fin 24 → Int) : affineThird a (affineThird a b) = b := by
  funext i
  unfold affineThird
  omega
theorem affine_locked_movement (a b : Fin 24 → Int) (ha : LeechMember a) (hb : LeechMember b) :
    LeechMember (affineThird a b) ∧ affineThird a (affineThird a b) = b :=
  ⟨affine_closed a b ha hb, affine_reverse a b⟩
#print axioms affine_locked_movement
end SignalY.Leech
namespace SignalY.Leech
theorem affine_neg (b : Fin 24 → Int) (hb : LeechMember b) :
    LeechMember (fun i => -b i) := by
  have h := affine_closed (fun _ => 0) b leech_zero hb
  have e : affineThird (fun _ => 0) b = (fun i => -b i) := by
    funext i
    change (2 : Int)*0-b i = -b i
    omega
  exact e ▸ h
theorem affine_double (a : Fin 24 → Int) (ha : LeechMember a) :
    LeechMember (fun i => 2*a i) := by
  have h := affine_closed a (fun _ => 0) ha leech_zero
  have e : affineThird a (fun _ => 0) = (fun i => 2*a i) := by
    funext i
    change 2*a i-0 = 2*a i
    omega
  exact e ▸ h
#print axioms affine_neg
#print axioms affine_double
end SignalY.Leech
namespace SignalY.Leech
theorem lower_add_bit (a b m n : Int) (ha : a%2=m) (hb : b%2=n)
    (hm : m=0 ∨ m=1) (hn : n=0 ∨ n=1) :
    ((a+b-(m+n)%2)/2)%2 = ((a-m)/2+(b-n)/2+m*n)%2 := by
  rcases hm with rfl | rfl <;> rcases hn with rfl | rfl <;> simp at * <;> omega
#print axioms lower_add_bit
end SignalY.Leech
namespace SignalY.Leech
theorem lower_sum_condition (a b m n : Int)
    (ha : a%8=4*m) (hb : b%8=4*n)
    (hm : m=0 ∨ m=1) (hn : n=0 ∨ n=1) :
    (a+b)%8=4*((m+n)%2) := by omega
theorem lower_residue_add (a b m n : Int) (ha : a%2=m) (hb : b%2=n)
    (hm : m=0 ∨ m=1) (hn : n=0 ∨ n=1) :
    (a+b-(m+n)%2)%4 =
    ((a-m)+(b-n)+2*m*n)%4 := by
  rcases hm with rfl | rfl <;> rcases hn with rfl | rfl <;> simp at * <;> omega
#print axioms lower_sum_condition
#print axioms lower_residue_add
end SignalY.Leech
namespace SignalY.Leech
theorem lower_add_coordinate (a b m n : Int) (ha : a%2=m) (hb : b%2=n)
    (hm : m=0 ∨ m=1) (hn : n=0 ∨ n=1) :
    ((if (a+b-(m+n)%2)%4=2 then 1 else 0) : Nat) =
    ((if (a-m)%4=2 then 1 else 0) + (if (b-n)%4=2 then 1 else 0) +
      (if m=1 ∧ n=1 then 1 else 0))%2 := by
  rcases hm with rfl | rfl <;> rcases hn with rfl | rfl <;>
    simp at * <;> split <;> split <;> split <;> omega
#print axioms lower_add_coordinate
end SignalY.Leech
namespace SignalY.Leech
theorem lower_coordinate_sum (a b : Fin 24 → Int) (m n : Int)
    (ha : ∀ i, a i%2=m) (hb : ∀ i, b i%2=n)
    (hm : m=0 ∨ m=1) (hn : n=0 ∨ n=1) (i : Nat) :
    residueBit (fun j => a j+b j) ((m+n)%2) i =
    (residueBit a m i + residueBit b n i + (if m=1 ∧ n=1 then 1 else 0))%2 := by
  exact lower_add_coordinate _ _ m n (ha _) (hb _) hm hn
#print axioms lower_coordinate_sum
end SignalY.Leech
namespace SignalY.Leech
theorem basisStep_exact (m i : Nat) (hm : m < 4096) (hi : i < 12) :
    encode24 (m ^^^ 2^i) = encode24 m ^^^ encode24 (2^i) := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp golay_basis_closure m (by simpa [messages] using hm)) i (by simpa using hi)
  exact beq_iff_eq.mp h
theorem binary_prefix_step (v k : Nat) :
    v % 2^(k+1) = if v.testBit k then (v % 2^k) ^^^ 2^k else v % 2^k := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases h : v.testBit k
  · rw [ite_eq_left h, Nat.testBit_xor, Nat.testBit_two_pow]
    simp only [Nat.testBit_mod_two_pow]
    by_cases e : i = k
    · subst i; simp [h]
    · have hlt : (i < k+1) = (i < k) := propext (by omega)
      simp [hlt, Ne.symm e]
  · rw [ite_eq_right h]
    simp only [Nat.testBit_mod_two_pow]
    by_cases e : i = k
    · subst i; simp [Bool.eq_false_iff.mpr h]
    · have hlt : (i < k+1) = (i < k) := propext (by omega)
      simp [hlt]
#print axioms binary_prefix_step

theorem golay_prefix_linear (u v k : Nat) (hu : u < 4096) (hk : k ≤ 12) :
    encode24 (u ^^^ (v % 2^k)) = encode24 u ^^^ encode24 (v % 2^k) := by
  induction k with
  | zero => rw [Nat.pow_zero, Nat.mod_one, Nat.xor_zero, zero_code, Nat.xor_zero]
  | succ k ih =>
    have hkl : k < 12 := by omega
    have hpow : 2^k < 4096 := by
      change 2^k < 2^12
      exact Nat.pow_lt_pow_right (by decide) hkl
    have hp : v % 2^k < 4096 :=
      Nat.lt_trans (Nat.mod_lt _ (Nat.two_pow_pos k)) hpow
    have hq : u ^^^ (v % 2^k) < 4096 :=
      Nat.xor_lt_two_pow (n := 12) hu hp
    rw [binary_prefix_step]
    split
    · rw [← Nat.xor_assoc, basisStep_exact _ _ hq hkl,
        basisStep_exact _ _ hp hkl, ih (by omega), Nat.xor_assoc]
    · exact ih (by omega)
theorem golay_linear_from_basis (u v : Nat) (hu : u < 4096) (hv : v < 4096) :
    encode24 (u ^^^ v) = encode24 u ^^^ encode24 v := by
  have h := golay_prefix_linear u v 12 hu (by decide)
  have hm : v % 2^12 = v := Nat.mod_eq_of_lt hv
  rw [hm] at h
  exact h
theorem binary_add_certificate :
    messages.all (fun u => messages.all (fun v =>
      encode24 (u ^^^ v) == (encode24 u ^^^ encode24 v))) = true := by
  apply List.all_eq_true.mpr
  intro u hu
  apply List.all_eq_true.mpr
  intro v hv
  apply beq_iff_eq.mpr
  exact golay_linear_from_basis u v (by simpa [messages] using hu) (by simpa [messages] using hv)
#print axioms basisStep_exact
#print axioms golay_prefix_linear
#print axioms golay_linear_from_basis
#print axioms binary_add_certificate
theorem golay_add (a b : Nat) (ha : GolayMember a) (hb : GolayMember b) :
    GolayMember (a ^^^ b) := by
  obtain ⟨u,hu,rfl⟩ := ha
  obtain ⟨v,hv,rfl⟩ := hb
  refine ⟨u ^^^ v, ?_, ?_⟩
  · exact Nat.xor_lt_two_pow (n := 12) hu hv
  · exact beq_iff_eq.mp (List.all_eq_true.mp
      (List.all_eq_true.mp binary_add_certificate u (by simpa [messages] using hu))
      v (by simpa [messages] using hv))
#print axioms golay_add
end SignalY.Leech

namespace SignalY.Leech
theorem lower_sum_fold (a b : Fin 24 → Int) (l : List Nat) (u v : Int) :
    l.foldl (fun z i => z + (a ⟨i%24, Nat.mod_lt _ (by decide)⟩ + b ⟨i%24, Nat.mod_lt _ (by decide)⟩)) (u+v) =
    l.foldl (fun z i => z+a ⟨i%24, Nat.mod_lt _ (by decide)⟩) u +
    l.foldl (fun z i => z+b ⟨i%24, Nat.mod_lt _ (by decide)⟩) v := by
  induction l generalizing u v with
  | nil => rfl
  | cons i l ih =>
    simp only [List.foldl_cons]
    rw [show u+v+(a ⟨i%24, Nat.mod_lt _ (by decide)⟩+b ⟨i%24, Nat.mod_lt _ (by decide)⟩) =
      (u+a ⟨i%24, Nat.mod_lt _ (by decide)⟩)+(v+b ⟨i%24, Nat.mod_lt _ (by decide)⟩) by omega]
    exact ih _ _
theorem coordinateSum_add (a b : Fin 24 → Int) :
    coordinateSum (fun i => a i+b i) = coordinateSum a + coordinateSum b := by
  exact lower_sum_fold a b (List.range 24) 0 0
#print axioms coordinateSum_add
end SignalY.Leech


namespace SignalY.Leech
theorem lower_add_assembly (a b : Fin 24 → Int) (ha : LeechMember a) (hb : LeechMember b)
    (hs : coordinateSum (fun i => a i+b i) = coordinateSum a + coordinateSum b)
    (hr : ∀ m n : Int, (∀ i, a i%2=m) → (∀ i, b i%2=n) →
      GolayMember (residueWord (fun i => a i+b i) ((m+n)%2))) :
    LeechMember (fun i => a i+b i) := by
  obtain ⟨m,hm,pa,ca,sa⟩ := ha
  obtain ⟨n,hn,pb,cb,sb⟩ := hb
  refine ⟨(m+n)%2, by omega, ?_, hr m n pa pb, ?_⟩
  · intro i
    exact parity_add (a i) (b i) m n (pa i) (pb i)
  · change coordinateSum (fun i => a i+b i)%8=4*((m+n)%2)
    rw [hs]
    change coordinateSum a%8=4*m at sa
    change coordinateSum b%8=4*n at sb
    omega
#print axioms lower_add_assembly
end SignalY.Leech

namespace SignalY.Leech
def messagePath (m : Nat) : List Nat :=
  (List.range 12).filter (fun i => m.testBit i)

theorem messagePath_bound (m i : Nat) (hi : i ∈ messagePath m) : i < 12 := by
  have h := (List.mem_filter.mp hi).1
  exact List.mem_range.mp h

namespace KernelMovement
-- Each extension retains the old bits and adds exactly the new bit, if set.
theorem retainedBits (m k : Nat) :
    ((List.range k).filter m.testBit).foldl (fun w i => w ^^^ 2^i) 0 = m % 2^k := by
  induction k with
  | zero => simp [Nat.mod_one]
  | succ k ih =>
    rw [List.range_succ, List.filter_append, List.foldl_append, ih]
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_mod_two_pow]
    by_cases e : i = k
    · subst i
      have hlt : k < k+1 := Nat.lt_succ_self _
      have hnlt : ¬ k < k := Nat.lt_irrefl _
      cases h : m.testBit k <;>
        simp [h, hlt, hnlt]
    · have he : k ≠ i := Ne.symm e
      have hi : i < k+1 ↔ i < k := by omega
      cases h : m.testBit k <;>
        simp [h, he, hi]

private theorem transportFold (f : Nat → Nat)
    (src dst : Nat → Nat → Nat) (step : ∀ a i, f (src a i) = dst (f a) i)
    (is : List Nat) (m : Nat) :
    f (is.foldl src m) = is.foldl dst (f m) := by
  induction is generalizing m with
  | nil => rfl
  | cons i is ih =>
    exact (ih (src m i)).trans (congrArg (List.foldl dst · is) (step m i))

theorem encodeFold (is : List Nat) (m : Nat) :
    encode24 (is.foldl (fun w i => w ^^^ 2^i) m) =
      is.foldl (fun w i => w ^^^ encode24 (2^i)) (encode24 m) :=
  transportFold encode24 _ _ (fun w i => encode24_xor w (2^i)) is m

theorem encodeRetainedPath (m : Nat) (hm : m < 4096) :
    ((List.range 12).filter m.testBit).foldl (fun w i => w ^^^ encode24 (2^i)) 0 =
      encode24 m := by
  let is := (List.range 12).filter m.testBit
  have hBits : is.foldl (fun w i => w ^^^ 2^i) 0 = m :=
    (retainedBits m 12).trans (Nat.mod_eq_of_lt (show m < 2^12 from hm))
  have hFold := encodeFold is 0
  exact (congrArg (fun a : Nat => is.foldl (fun w j => w ^^^ encode24 (2^j)) a)
      zero_code).symm.trans (hFold.symm.trans (congrArg encode24 hBits))

#print axioms retainedBits
#print axioms encodeRetainedPath
end KernelMovement

set_option maxHeartbeats 200000 in
theorem messagePath_check : messages.all (fun m =>
  (messagePath m).foldl (fun w i => w ^^^ encode24 (2^i)) 0 == encode24 m) = true := by
  apply List.all_eq_true.mpr
  intro m hm
  have hBound : m < 4096 := List.mem_range.mp hm
  exact beq_iff_eq.mpr (KernelMovement.encodeRetainedPath m hBound)

#print axioms messagePath_check

theorem messagePath_encode (m : Nat) (hm : m < 4096) :
    (messagePath m).foldl (fun w i => w ^^^ encode24 (2^i)) 0 = encode24 m :=
  beq_iff_eq.mp (List.all_eq_true.mp messagePath_check m (by simpa [messages] using hm))
end SignalY.Leech

namespace SignalY.Leech.KernelWeight

private def countStep (w a i : Nat) : Nat := a + if w.testBit i then 1 else 0

private theorem fold_overlap (is : List Nat) (x y a b c d : Nat)
    (h : c + 2*d = a+b) :
    is.foldl (countStep (x ^^^ y)) c + 2 * is.foldl (countStep (x &&& y)) d =
      is.foldl (countStep x) a + is.foldl (countStep y) b := by
  induction is generalizing a b c d with
  | nil => exact h
  | cons i is ih =>
    simp only [List.foldl_cons]
    apply ih
    unfold countStep
    rw [Nat.testBit_xor x y i, Nat.testBit_and x y i]
    cases x.testBit i <;> cases y.testBit i <;> simp <;> omega

theorem xor_weight_overlap (x y : Nat) :
    weight (x ^^^ y) + 2 * weight (x &&& y) = weight x + weight y :=
  fold_overlap (List.range 24) x y 0 0 0 0 rfl

def basis (i : Nat) : Nat := encode24 (2^i)

-- Check the fixed generator witnesses, not the 4096 encoded messages.
set_option maxRecDepth 8192 in
private theorem basis_weights :
    (List.range 12).all (fun i => weight (basis i) == 8) = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem basis_overlap :
    (List.range 12).all (fun i =>
      (List.range 12).all (fun j => weight (basis i &&& basis j) % 2 == 0)) = true := by decide

theorem basis_even_overlap (i j : Nat) (hi : i < 12) (hj : j < 12) :
    weight (basis i &&& basis j) % 2 = 0 :=
  beq_iff_eq.mp (List.all_eq_true.mp
    (List.all_eq_true.mp basis_overlap i (List.mem_range.mpr hi))
    j (List.mem_range.mpr hj))

private theorem carry_weight (is : List Nat) (acc : Nat) (hi : ∀ i ∈ is, i < 12)
    (hw : weight acc % 4 = 0)
    (ho : ∀ j, j < 12 → weight (acc &&& basis j) % 2 = 0) :
    weight (is.foldl (fun a i => a ^^^ basis i) acc) % 4 = 0 ∧
    ∀ j, j < 12 → weight ((is.foldl (fun a i => a ^^^ basis i) acc) &&& basis j) % 2 = 0 := by
  induction is generalizing acc with
  | nil => exact ⟨hw, ho⟩
  | cons i is ih =>
    simp only [List.foldl_cons]
    have hi' := hi i (by simp)
    apply ih _ (fun j hj => hi j (by simp [hj]))
    · have hwi : weight (basis i) = 8 :=
        beq_iff_eq.mp (List.all_eq_true.mp basis_weights i (List.mem_range.mpr hi'))
      have he := xor_weight_overlap acc (basis i)
      have hoi := ho i hi'
      omega
    · intro j hj
      rw [Nat.and_xor_distrib_right, KernelMovement.weight_parity_xor,
        ho j hj, basis_even_overlap i j hi' hj]
      rfl

private theorem encoded_weight_invariant (m : Nat) (hm : m < 4096) :
    weight (encode24 m) % 4 = 0 ∧
    (∀ j, j < 12 → weight (encode24 m &&& basis j) % 2 = 0) := by
  have hw : weight 0 = 0 := by decide
  have h := carry_weight (messagePath m) 0
    (fun i hi => messagePath_bound m i hi) (by rw [hw])
    (fun j _ => by rw [Nat.zero_and, hw])
  have he : (messagePath m).foldl (fun a i => a ^^^ basis i) 0 = encode24 m :=
    messagePath_encode m hm
  rw [he] at h
  exact h

theorem golay_weight_multiple_four (m : Nat) (hm : m < 4096) :
    weight (encode24 m) % 4 = 0 := (encoded_weight_invariant m hm).1

theorem codeword_even_basis_overlap (c : Nat) (hc : GolayMember c)
    (j : Nat) (hj : j < 12) : weight (c &&& basis j) % 2 = 0 := by
  rcases hc with ⟨m, hm, rfl⟩
  exact (encoded_weight_invariant m hm).2 j hj

private theorem fold_weight_bound (is : List Nat) (w a : Nat) :
    is.foldl (countStep w) a ≤ a + is.length := by
  induction is generalizing a with
  | nil => simp
  | cons i is ih =>
    simp only [List.foldl_cons, List.length_cons]
    have h := ih (countStep w a i)
    have hs : countStep w a i ≤ a+1 := by
      unfold countStep
      split <;> omega
    omega

theorem weight_bound_24 (w : Nat) : weight w ≤ 24 := by
  change (List.range 24).foldl (countStep w) 0 ≤ 24
  simpa only [List.length_range, Nat.zero_add] using fold_weight_bound (List.range 24) w 0

theorem golay_weight_candidates (c : Nat) (hc : GolayMember c) :
    weight c = 0 ∨ weight c = 4 ∨ weight c = 8 ∨ weight c = 12 ∨
    weight c = 16 ∨ weight c = 20 ∨ weight c = 24 := by
  rcases hc with ⟨m, hm, rfl⟩
  have h := golay_weight_multiple_four m hm
  have hBound := weight_bound_24 (encode24 m)
  omega

private theorem fold_complement (is : List Nat) (x a b : Nat) (hi : ∀ i ∈ is, i < 24) :
    is.foldl (countStep (complementCode x)) a + is.foldl (countStep x) b =
      a+b+is.length := by
  induction is generalizing a b with
  | nil => simp
  | cons i is ih =>
    simp only [List.foldl_cons, List.length_cons]
    have h := ih (countStep (complementCode x) a i) (countStep x b i)
      (fun j hj => hi j (by simp [hj]))
    have hBit : (complementCode x).testBit i = !(x.testBit i) := by
      rw [complementCode, Nat.testBit_xor, Nat.testBit_two_pow_sub_one]
      simp [hi i (by simp)]
    have hs : countStep (complementCode x) a i + countStep x b i = a+b+1 := by
      unfold countStep
      rw [hBit]
      cases x.testBit i <;> simp <;> omega
    omega

theorem complement_weight_sum (x : Nat) : weight (complementCode x) + weight x = 24 := by
  change (List.range 24).foldl (countStep (complementCode x)) 0 +
    (List.range 24).foldl (countStep x) 0 = 24
  simpa only [Nat.zero_add, List.length_range] using
    fold_complement (List.range 24) x 0 0 (fun _ hi => List.mem_range.mp hi)

#print axioms golay_weight_candidates
#print axioms complement_weight_sum
#print axioms xor_weight_overlap
#print axioms basis_even_overlap
#print axioms golay_weight_multiple_four
end SignalY.Leech.KernelWeight

namespace SignalY.Leech.KernelSyndrome
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

private def columns : List Nat :=
  [1,3,6,12,24,49,99,199,398,797,1594,3189,2282,468,936,1872,3744,3392,2688,1280,2560,1024,2048,4095]

def column (i : Nat) : Nat := columns[i]?.getD 0
private def pairIndices : List (Nat × Nat) :=
  (List.range 24).flatMap fun a =>
    ((List.range 24).filter (fun b => a < b)).map (fun b => (a,b))

private def pairValue (p : Nat × Nat) : Nat := column p.1 ^^^ column p.2

private theorem columnBits_checked :
    (List.range 24).all (fun i =>
      (List.range 12).all (fun j => (column i).testBit j == (KernelWeight.basis j).testBit i)) = true :=
  by decide

theorem column_bit (i j : Nat) (hi : i < 24) (hj : j < 12) :
    (column i).testBit j = (KernelWeight.basis j).testBit i :=
  beq_iff_eq.mp (List.all_eq_true.mp
    (List.all_eq_true.mp columnBits_checked i (List.mem_range.mpr hi)) j (List.mem_range.mpr hj))

private theorem pairValues_nodup : (pairIndices.map pairValue).Nodup := by
  decide

private theorem pair_mem (a b : Nat) (hab : a < b) (hb : b < 24) :
    (a,b) ∈ pairIndices := by
  apply List.mem_flatMap.mpr
  refine ⟨a, List.mem_range.mpr (by omega), List.mem_map.mpr ?_⟩
  exact ⟨b, List.mem_filter.mpr ⟨List.mem_range.mpr hb, decide_eq_true hab⟩, rfl⟩

private theorem nodupMap_inj {α β : Type} (f : α → β) (l : List α)
    (h : (l.map f).Nodup) (p q : α) (hp : p ∈ l) (hq : q ∈ l)
    (he : f p = f q) : p = q := by
  induction l with
  | nil => exact False.elim (List.not_mem_nil hp)
  | cons a l ih =>
    have hh := List.nodup_cons.mp h
    rcases List.mem_cons.mp hp with rfl | hpt <;> rcases List.mem_cons.mp hq with rfl | hqt
    · rfl
    · exact False.elim (hh.1 (List.mem_map.mpr ⟨q,hqt,he.symm⟩))
    · exact False.elim (hh.1 (List.mem_map.mpr ⟨p,hpt,he⟩))
    · exact ih hh.2 hpt hqt

theorem pair_signature_injective (a b c d : Nat)
    (hab : a < b) (hb : b < 24) (hcd : c < d) (hd : d < 24)
    (h : column a ^^^ column b = column c ^^^ column d) :
    (a,b) = (c,d) :=
  nodupMap_inj pairValue pairIndices pairValues_nodup _ _
    (pair_mem a b hab hb) (pair_mem c d hcd hd) h

#print axioms column_bit
#print axioms pair_signature_injective

set_option maxHeartbeats 150000
private theorem column_width_check :
    (List.range 24).all (fun i => column i < 2^12) = true := by decide

private theorem column_width (i : Nat) (hi : i < 24) : column i < 2^12 :=
  of_decide_eq_true (List.all_eq_true.mp column_width_check i (List.mem_range.mpr hi))

private def support (c : Nat) := (List.range 24).filter c.testBit

private def tally (p : Nat → Bool) (a i : Nat) := a + if p i then 1 else 0

private theorem support_length_fold (is : List Nat) (p : Nat → Bool) (a : Nat) :
    is.foldl (tally p) a = a + (is.filter p).length := by
  induction is generalizing a with
  | nil => simp
  | cons i is ih =>
    simp only [List.foldl_cons, ih, tally]
    cases hp : p i <;> simp [hp] <;> omega

private theorem overlap_fold (is : List Nat) (x y a : Nat) :
    is.foldl (tally (x &&& y).testBit) a =
      (is.filter x.testBit).foldl (tally y.testBit) a := by
  induction is generalizing a with
  | nil => rfl
  | cons i is ih =>
    simp only [List.foldl_cons, ih, tally, Nat.testBit_and]
    cases h : x.testBit i <;> simp [h, tally]

private theorem split_four {α : Type} (l : List α) (h : l.length = 4) :
    ∃ a b c d, l = [a,b,c,d] := by
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, l⟩⟩⟩⟩ <;> simp_all

private theorem even_four (a b c d : Bool) :
    ((if a then 1 else 0) + (if b then 1 else 0) +
       (if c then 1 else 0) + (if d then 1 else 0) : Nat) % 2 = 0 →
    (a ^^ b) = (c ^^ d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

private theorem even_four_fold (p : Nat → Bool) (a b c d : Nat)
    (h : ([a,b,c,d].foldl (tally p) 0) % 2 = 0) :
    ((p a) ^^ (p b)) = ((p c) ^^ (p d)) := by
  simp only [List.foldl_cons, List.foldl_nil, tally, Nat.zero_add] at h
  exact even_four (p a) (p b) (p c) (p d) h

private theorem weight_support (x : Nat) : weight x = (support x).length :=
  (support_length_fold (List.range 24) x.testBit 0).trans (Nat.zero_add _)

private theorem support_mem_lt (x i : Nat) (hi : i ∈ support x) : i < 24 :=
  List.mem_range.mp (List.mem_filter.mp hi).1

private theorem support_order (x : Nat) : (support x).Pairwise (· < ·) :=
  List.pairwise_lt_range.filter _

private theorem overlap_weight (x y : Nat) :
    weight (x &&& y) = (support x).foldl (tally y.testBit) 0 :=
  overlap_fold (List.range 24) x y 0

private theorem parity_signature (x a b c d : Nat) (hx : GolayMember x)
    (hs : support x = [a,b,c,d]) (ha : a < 24) (hb : b < 24) (hc : c < 24) (hd : d < 24) :
    column a ^^^ column b = column c ^^^ column d := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_xor, Nat.testBit_xor]
  by_cases hj : j < 12
  · rw [column_bit a j ha hj, column_bit b j hb hj, column_bit c j hc hj, column_bit d j hd hj]
    have hp := KernelWeight.codeword_even_basis_overlap x hx j hj
    have hFold : (support x).foldl (tally (KernelWeight.basis j).testBit) 0 =
        [a,b,c,d].foldl (tally (KernelWeight.basis j).testBit) 0 :=
      congrArg (fun is : List Nat => is.foldl (tally (KernelWeight.basis j).testBit) 0) hs
    have hParity : ([a,b,c,d].foldl (tally (KernelWeight.basis j).testBit) 0) % 2 = 0 :=
      (congrArg (fun n : Nat => n % 2) ((overlap_weight x (KernelWeight.basis j)).trans hFold)).symm.trans hp
    exact even_four_fold (KernelWeight.basis j).testBit a b c d hParity
  · have hpow : 2^12 ≤ 2^j := Nat.pow_le_pow_right (by decide) (by omega)
    simp only [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (column_width a ha) hpow),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (column_width b hb) hpow),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (column_width c hc) hpow),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (column_width d hd) hpow)]

private theorem four_collision_impossible (is : List Nat) (hn : is.length = 4)
    (hsort : is.Pairwise (· < ·)) (hRange : ∀ i ∈ is, i < 24)
    (hSig : ∀ a b c d, is = [a,b,c,d] →
      a < 24 → b < 24 → c < 24 → d < 24 →
      column a ^^^ column b = column c ^^^ column d) : False := by
  obtain ⟨a,b,c,d,hs⟩ := split_four is hn
  subst is
  have hab : a < b := (List.pairwise_cons.mp hsort).1 b (by simp)
  have hac : a < c := (List.pairwise_cons.mp hsort).1 c (by simp)
  have hcd : c < d :=
    (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hsort).2).2).1 d (by simp)
  have ha := hRange a (by simp)
  have hb := hRange b (by simp)
  have hc := hRange c (by simp)
  have hd := hRange d (by simp)
  have he := hSig a b c d rfl ha hb hc hd
  have hh := pair_signature_injective a b c d hab hb hcd hd he
  exact (Nat.ne_of_lt hac) (congrArg (fun p : Nat × Nat => p.1) hh)

theorem no_weight_four (x : Nat) (hx : GolayMember x) : weight x ≠ 4 := by
  intro hw
  exact four_collision_impossible (support x) ((weight_support x).symm.trans hw)
    (support_order x) (support_mem_lt x)
    (fun a b c d hs ha hb hc hd => parity_signature x a b c d hx hs ha hb hc hd)

theorem no_weight_twenty (x : Nat) (hx : GolayMember x) : weight x ≠ 20 := by
  intro hw
  have hc := KernelWeight.complement_weight_sum x
  exact no_weight_four (complementCode x) (golay_complement x hx) (by omega)

#print axioms no_weight_four
#print axioms no_weight_twenty
end SignalY.Leech.KernelSyndrome

namespace SignalY.Leech

theorem golay_weights : codewords.all (fun c =>
    weight c == 0 || weight c == 8 || weight c == 12 || weight c == 16 || weight c == 24) = true := by
  apply List.all_eq_true.mpr
  intro c hc
  obtain ⟨m, hm, hmc⟩ := List.mem_map.mp hc
  have h : GolayMember c := ⟨m, List.mem_range.mp hm, hmc⟩
  rcases KernelWeight.golay_weight_candidates c h with h0 | h4 | h8 | h12 | h16 | h20 | h24
  · simp [h0]
  · exact False.elim (KernelSyndrome.no_weight_four c h h4)
  · simp [h8]
  · simp [h12]
  · simp [h16]
  · exact False.elim (KernelSyndrome.no_weight_twenty c h h20)
  · simp [h24]

#print axioms golay_weights

end SignalY.Leech

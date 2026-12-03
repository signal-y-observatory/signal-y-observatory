import SignalY.AffineLockBundle
namespace SignalY.Leech
-- Binary cyclic Golay generator: x^11 + x^9 + x^7 + x^6 + x^5 + x + 1.
def generator : Nat := 2787
def encode23 (m : Nat) : Nat :=
  (List.range 12).foldl (fun a i => if m.testBit i then a ^^^ (generator <<< i) else a) 0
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
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem golay_weights : codewords.all (fun c => weight c == 0 || weight c == 8 || weight c == 12 || weight c == 16 || weight c == 24) = true := by native_decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem golay_distinct : codewords.eraseDups.length = 4096 := by native_decide
#print axioms golay_weights
#print axioms golay_distinct
end SignalY.Leech
namespace SignalY.Leech
def recoverMessage (c : Nat) : Nat :=
  ((List.range 12).reverse.foldl (fun (a : Nat × Nat) i =>
    if a.1.testBit (i+11) then (a.1 ^^^ (generator <<< i), a.2 + 2^i) else a)
    (c % 2^23, 0)).2
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem golay_recovery : messages.all (fun m => recoverMessage (encode24 m) == m) = true := by native_decide
#print axioms golay_recovery
end SignalY.Leech
namespace SignalY.Leech
def basisCodewords : List Nat := (List.range 12).map (fun i => encode24 (2^i))
def binaryStep (m i : Nat) : Bool :=
  encode24 (m ^^^ (2^i)) == (encode24 m ^^^ encode24 (2^i))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem golay_basis_closure : messages.all (fun m => (List.range 12).all (binaryStep m)) = true := by native_decide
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
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem golay_complement_check : messages.all (fun m =>
  encode24 (m ^^^ recoverMessage (2^24-1)) == complementCode (encode24 m)) = true := by native_decide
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
  complementCode (encode24 m) + encode24 m == 2^24-1) = true := by native_decide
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


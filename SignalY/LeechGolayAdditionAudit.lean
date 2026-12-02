import SignalY.Leech
namespace SignalY.Leech
theorem golay_basis_step_member (c : Nat) (hc : GolayMember c) (i : Nat) (hi : i < 12) :
    GolayMember (c ^^^ encode24 (2^i)) := by
  obtain ⟨m,hm,rfl⟩ := hc
  refine ⟨m ^^^ 2^i, ?_, ?_⟩
  · apply Nat.xor_lt_two_pow (n := 12)
    · exact hm
    · exact Nat.pow_lt_pow_right (by decide) hi
  · exact beq_iff_eq.mp (List.all_eq_true.mp
      (List.all_eq_true.mp golay_basis_closure m (by simpa [messages] using hm))
      i (by simpa using hi))

theorem golay_basis_path (c : Nat) (hc : GolayMember c) (is : List Nat)
    (hi : ∀ i ∈ is, i < 12) :
    GolayMember (is.foldl (fun w i => w ^^^ encode24 (2^i)) c) := by
  induction is generalizing c with
  | nil => exact hc
  | cons i is ih =>
    simp only [List.foldl_cons]
    apply ih _ (golay_basis_step_member c hc i (hi i (by simp)))
    intro j hj
    exact hi j (by simp [hj])

#print axioms golay_basis_step_member
#print axioms golay_basis_path
end SignalY.Leech

namespace SignalY.Leech
def messagePath (m : Nat) : List Nat :=
  (List.range 12).filter (fun i => m.testBit i)

theorem messagePath_bound (m i : Nat) (hi : i ∈ messagePath m) : i < 12 := by
  have h := (List.mem_filter.mp hi).1
  exact List.mem_range.mp h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem messagePath_check : messages.all (fun m =>
  (messagePath m).foldl (fun w i => w ^^^ encode24 (2^i)) 0 == encode24 m) = true := by native_decide

theorem messagePath_encode (m : Nat) (hm : m < 4096) :
    (messagePath m).foldl (fun w i => w ^^^ encode24 (2^i)) 0 = encode24 m :=
  beq_iff_eq.mp (List.all_eq_true.mp messagePath_check m (by simpa [messages] using hm))

theorem golay_path_translate (is : List Nat) (c d : Nat) :
    is.foldl (fun w i => w ^^^ encode24 (2^i)) (c ^^^ d) =
    c ^^^ is.foldl (fun w i => w ^^^ encode24 (2^i)) d := by
  induction is generalizing d with
  | nil => rfl
  | cons i is ih =>
    simp only [List.foldl_cons, Nat.xor_assoc]
    exact ih _

theorem golay_add_member (c d : Nat) (hc : GolayMember c) (hd : GolayMember d) :
    GolayMember (c ^^^ d) := by
  obtain ⟨m,hm,rfl⟩ := hd
  have h := golay_basis_path c hc (messagePath m) (messagePath_bound m)
  have e := golay_path_translate (messagePath m) c 0
  rw [Nat.xor_zero, messagePath_encode m hm] at e
  rw [e] at h
  exact h
#print axioms golay_add_member
end SignalY.Leech

namespace SignalY.Leech
theorem residue_add_bit (a b : Fin 24 → Int) (m n : Int)
    (ha : ∀ i, a i%2=m) (hb : ∀ i, b i%2=n)
    (hm : m=0 ∨ m=1) (hn : n=0 ∨ n=1) (i : Nat) :
    residueBit (fun j => a j+b j) ((m+n)%2) i =
      (residueBit a m i + residueBit b n i + (m*n).toNat)%2 := by
  let j : Fin 24 := ⟨i%24, Nat.mod_lt _ (by decide)⟩
  have h₁ := ha j
  have h₂ := hb j
  have h := lower_add_bit (a j) (b j) m n h₁ h₂ hm hn
  unfold residueBit
  change (if (a j+b j-(m+n)%2)%4=2 then 1 else 0) =
    ((if (a j-m)%4=2 then 1 else 0)+(if (b j-n)%4=2 then 1 else 0)+(m*n).toNat)%2
  rcases hm with rfl | rfl <;> rcases hn with rfl | rfl <;>
    simp at * <;> split <;> split <;> split <;> omega

theorem sum_fold_add (a b : Fin 24 → Int) (l : List Nat) (u v : Int) :
    l.foldl (fun z i => z+a ⟨i%24, Nat.mod_lt _ (by decide)⟩+b ⟨i%24, Nat.mod_lt _ (by decide)⟩) (u+v) =
    l.foldl (fun z i => z+a ⟨i%24, Nat.mod_lt _ (by decide)⟩) u +
    l.foldl (fun z i => z+b ⟨i%24, Nat.mod_lt _ (by decide)⟩) v := by
  induction l generalizing u v with
  | nil => rfl
  | cons i l ih =>
    simp only [List.foldl_cons]
    rw [show u+v+a ⟨i%24, Nat.mod_lt _ (by decide)⟩+b ⟨i%24, Nat.mod_lt _ (by decide)⟩ =
      (u+a ⟨i%24, Nat.mod_lt _ (by decide)⟩)+(v+b ⟨i%24, Nat.mod_lt _ (by decide)⟩) by omega]
    exact ih _ _

theorem sum_add_residue (a b m n : Int) (ha : a%8=4*m) (hb : b%8=4*n)
    (hm : m=0 ∨ m=1) (hn : n=0 ∨ n=1) :
    (a+b)%8=4*((m+n)%2) := by omega
#print axioms residue_add_bit
#print axioms sum_fold_add
#print axioms sum_add_residue
end SignalY.Leech

namespace SignalY.Leech
-- Lift the coordinate bits through the same ordered residue fold.
def bitWord (f : Nat → Nat) (k : Nat) : Nat :=
  match k with
  | 0 => 0
  | k+1 => bitWord f k + f k*2^k

theorem bitWord_bound (f : Nat → Nat) (h : ∀ i, f i ≤ 1) (k : Nat) :
    bitWord f k < 2^k := by
  induction k with
  | zero => simp [bitWord]
  | succ k ih =>
    rw [bitWord, Nat.pow_succ]
    have hf := h k
    have e : f k=0 ∨ f k=1 := by omega
    rcases e with e|e <;> rw [e] <;> simp <;> omega

theorem bitWord_test (f : Nat → Nat) (h : ∀ i, f i ≤ 1) (k i : Nat) :
    (bitWord f k).testBit i = decide (i<k ∧ f i=1) := by
  induction k with
  | zero => simp [bitWord]
  | succ k ih =>
    rw [bitWord]
    have hb := bitWord_bound f h k
    have hf := h k
    have e : f k=0 ∨ f k=1 := by omega
    rcases e with e|e
    · rw [e]
      simp only [Nat.zero_mul,Nat.add_zero,ih]
      by_cases hi : i=k
      · subst i; simp [e]
      · have he : i<k+1 ↔ i<k := by omega
        simp [he]
    · rw [e,Nat.one_mul,Nat.add_comm]
      rw [show 2^k + bitWord f k = 2^k * 1 + bitWord f k by simp, Nat.two_pow_add_eq_or_of_lt hb 1]
      simp only [Nat.one_mul,Nat.testBit_or,ih,Nat.testBit_two_pow]
      by_cases hi : i=k
      · subst i; simp [e]
      · have he : i<k+1 ↔ i<k := by omega
        simp [he,Ne.symm hi]
#print axioms bitWord_test
end SignalY.Leech

namespace SignalY.Leech
theorem bitWord_fold (f : Nat → Nat) (k : Nat) :
    (List.range k).foldl (fun z i => z+f i*2^i) 0 = bitWord f k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil, ih, bitWord]

theorem residueWord_test (x : Fin 24 → Int) (m : Int) (i : Nat) :
    (residueWord x m).testBit i = decide (i<24 ∧ residueBit x m i=1) := by
  rw [residue_fold, bitWord_fold]
  apply bitWord_test
  intro j
  unfold residueBit
  split <;> omega

theorem residueWord_add (a b : Fin 24 → Int) (m n : Int)
    (ha : ∀ i, a i%2=m) (hb : ∀ i, b i%2=n)
    (hm : m=0 ∨ m=1) (hn : n=0 ∨ n=1) :
    residueWord (fun i => a i+b i) ((m+n)%2) =
      (if m*n=1 then complementCode (residueWord a m ^^^ residueWord b n)
       else residueWord a m ^^^ residueWord b n) := by
  apply Nat.eq_of_testBit_eq
  intro i
  have h := residue_add_bit a b m n ha hb hm hn i
  have h1 : residueBit a m i ≤ 1 := by unfold residueBit; split <;> omega
  have h2 : residueBit b n i ≤ 1 := by unfold residueBit; split <;> omega
  have mask : Nat.testBit 16777215 i = decide (i<24) := by
    change (2^24-1 : Nat).testBit i = decide (i<24)
    exact Nat.testBit_two_pow_sub_one 24 i
  have ea : residueBit a m i=0 ∨ residueBit a m i=1 := by omega
  have eb : residueBit b n i=0 ∨ residueBit b n i=1 := by omega
  rcases hm with rfl|rfl <;> rcases hn with rfl|rfl <;>
    rcases ea with ea|ea <;> rcases eb with eb|eb <;>
    by_cases hi : i<24 <;>
    simp [complementCode, Nat.testBit_xor, residueWord_test, hi, ea, eb, mask] at * <;>
    simp_all
#print axioms residueWord_add
end SignalY.Leech

namespace SignalY.Leech
theorem leech_add_closed (a b : Fin 24 → Int) (ha : LeechMember a) (hb : LeechMember b) :
    LeechMember (fun i => a i+b i) := by
  obtain ⟨m,hm,pa,ca,sa⟩ := ha
  obtain ⟨n,hn,pb,cb,sb⟩ := hb
  refine ⟨(m+n)%2, by omega, fun i => parity_add _ _ m n (pa i) (pb i), ?_, ?_⟩
  · rw [residueWord_add a b m n pa pb hm hn]
    have hc := golay_add_member _ _ ca cb
    split
    · exact golay_complement _ hc
    · exact hc
  · have hs := sum_fold_add a b (List.range 24) 0 0
    have hf : (List.range 24).foldl (fun z i => z + (a ⟨i%24, Nat.mod_lt _ (by decide)⟩ + b ⟨i%24, Nat.mod_lt _ (by decide)⟩)) 0 =
      (List.range 24).foldl (fun z i => z+a ⟨i%24, Nat.mod_lt _ (by decide)⟩+b ⟨i%24, Nat.mod_lt _ (by decide)⟩) 0 := by
      simp only [Int.add_assoc]
    rw [hf]
    change _ % 8 = _
    rw [show (0:Int) = 0+0 by rfl, hs]
    exact sum_add_residue _ _ m n sa sb hm hn
#print axioms leech_add_closed
end SignalY.Leech

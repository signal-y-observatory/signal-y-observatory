import SignalY.ThreeLatticeSequence
namespace SignalY.AffineRepeatedHorizon
open SignalY.Recovery SignalY.RecursiveAffine
def movementPair {n : Nat} (a b : Word n) : Nat → Word n × Word n
  | 0 => (a,b)
  | k+1 => let p := movementPair a b k; (p.2, wordThird p.2 p.1)
def movement {n : Nat} (a b : Word n) (k : Nat) : Word n :=
  (movementPair a b k).1
theorem movement_zero {n : Nat} (a b : Word n) : movement a b 0 = a := rfl
theorem movement_one {n : Nat} (a b : Word n) : movement a b 1 = b := rfl
theorem movement_third {n : Nat} (a b : Word n) (k : Nat) :
    movement a b (k+2) = wordThird (movement a b (k+1)) (movement a b k) := rfl
theorem movementPair_parent (n j : Nat) (a b : Word (j+n)) (k : Nat) :
    (truncate n j (movementPair a b k).1, truncate n j (movementPair a b k).2) =
      movementPair (truncate n j a) (truncate n j b) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [movementPair, affine_parent]
    exact congrArg (fun p : Word n × Word n => (p.2, wordThird p.2 p.1)) ih
theorem movement_parent (n j : Nat) (a b : Word (j+n)) (k : Nat) :
    truncate n j (movement a b k) = movement (truncate n j a) (truncate n j b) k :=
  congrArg Prod.fst (movementPair_parent n j a b k)
theorem movementPair_hull {n : Nat} (s : Word n → Prop) (a b : Word n)
    (ha : Hull s a) (hb : Hull s b) (k : Nat) :
    Hull s (movementPair a b k).1 ∧ Hull s (movementPair a b k).2 := by
  induction k with
  | zero => exact ⟨ha,hb⟩
  | succ k ih => exact ⟨ih.2, closed s _ _ ih.2 ih.1⟩
#print axioms movement_parent
#print axioms movementPair_hull
end SignalY.AffineRepeatedHorizon
 
namespace SignalY.AffineRepeatedHorizon
open SignalY.Recovery Tracework.RecursiveGrowth
private theorem fin3_displacement (a b : Fin 3) :
    (b + b - a) - b = b - a := by decide +revert
theorem movementPair_displacement {n : Nat} (a b : Word n) (k : Nat) (i : Fin n) :
    coords n (movementPair a b k).2 i - coords n (movementPair a b k).1 i =
      coords n b i - coords n a i := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change coords n (wordThird (movementPair a b k).2 (movementPair a b k).1) i -
      coords n (movementPair a b k).2 i = coords n b i - coords n a i
    rw [affine_transport]
    change (coords n (movementPair a b k).2 i + coords n (movementPair a b k).2 i -
      coords n (movementPair a b k).1 i) - coords n (movementPair a b k).2 i =
      coords n b i - coords n a i
    rw [fin3_displacement]
    exact ih
theorem movement_displacement {n : Nat} (a b : Word n) (k : Nat) (i : Fin n) :
    coords n (movement a b (k+1)) i - coords n (movement a b k) i =
      coords n b i - coords n a i :=
  movementPair_displacement a b k i
#print axioms movement_displacement
end SignalY.AffineRepeatedHorizon

namespace SignalY.AffineRepeatedHorizon
open SignalY.Recovery Tracework.RecursiveGrowth
private theorem fin3_third_cycle (a b : Fin 3) :
    (b+b-a)+(b+b-a)-b = a := by decide +revert
private theorem fin3_third_distinct (a b : Fin 3) :
    b+b-a = a → a = b := by decide +revert
theorem wordThird_cycle {n : Nat} (a b : Word n) :
    wordThird (wordThird b a) b = a := by
  have h : coords n (wordThird (wordThird b a) b) = coords n a := by
    rw [affine_transport, affine_transport]
    funext i
    exact fin3_third_cycle (coords n a i) (coords n b i)
  exact (word_coords n _).symm.trans ((congrArg (word n) h).trans (word_coords n _))
theorem wordThird_return_iff {n : Nat} (a b : Word n) :
    wordThird b a = a ↔ a = b := by
  constructor
  · intro h
    have hc : coords n a = coords n b := by
      funext i
      apply fin3_third_distinct
      have hh := congrArg (fun w : Word n => coords n w i) h
      rw [affine_transport] at hh
      exact hh
    exact (word_coords n _).symm.trans ((congrArg (word n) hc).trans (word_coords n _))
  · intro h
    subst b
    have hc : coords n (wordThird a a) = coords n a := by
      rw [affine_transport]
      funext i
      have hh : ∀ x : Fin 3, x+x-x = x := by decide
      exact hh _
    exact (word_coords n _).symm.trans ((congrArg (word n) hc).trans (word_coords n _))
theorem movement_period_three {n : Nat} (a b : Word n) (k : Nat) :
    movement a b (k+3) = movement a b k := by
  rw [show k+3 = (k+1)+2 by omega, movement_third, movement_third, wordThird_cycle]
theorem movement_return_two_iff {n : Nat} (a b : Word n) :
    movement a b 2 = a ↔ a = b :=
  wordThird_return_iff a b
theorem movement_return_one_iff {n : Nat} (a b : Word n) :
    movement a b 1 = a ↔ a = b := by rw [movement_one]; exact eq_comm
theorem movement_least_period_three {n : Nat} (a b : Word n) (h : a ≠ b) :
    movement a b 3 = a ∧ ∀ k : Nat, 0 < k → k < 3 → movement a b k ≠ a := by
  constructor
  · exact movement_period_three a b 0
  · intro k hk hlt hr
    have hh : k = 1 ∨ k = 2 := by omega
    rcases hh with hh | hh
    · subst k; exact h ((movement_return_one_iff a b).mp hr)
    · subst k; exact h ((movement_return_two_iff a b).mp hr)
#print axioms movement_period_three
#print axioms movement_least_period_three
end SignalY.AffineRepeatedHorizon

namespace SignalY.AffineRepeatedHorizon
open SignalY.Recovery
def movementSupport {n : Nat} (a b : Word n) (k : Nat) (x : Word n) : Prop :=
  ∃ j : Nat, j ≤ k ∧ movement a b j = x
def movementHistory {n : Nat} (a b : Word n) (k : Nat) : List (Word n) :=
  (List.range (k+1)).map (movement a b)
theorem movementHistory_length {n : Nat} (a b : Word n) (k : Nat) :
    (movementHistory a b k).length = k+1 := by simp [movementHistory]
theorem movementSupport_mono {n : Nat} (a b : Word n) (k l : Nat) (h : k ≤ l)
    (x : Word n) : movementSupport a b k x → movementSupport a b l x := by
  rintro ⟨j,hj,he⟩
  exact ⟨j,Nat.le_trans hj h,he⟩
theorem movement_mod_three {n : Nat} (a b : Word n) (k : Nat) :
    movement a b k = movement a b (k % 3) := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases h : k < 3
    · rw [Nat.mod_eq_of_lt h]
    · have he : k = (k-3)+3 := by omega
      calc
        movement a b k = movement a b (k-3) := by
          have hh := congrArg (movement a b) he
          exact hh.trans (movement_period_three a b (k-3))
        _ = movement a b ((k-3)%3) := ih _ (by omega)
        _ = movement a b (k%3) := by congr 1; omega
theorem movementSupport_saturates {n : Nat} (a b : Word n) (k : Nat) (hk : 2 ≤ k)
    (x : Word n) : movementSupport a b k x ↔ movementSupport a b 2 x := by
  constructor
  · rintro ⟨j,_,hj⟩
    exact ⟨j%3,by omega,(movement_mod_three a b j).symm.trans hj⟩
  · exact movementSupport_mono a b 2 k hk x
theorem movement_third_ne_second {n : Nat} (a b : Word n) (h : a ≠ b) :
    movement a b 2 ≠ b := by
  intro he
  have hc : wordThird b a = b := he
  have hcy := wordThird_cycle a b
  rw [hc] at hcy
  have hbb : wordThird b b = b := (wordThird_return_iff b b).mpr rfl
  rw [hbb] at hcy
  exact h hcy.symm
theorem movement_stationary {n : Nat} (a : Word n) (k : Nat) :
    movement a a k = a := by
  rw [movement_mod_three]
  have hh : k%3 = 0 ∨ k%3 = 1 ∨ k%3 = 2 := by omega
  rcases hh with hh | hh | hh
  · rw [hh,movement_zero]
  · rw [hh,movement_one]
  · rw [hh]; exact (movement_return_two_iff a a).mpr rfl
#print axioms movementSupport_saturates
#print axioms movement_third_ne_second
#print axioms movement_stationary
end SignalY.AffineRepeatedHorizon

namespace SignalY.AffineRepeatedHorizon
open SignalY.Recovery
noncomputable def distinctSupport {n : Nat} (a b : Word n) (k : Nat) : List (Word n) :=
  @ite _ (a = b) (Classical.propDecidable _) [a]
    (if k = 0 then [a] else if k = 1 then [a,b] else [a,b,movement a b 2])
theorem distinctSupport_length {n : Nat} (a b : Word n) (k : Nat) :
    (distinctSupport a b k).length =
      @ite _ (a = b) (Classical.propDecidable _) 1 (min (k+1) 3) := by
  classical
  unfold distinctSupport
  split
  · rfl
  · split
    · rename_i h; subst k; rfl
    · split
      · rename_i h; subst k; rfl
      · rename_i hne h0 h1
        have h : 3 ≤ k+1 := by omega
        simp [Nat.min_eq_right h]
theorem distinctSupport_nodup {n : Nat} (a b : Word n) (k : Nat) :
    (distinctSupport a b k).Nodup := by
  classical
  unfold distinctSupport
  split
  · simp
  · rename_i h
    have h2 : movement a b 2 ≠ a := fun he => h ((movement_return_two_iff a b).mp he)
    have h3 := movement_third_ne_second a b h
    split
    · simp
    · split
      · simp [h]
      · simp [h, Ne.symm h2, Ne.symm h3]
theorem distinctSupport_exact {n : Nat} (a b : Word n) (k : Nat) (x : Word n) :
    x ∈ distinctSupport a b k ↔ movementSupport a b k x := by
  classical
  unfold distinctSupport
  split
  · rename_i h
    subst b
    simp only [List.mem_singleton, movementSupport, movement_stationary]
    constructor
    · intro hx; exact ⟨0, Nat.zero_le _, hx.symm⟩
    · rintro ⟨j,hj,he⟩; exact he.symm
  · split
    · rename_i h; subst k
      simp only [List.mem_singleton, movementSupport]
      constructor
      · intro hx; exact ⟨0, by omega, hx.symm⟩
      · rintro ⟨j,hj,he⟩
        have hh : j = 0 := by omega
        subst j
        exact he.symm
    · split
      · rename_i h; subst k
        simp only [List.mem_cons, List.not_mem_nil, or_false, movementSupport]
        constructor
        · rintro (h | h)
          · exact ⟨0, by omega, h.symm⟩
          · exact ⟨1, by omega, h.symm⟩
        · rintro ⟨j,hj,he⟩
          have hh : j = 0 ∨ j = 1 := by omega
          rcases hh with hh | hh
          · subst j; exact Or.inl he.symm
          · subst j; exact Or.inr he.symm
      · rename_i hne h0 h1
        rw [movementSupport_saturates a b k (by omega) x]
        simp only [List.mem_cons, List.not_mem_nil, or_false, movementSupport]
        constructor
        · rintro (h | h | h)
          · exact ⟨0, by omega, h.symm⟩
          · exact ⟨1, by omega, h.symm⟩
          · exact ⟨2, by omega, h.symm⟩
        · rintro ⟨j,hj,he⟩
          have hh : j = 0 ∨ j = 1 ∨ j = 2 := by omega
          rcases hh with hh | hh | hh
          · subst j; exact Or.inl he.symm
          · subst j; exact Or.inr (Or.inl he.symm)
          · subst j; exact Or.inr (Or.inr he.symm)
#print axioms distinctSupport_length
#print axioms distinctSupport_nodup
#print axioms distinctSupport_exact
end SignalY.AffineRepeatedHorizon

namespace SignalY.AffineRepeatedHorizon
open SignalY.Recovery SignalY.AffineProjection SignalY.CylinderConnection
theorem movementSupport_parent (n j : Nat) (a b : Word (j+n)) (k : Nat) (x : Word n) :
    Image n j (movementSupport a b k) x ↔
      movementSupport (truncate n j a) (truncate n j b) k x := by
  constructor
  · rintro ⟨w,⟨i,hi,he⟩,hw⟩
    exact ⟨i,hi,(movement_parent n j a b i).symm.trans ((congrArg (truncate n j) he).trans hw)⟩
  · rintro ⟨i,hi,he⟩
    exact ⟨movement a b i,⟨i,hi,rfl⟩,(movement_parent n j a b i).trans he⟩
theorem movementSupport_residue (n j : Nat) (a b : Word (j+n)) (k : Nat) (x : Word n) :
    ResidueImage n j (movementSupport a b k) (encode n x) ↔
      movementSupport (truncate n j a) (truncate n j b) k x :=
  (image_residue n j _ x).symm.trans (movementSupport_parent n j a b k x)
theorem movement_parent_stationary_iff (n j : Nat) (a b : Word (j+n)) :
    (∀ k, truncate n j (movement a b k) = truncate n j a) ↔
      truncate n j a = truncate n j b := by
  constructor
  · intro h
    exact (h 1).symm
  · intro h k
    rw [movement_parent, ← h]
    exact movement_stationary _ _
theorem movement_residue_stationary_iff (n j : Nat) (a b : Word (j+n)) :
    (∀ k, encode (j+n) (movement a b k) % 3^n = encode (j+n) a % 3^n) ↔
      truncate n j a = truncate n j b := by
  constructor
  · intro h
    have he := h 1
    rw [movement_one, ← connected_parent, ← connected_parent] at he
    have hh := congrArg (decode n) he
    simpa only [recover] using hh.symm
  · intro h k
    rw [← connected_parent, ← connected_parent,
      (movement_parent_stationary_iff n j a b).mpr h k]
theorem movement_residue_exact_return (n j : Nat) (a b : Word (j+n)) (k : Nat) :
    encode (j+n) (movement a b (k+3)) % 3^n =
      encode (j+n) (movement a b k) % 3^n := by rw [movement_period_three]
#print axioms movementSupport_residue
#print axioms movement_residue_stationary_iff
#print axioms movement_residue_exact_return
end SignalY.AffineRepeatedHorizon

import SignalY.NonsaturationRejection

/-! §7.328.4: one coefficient, diagonal depth, and diagonal-unit transport. -/
namespace SignalY.DirectionalConnectingClasses
open SignalY.SecondCenterCoefficients SignalY.SecondCenterMatrixReturns
open SignalY.SecondCenterGroupDiscrepancy SignalY.HigherCenterScalar

private theorem int_pow_dvd_iff (p : Nat) (hp : 1 < p) (a b : Nat) :
    (p : Int)^a ∣ (p : Int)^b ↔ a ≤ b := by
  simp only [← Int.natCast_pow,Int.ofNat_dvd]
  exact Nat.pow_dvd_pow_iff_le_right hp

def InScaledLayer (p : Nat) (a t : Nat) (y : Int) :=
  ∃ z : Int, (p : Int)^t ∣ z ∧ (p : Int)^a ∣ y-(p : Int)*z

/-- The pure quotient direction has a nonzero class killed by p.
Its boundary survives precisely below the ambient row cutoff. -/
theorem directional_class (p : Nat) (hp : 1 < p) (d t a : Nat)
    (hdt : d < t) (hta : t ≤ a) :
    let x := (p : Int)^(t-1)
    ((p : Int)^d ∣ x) ∧ ¬ ((p : Int)^t ∣ x) ∧
      (p : Int)*x = (p : Int)^t ∧
      (InScaledLayer p a t ((p : Int)*x) ↔ t=a) ∧
      (((p : Int)^a ∣ (p : Int)*x) ↔ t=a) := by
  dsimp only
  have hmul : (p : Int)*(p : Int)^(t-1) = (p : Int)^t := by
    conv => rhs; rw [show t=t-1+1 by omega,Int.pow_succ]
    exact Int.mul_comm _ _
  refine ⟨pow_le_dvd _ (by omega),fun h => ?_,hmul,?_,?_⟩
  · have hh := (int_pow_dvd_iff p hp t (t-1)).1 h
    omega
  · rw [hmul]
    constructor
    · rintro ⟨z,hz,he⟩
      by_cases hn : t=a
      · exact hn
      · have ha : t+1 ≤ a := by omega
        have hs : (p : Int)^(t+1) ∣ (p : Int)*z := by
          rw [Int.pow_succ]
          exact Int.mul_dvd_mul (Int.dvd_refl _) hz |> fun h => by simpa [Int.mul_comm] using h
        have hsum := Int.dvd_add (Int.dvd_trans (pow_le_dvd _ ha) he) hs
        rw [Int.sub_add_cancel] at hsum
        have bad := (int_pow_dvd_iff p hp (t+1) t).1 hsum
        omega
    · intro e
      subst a
      exact ⟨0,Int.dvd_zero _,by simp⟩
  · rw [hmul,int_pow_dvd_iff p hp]
    omega

theorem diagonal_depth_after_scaling (p : Nat) (hp : 1 < p) (w : Nat) (s t : Int) :
    (p : Int)^w ∣ (p : Int)*s-(p : Int)*t ↔ (p : Int)^(w-1) ∣ s-t := by
  cases w with
  | zero => simp
  | succ w =>
    change (p : Int)^(w+1) ∣ (p : Int)*s-(p : Int)*t ↔ (p : Int)^w ∣ s-t
    rw [Int.pow_succ,Int.mul_comm ((p : Int)^w),← Int.mul_sub]
    constructor
    · rintro ⟨k,hk⟩
      refine ⟨k,?_⟩
      rw [Int.mul_assoc] at hk
      exact Int.eq_of_mul_eq_mul_left (by omega : (p : Int) ≠ 0) hk
    · rintro ⟨k,hk⟩
      exact ⟨k,by rw [hk,Int.mul_assoc]⟩

def diagonal {n : Nat} (s : Fin n → Int) : Matrix n := fun i j => if i=j then s i else 0

private theorem diag_elem {n : Nat} (s : Fin n → Int) (i j : Fin n) (c : Int) :
    product (diagonal s) (elementary i j c) = elementary i j (s i*c) := by
  funext r k
  rw [product_right_elementary]
  by_cases a : r=i <;> by_cases b : k=j <;> simp [diagonal,elementary,a,b]

private theorem elem_diag {n : Nat} (s : Fin n → Int) (i j : Fin n) (c : Int) :
    product (elementary i j c) (diagonal s) = elementary i j (c*s j) := by
  funext r k
  rw [product_left_elementary]
  by_cases a : r=i
  · by_cases b : k=j
    · simp [diagonal,elementary,a,b]
    · simp [diagonal,elementary,a,b,Ne.symm b]
  · simp [elementary,a]

private theorem elem_same_zero {n : Nat} (i j : Fin n) (h : i ≠ j) (c d : Int) :
    product (elementary i j c) (elementary i j d) = matZero n := by
  funext r k
  rw [product_left_elementary]
  simp [elementary,Ne.symm h,matZero]

private theorem diagonal_add_one {n : Nat} (s : Fin n → Int) :
    onePlus (diagonal s) = diagonal (fun i => 1+s i) := by
  funext i j
  by_cases h : i=j <;> simp [onePlus,diagonal,h]

theorem diagonal_additive_bracket {n : Nat} (s : Fin n → Int) (i j : Fin n) (c : Int) :
    commutator (diagonal s) (elementary i j c) = elementary i j ((s i-s j)*c) := by
  change matSub (product (diagonal s) (elementary i j c))
    (product (elementary i j c) (diagonal s)) = _
  rw [diag_elem,elem_diag]
  funext r k
  by_cases h : r=i ∧ k=j <;> simp [elementary,matSub,h,Int.sub_mul,Int.mul_comm c]

/-- Inverse is certified on the source coordinate only. Admissibility
of the elementary entry transports that certificate to the output row. -/
private theorem source_unit_error (p : Int) (a b : Nat) (c z u : Int)
    (hc : p^a ∣ c*p^b) (hu : p^b ∣ z*u-1) : p^a ∣ c*(z*u-1) := by
  obtain ⟨k,hk⟩ := hu
  rw [hk,← Int.mul_assoc]
  exact Int.dvd_mul_of_dvd_left hc

theorem diagonal_group_bracket {n : Nat} (p : Int) (a : Fin n → Nat)
    (s u : Fin n → Int) (i j : Fin n) (ij : i ≠ j) (c : Int)
    (hc : p^a i ∣ c*p^a j)
    (inverse : RowCongruent p a
      (product (diagonal (fun k => 1+s k)) (diagonal u)) (identity n))
    (source : p^a j ∣ (1+s j)*u j-1) :
    RowCongruent p a
      (groupDiscrepancy (onePlus (diagonal s)) (onePlus (elementary i j c))
        (diagonal u) (onePlus (elementary i j (-c))))
      (elementary i j (((s i-s j)*c)*u j)) := by
  let g := diagonal (fun k => 1+s k)
  let q := (1+s i)*c*u j
  let H := onePlus (elementary i j (-c))
  change RowCongruent p a
    (groupDiscrepancy (onePlus (diagonal s)) (onePlus (elementary i j c)) (diagonal u) H) _
  rw [diagonal_add_one,groupDiscrepancy,onePlus_as_add,product_add_right,mul_one,
    product_add_left,diag_elem,elem_diag]
  have hmove : RowCongruent p a (matAdd (product g (diagonal u)) (elementary i j q))
      (matAdd (identity n) (elementary i j q)) := by
    intro r k
    have hh := inverse r k
    change _ ∣ (_ + _) - (_ + _)
    exact (show (product g (diagonal u) r k + elementary i j q r k) -
      (identity n r k + elementary i j q r k) =
      product g (diagonal u) r k - identity n r k by omega).symm ▸ hh
  have h := row_sub_same (row_mul_left hmove H) (identity n)
  apply row_trans h
  have ex : matSub (product (matAdd (identity n) (elementary i j q)) H) (identity n) =
      elementary i j (q-c) := by
    unfold H
    rw [onePlus_as_add,product_add_left,one_mul,product_add_right,mul_one,elem_same_zero i j ij]
    funext r k
    by_cases e : r=i ∧ k=j <;> simp [matSub,matAdd,matZero,elementary,e] <;> omega
  rw [ex]
  intro r k
  by_cases e : r=i ∧ k=j
  · simp only [e.1,e.2,elementary,true_and,ite_true]
    have eq : q-c-((s i-s j)*c*u j) = c*((1+s j)*u j-1) := by
      dsimp [q]
      simp only [Int.add_mul,Int.sub_mul,Int.one_mul,Int.mul_sub,Int.mul_add,Int.mul_one]
      have h1 : s j*c*u j = c*(s j*u j) := by ac_rfl
      have h2 : c*u j = c*u j := rfl
      rw [h1]
      omega
    rw [eq]
    exact source_unit_error p (a i) (a j) c (1+s j) (u j) hc source
  · simp [elementary,e]

theorem diagonal_unit_threshold (p : Int) (a b h : Nat) (hrow : h ≤ a)
    (c delta z u : Int) (hc : p^a ∣ c*p^b) (hu : p^b ∣ z*u-1) :
    p^h ∣ (delta*c)*u ↔ p^h ∣ delta*c := by
  refine ⟨?_,Int.dvd_mul_of_dvd_left⟩
  intro ht
  have err : p^h ∣ delta*(c*(z*u-1)) := Int.dvd_trans (pow_le_dvd p hrow)
    (Int.dvd_mul_of_dvd_right (source_unit_error p a b c z u hc hu))
  have step := Int.dvd_sub ((show p^h ∣ (delta*c*u)*z from Int.dvd_mul_of_dvd_left ht)) err
  have eq : (delta*c*u)*z-delta*(c*(z*u-1)) = delta*c := by
    simp only [Int.mul_sub,Int.mul_one]
    have h : delta*c*u*z = delta*(c*(z*u)) := by ac_rfl
    rw [h]
    omega
  rwa [eq] at step

theorem elementary_inverse_pair {n : Nat} (i j : Fin n) (ij : i ≠ j) (c : Int) :
    product (onePlus (elementary i j c)) (onePlus (elementary i j (-c))) = identity n ∧
    product (onePlus (elementary i j (-c))) (onePlus (elementary i j c)) = identity n := by
  have left (d : Int) :
      product (onePlus (elementary i j d)) (onePlus (elementary i j (-d))) = identity n := by
    simp only [onePlus_as_add,product_add_left,one_mul,product_add_right,mul_one,elem_same_zero i j ij]
    funext r k
    by_cases e : r=i ∧ k=j <;> simp [matAdd,matZero,elementary,e] <;> omega
  exact ⟨left c,by simpa using left (-c)⟩

theorem diagonal_group_additive_same_threshold {n : Nat} (p : Int) (a : Fin n → Nat)
    (s u : Fin n → Int) (i j : Fin n) (ij : i ≠ j) (c : Int)
    (hc : p^a i ∣ c*p^a j)
    (inverse : RowCongruent p a
      (product (diagonal (fun k => 1+s k)) (diagonal u)) (identity n))
    (source : p^a j ∣ (1+s j)*u j-1) (h : Nat) (hrow : h ≤ a i) :
    p^h ∣ groupDiscrepancy (onePlus (diagonal s)) (onePlus (elementary i j c))
        (diagonal u) (onePlus (elementary i j (-c))) i j ↔
    p^h ∣ commutator (diagonal s) (elementary i j c) i j := by
  have eq := (diagonal_group_bracket p a s u i j ij c hc inverse source) i j
  rw [diagonal_additive_bracket]
  simp only [elementary,true_and,ite_true] at eq ⊢
  have hr := Int.dvd_trans (pow_le_dvd p hrow) eq
  have unit := diagonal_unit_threshold p (a i) (a j) h hrow c (s i-s j) (1+s j) (u j) hc source
  refine ⟨fun hG => unit.1 ?_,fun hA => ?_⟩
  · have hsub := Int.dvd_sub hG hr
    rwa [Int.sub_sub_self] at hsub
  · have hadd := Int.dvd_add hr (unit.2 hA)
    rwa [Int.sub_add_cancel] at hadd

#print axioms directional_class
#print axioms diagonal_depth_after_scaling
#print axioms diagonal_group_bracket
#print axioms diagonal_unit_threshold
#print axioms elementary_inverse_pair
#print axioms diagonal_group_additive_same_threshold
end SignalY.DirectionalConnectingClasses

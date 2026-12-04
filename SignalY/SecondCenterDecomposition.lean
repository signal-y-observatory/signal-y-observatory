import SignalY.SecondCenterGroupDiscrepancy

namespace SignalY.SecondCenterDecomposition
open SignalY.SecondCenterCoefficients SignalY.SecondCenterMatrixReturns
  SignalY.SecondCenterGroupDiscrepancy

/-- Keep the exact invisible carrier and compare both ordered products on each row. -/
def LieCentral {n : Nat} (p : Int) (a : Fin n → Nat) (C : Matrix n) : Prop :=
  ∀ X, Allowed (InvisibleCoefficient p a) X → RowZero p a (commutator C X)

def GroupCentral {n : Nat} (p : Int) (a : Fin n → Nat) (C : Matrix n) : Prop :=
  ∀ X, Allowed (InvisibleCoefficient p a) X →
    RowCongruent p a (product (onePlus C) (onePlus X)) (product (onePlus X) (onePlus C))

theorem group_central_iff_lie {n : Nat} (p : Int) (a : Fin n → Nat) (C : Matrix n) :
    GroupCentral p a C ↔ LieCentral p a C := by
  simp only [GroupCentral, LieCentral, commutator_onePlus_expand, RowZero, RowCongruent, matSub]

private theorem elementary_allowed {n : Nat} (p : Int) (a : Fin n → Nat)
    (i j : Fin n) (c : Int) (hc : InvisibleCoefficient p a i j c) :
    Allowed (InvisibleCoefficient p a) (elementary i j c) := by
  intro r s
  by_cases h : r = i ∧ s = j
  · obtain ⟨rfl, rfl⟩ := h
    simpa [elementary] using hc
  · simp [InvisibleCoefficient, elementary, h]

private theorem diag_cmp {n : Nat} (p : Int) (a : Fin n → Nat) (C : Matrix n)
    (hC : LieCentral p a C) (i j : Fin n) (c : Int)
    (hc : InvisibleCoefficient p a i j c) :
    p^a i ∣ c*(C i i-C j j) := by
  have hh := hC _ (elementary_allowed p a i j c hc) i j
  simpa [commutator, product_right_elementary, product_left_elementary,
    Int.mul_sub, Int.mul_comm c (C i i)] using hh

/-- Recover the scalar at a maximal exponent. Keep every other exact coefficient
in the residual matrix; the two independent return tests kill that matrix modulo the rows. -/
theorem locked_scalar_decomposition {n : Nat} (p : Int) (hp : p ≠ 0)
    (a : Fin n → Nat) (C : Matrix n) (m : Fin n) (k : Nat)
    (hm : a m = k+1) (hmax : ∀ i, a i ≤ a m)
    (had : Allowed (InvisibleCoefficient p a) C) (hC : LieCentral p a C) :
    let s := C m m
    let H := matSub C (scalarMatrix s)
    (p ∣ s) ∧ Allowed (InvisibleCoefficient p a) H ∧
      FullAnnihilator p a (InvisibleCoefficient p a) H ∧
      C = matAdd (scalarMatrix s) H := by
  dsimp
  let s := C m m
  let H := matSub C (scalarMatrix s)
  change (p ∣ s) ∧ Allowed (InvisibleCoefficient p a) H ∧
    FullAnnihilator p a (InvisibleCoefficient p a) H ∧ C = matAdd (scalarMatrix s) H
  have hdiag (r : Fin n) : H r r = C r r - s := by simp [H, matSub, scalarMatrix]
  have hoff (r v : Fin n) (hr : r ≠ v) : H r v = C r v := by
    simp [H, matSub, scalarMatrix, hr]
  have small (i : Fin n) (hi : a i < a m) : p^a i ∣ H i i := by
    have h : InvisibleCoefficient p a i m 1 := by
      have he : a i+1-a m = 0 := by omega
      simp [InvisibleCoefficient, he]
    simpa [hdiag, s] using diag_cmp p a C hC i m 1 h
  have large (i : Fin n) (hi : a i = a m) : p^k ∣ H i i := by
    have h : InvisibleCoefficient p a i m p := by
      have he : a i+1-a m = 1 := by omega
      simpa only [InvisibleCoefficient, he, Int.pow_one] using (Int.dvd_refl p)
    apply (return_terminal p (H i i) hp k).mp
    simpa [hdiag, s, hi, hm] using diag_cmp p a C hC i m p h
  have hs : p ∣ s := row_not_smaller_divides_p p a m m _ (Nat.le_refl _) (had m m)
  refine ⟨hs, ?_, ?_, ?_⟩
  · intro i j
    by_cases hij : i = j
    · subst j
      have he : a i+1-a i = 1 := by omega
      have hCi := had i i
      simp only [InvisibleCoefficient, he, Int.pow_one] at hCi ⊢
      rw [hdiag]
      exact Int.dvd_sub hCi hs
    · rw [hoff _ _ hij]
      exact had i j
  · apply (elementary_iff_full_annihilator p a _ (fun _ _ => Int.dvd_zero _) H).mp
    intro i j c hc
    have hX := elementary_allowed p a i j c hc
    have hc0 := hC _ hX
    have hbound (r : Fin n) : a r ≤ k+1 := by simpa [hm] using hmax r
    have atLeft : p^a i ∣ H i i*c := by
      rcases Nat.lt_or_eq_of_le (hmax i) with h | h
      · exact Int.dvd_mul_of_dvd_left (small i h)
      · have hh := (terminal_scalar_in_full_annihilator p (H i i) a k hbound
          (large i h) _ hX).1 i j
        simpa [product_scalar_left, elementary] using hh
    have atRight : p^a i ∣ c*H j j := by
      rcases Nat.lt_or_eq_of_le (hmax j) with h | h
      · have hcomp := invisible_mod_compatible p a (elementary i j c) hX i j
        simp only [elementary, eq_self, and_self, ite_true] at hcomp
        obtain ⟨v,hv⟩ := small j h
        rw [hv, ← Int.mul_assoc]
        exact Int.dvd_mul_of_dvd_left hcomp
      · have hh := (terminal_scalar_in_full_annihilator p (H j j) a k hbound
          (large j h) _ hX).2 i j
        simpa [product_scalar_right, elementary, Int.mul_comm (H j j) c] using hh
    constructor <;> intro r v
    · rw [product_right_elementary]
      by_cases hv : v = j
      · subst v
        simp only [ite_true]
        by_cases hr : r = i
        · subst r; exact atLeft
        · rw [hoff _ _ hr]
          simpa [commutator, product_right_elementary, product_left_elementary, hr] using hc0 r j
      · simp [hv]
    · rw [product_left_elementary]
      by_cases hr : r = i
      · subst r
        simp only [ite_true]
        by_cases hv : v = j
        · subst v; exact atRight
        · rw [hoff _ _ (Ne.symm hv)]
          have hh := hc0 i v
          simp [commutator, product_right_elementary, product_left_elementary, hv] at hh
          exact hh
      · simp [hr]
  · funext i j
    simp only [matAdd, H, matSub]
    omega

theorem scalar_annihilator_is_central {n : Nat} (p s : Int) (a : Fin n → Nat)
    (H : Matrix n) (hH : FullAnnihilator p a (InvisibleCoefficient p a) H) :
    LieCentral p a (matAdd (scalarMatrix s) H) := by
  intro X hx r v
  have h := hH X hx
  simp only [commutator, product_add_left, product_add_right, matAdd,
    product_scalar_left, product_scalar_right]
  have he : s*X r v+product H X r v-(s*X r v+product X H r v) =
      product H X r v-product X H r v := by omega
  rw [he]
  exact Int.dvd_sub (h.1 r v) (h.2 r v)

/-- The referent is an existing maximal column, not a new index. -/
theorem maximal_exponent_index (n : Nat) (a : Fin (n+1) → Nat) :
    ∃ m, ∀ i, a i ≤ a m := by
  induction n with
  | zero =>
    exact ⟨0, fun i => by have hi : i = 0 := Fin.ext (by have h := i.isLt; change i.val = 0; omega); simp [hi]⟩
  | succ n ih =>
    obtain ⟨m, hm⟩ := ih (fun i => a i.castSucc)
    let j := Fin.last (n+1)
    by_cases h : a j ≤ a m.castSucc
    · refine ⟨m.castSucc, fun i => Fin.lastCases h hm i⟩
    · have hj : a m.castSucc ≤ a j := by omega
      exact ⟨j, fun i => Fin.lastCases (Nat.le_refl _) (fun i => Nat.le_trans (hm i) hj) i⟩

/-- Scalar recovery is independent of the choice of representative at the terminal precision. -/
theorem scalar_witness_unique_mod_terminal {n : Nat} (p : Int) (hp : p ≠ 0)
    (a : Fin n → Nat) (m : Fin n) (k : Nat) (hm : a m = k+1)
    (C H : Matrix n) (s : Int)
    (hH : FullAnnihilator p a (InvisibleCoefficient p a) H)
    (hC : RowCongruent p a C (matAdd (scalarMatrix s) H)) :
    p^k ∣ C m m-s := by
  have hE := (elementary_iff_full_annihilator p a _ (fun _ _ => Int.dvd_zero _) H).mpr hH
  have hterm := annihilator_diagonal_terminal p hp a _ H m k hm
    (invisible_admits_diagonal_p p a m) hE
  have hh := hC m m
  simp [matAdd, scalarMatrix, hm] at hh
  have hpow : p^k ∣ p^(k+1) := ⟨p, by rw [Int.pow_succ]⟩
  have he : C m m-s = (C m m-(s+H m m))+H m m := by omega
  rw [he]
  exact Int.dvd_add (Int.dvd_trans hpow hh) hterm

/-- Concrete first-center classification on the positive finite cyclic carrier.
The empty exact carrier is included. -/
theorem group_center_iff_locked_scalar {n : Nat} (p : Int) (hp : p ≠ 0)
    (a : Fin n → Nat) (ha : ∀ i, 0 < a i) (C : Matrix n)
    (had : Allowed (InvisibleCoefficient p a) C) :
    GroupCentral p a C ↔ ∃ s H, (p ∣ s) ∧
      Allowed (InvisibleCoefficient p a) H ∧
      FullAnnihilator p a (InvisibleCoefficient p a) H ∧
      C = matAdd (scalarMatrix s) H := by
  rw [group_central_iff_lie]
  constructor
  · intro hC
    cases n with
    | zero =>
      refine ⟨0, C, Int.dvd_zero _, had, ?_, ?_⟩
      · intro X _; constructor <;> intro i <;> exact Fin.elim0 i
      · funext i; exact Fin.elim0 i
    | succ n =>
      obtain ⟨m, hm⟩ := maximal_exponent_index n a
      have hmk : a m = (a m-1)+1 := by have h := ha m; omega
      exact ⟨C m m, matSub C (scalarMatrix (C m m)),
        locked_scalar_decomposition p hp a C m _ hmk hm had hC⟩
  · rintro ⟨s, H, _, _, hH, rfl⟩
    exact scalar_annihilator_is_central p s a H hH

/-- The equation (9) witness is recovered from group centrality of the
exact discrepancy, instead of supplying the decomposition as an assumption. -/
theorem central_discrepancy_equation_nine {n : Nat} (p : Int) (hp : p ≠ 0)
    (a : Fin n → Nat) (ha : ∀ i, 0 < a i) (N X : Matrix n)
    (hn : Allowed (InvisibleCoefficient p a) N)
    (hx : Allowed (InvisibleCoefficient p a) X)
    (d : Nat) (hd : ∀ i, a i ≤ d+1) :
    let C := groupDiscrepancy (onePlus N) (onePlus X)
      (onePlus (inverseCorrection N d)) (onePlus (inverseCorrection X d))
    GroupCentral p a C →
    ∃ s H, (p ∣ s) ∧ Allowed (InvisibleCoefficient p a) H ∧
      FullAnnihilator p a (InvisibleCoefficient p a) H ∧
      C = matAdd (scalarMatrix s) H ∧
      ∀ r v, p^a r ∣ commutator N X r v -
        (s*product (onePlus X) (onePlus N) r v+H r v) := by
  dsimp
  intro hC
  obtain ⟨s,H,hs,had,hH,he⟩ := (group_center_iff_locked_scalar p hp a ha _
     (concrete_discrepancy_allowed p a N X hn hx d)).mp hC
  refine ⟨s,H,hs,had,hH,he, ?_⟩
  apply discrepancy_equation_nine p a N X H s d hn hx hd hH
  rw [he]
  exact row_refl _ _ _

#print axioms locked_scalar_decomposition
#print axioms group_central_iff_lie
#print axioms scalar_witness_unique_mod_terminal
#print axioms group_center_iff_locked_scalar
#print axioms central_discrepancy_equation_nine

end SignalY.SecondCenterDecomposition

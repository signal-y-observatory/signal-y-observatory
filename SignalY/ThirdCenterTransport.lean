import SignalY.HigherCenterScalar

namespace SignalY.ThirdCenterTransport

open SignalY.SecondCenterMatrixReturns SignalY.SecondCenterGroupDiscrepancy
  SignalY.SecondCenterCorrespondence SignalY.HigherCenterScalar

def LieThird {n : Nat} (p : Int) (a : Fin n → Nat) (N : Matrix n) : Prop :=
  ∀ X, Admitted p a X → LieSecond p a (commutator N X)

def GroupThird {n : Nat} (p : Int) (a : Fin n → Nat) (N : Matrix n) (d : Nat) : Prop :=
  ∀ X, Admitted p a X → GroupSecond p a (discrepancy N X d) d

private theorem admitted_mul {n : Nat} {p : Int} {a : Fin n → Nat} {A B : Matrix n}
    (hA : Admitted p a A) (hB : Admitted p a B) : Admitted p a (product A B) :=
  lowers_weaken (e := 1) (by decide) (lowers_mul p a 1 1 A B hA hB)

private theorem zero_of_representative {n : Nat} {p : Int} {a : Fin n → Nat}
    {A B : Matrix n} (hab : RowCongruent p a A B) (hb : ∀ i j, p^a i ∣ B i j) :
    ∀ i j, p^a i ∣ A i j := by
  intro i j
  have h := Int.dvd_add (hab i j) (hb i j)
  rwa [show A i j - B i j + B i j = A i j by omega] at h

private theorem k_transfer {n : Nat} {p : Int} {a : Fin n → Nat} {A B : Matrix n}
    (hab : RowCongruent p a A B) (hb : K p a B) : K p a A := by
  intro Y hy
  exact ⟨zero_of_representative (row_mul_left hab Y) (hb Y hy).1,
    zero_of_representative (row_mul_right hab (invisible_mod_compatible p a Y hy)) (hb Y hy).2⟩

private theorem j2_transfer {n : Nat} {p : Int} {a : Fin n → Nat} {A B : Matrix n}
    (hab : RowCongruent p a A B) (hb : J2 p a B) : J2 p a A := by
  intro Y hy
  exact ⟨k_transfer (row_mul_left hab Y) (hb Y hy).1,
    k_transfer (row_mul_right hab (invisible_mod_compatible p a Y hy)) (hb Y hy).2⟩

private theorem k_right_mul {n : Nat} {p : Int} {a : Fin n → Nat} {A U : Matrix n}
    (hA : K p a A) (hu : Admitted p a U) : K p a (product A U) := by
  intro Y hy
  refine ⟨?_, ?_⟩
  · rw [product_assoc]
    exact (hA _ (admitted_mul hu hy)).1
  · rw [← product_assoc]
    have hz : RowCongruent p a (product Y A) (matZero n) := by
      intro i j
      simpa [matZero] using (hA Y hy).2 i j
    intro i j
    have hzero : product (matZero n) U i j = 0 := by
      unfold product
      simp only [matZero, Int.zero_mul]
      generalize List.finRange n = l
      induction l with
      | nil => rfl
      | cons x xs ih => simpa using ih
    simpa [hzero] using row_mul_left hz U i j

private theorem k_add {n : Nat} {p : Int} {a : Fin n → Nat} {A B : Matrix n}
    (ha : K p a A) (hb : K p a B) : K p a (matAdd A B) := by
  intro Y hy
  constructor <;> intro i j
  · rw [product_add_left]
    exact Int.dvd_add ((ha Y hy).1 i j) ((hb Y hy).1 i j)
  · rw [product_add_right]
    exact Int.dvd_add ((ha Y hy).2 i j) ((hb Y hy).2 i j)

private theorem j2_onePlus {n : Nat} {p : Int} {a : Fin n → Nat} {A U : Matrix n}
    (hA : J2 p a A) (hu : Admitted p a U) : J2 p a (product A (onePlus U)) := by
  rw [onePlus_as_add,product_add_right,mul_one]
  intro Y hy
  rw [product_add_left, product_add_right]
  refine ⟨k_add (hA Y hy).1 ?_, k_add (hA Y hy).2 ?_⟩
  · rw [product_assoc]
    exact (hA _ (admitted_mul hu hy)).1
  · rw [← product_assoc]
    exact k_right_mul (hA Y hy).2 hu

/-- Right multiplication by an admitted unit preserves and reflects J₂.
The inverse certificate is checked at exactly the same row residues. -/
theorem j2_right_unit_iff {n : Nat} (p : Int) (a : Fin n → Nat)
    (H U : Matrix n) (hH : Admitted p a H) (hU : Admitted p a U)
    (d : Nat) (hd : ∀ i, a i ≤ d+1) :
    J2 p a (product H (onePlus U)) ↔ J2 p a H := by
  refine ⟨?_, fun h => j2_onePlus h hU⟩
  intro h
  have hBack := j2_onePlus h (inverse_correction_allowed p a U hU d)
  rw [product_assoc] at hBack
  have hInv := row_mul_right (invisible_inverse_series p a U hU d hd).2
    (invisible_mod_compatible p a H hH)
  rw [mul_one] at hInv
  exact j2_transfer (row_symm hInv) hBack

private theorem lieSecond_scalar_remainder {n : Nat} {p : Int} {a : Fin n → Nat}
    (hp : p ≠ 0) (ha : ∀ i, 0 < a i) (D : Matrix n) (had : Admitted p a D) :
    LieSecond p a D ↔ ∃ s, (p ∣ s) ∧ J2 p a (matSub D (scalarMatrix s)) := by
  rw [lie_second_iff_scalar_J2 p hp a ha D had]
  constructor
  · rintro ⟨s,H,hs,_,hH,rfl⟩
    have he : matSub (matAdd (scalarMatrix s) H) (scalarMatrix s) = H := by
      funext i j
      simp only [matSub,matAdd]
      omega
    refine ⟨s,hs,?_⟩
    rw [he]
    exact hH
  · rintro ⟨s,hs,hH⟩
    refine ⟨s,_,hs,subtract_admitted_scalar p a D s had hs,hH,?_⟩
    funext i j
    simp only [matAdd,matSub]
    omega

private theorem lie_return_admitted {n : Nat} {p : Int} {a : Fin n → Nat}
    {N X : Matrix n} (hn : Admitted p a N) (hx : Admitted p a X) :
    Admitted p a (commutator N X) := by
  intro i j
  exact Int.dvd_sub (admitted_mul hn hx i j) (admitted_mul hx hn i j)

/-- The third Lie gate subtracts sI before testing the ordered returns. -/
theorem lie_third_iff_scalar_return {n : Nat} (p : Int) (hp : p ≠ 0)
    (a : Fin n → Nat) (ha : ∀ i, 0 < a i) (N : Matrix n) (hn : Admitted p a N) :
    LieThird p a N ↔ ∀ X, Admitted p a X →
      ∃ s, (p ∣ s) ∧ J2 p a (matSub (commutator N X) (scalarMatrix s)) := by
  constructor <;> intro h X hx
  · exact (lieSecond_scalar_remainder hp ha _ (lie_return_admitted hn hx)).mp (h X hx)
  · exact (lieSecond_scalar_remainder hp ha _ (lie_return_admitted hn hx)).mpr (h X hx)

/-- The third group gate subtracts s((I+X)(I+N)), not sI.
This is an exact equivalence and does not yet identify the two gates. -/
theorem group_third_iff_ordered_scalar_return {n : Nat} (p : Int) (hp : p ≠ 0)
    (a : Fin n → Nat) (ha : ∀ i, 0 < a i) (N : Matrix n) (hn : Admitted p a N)
    (d : Nat) (hd : ∀ i, a i ≤ d+1) :
    GroupThird p a N d ↔ ∀ X, Admitted p a X →
      ∃ s, (p ∣ s) ∧ J2 p a
        (matSub (commutator N X) (product (scalarMatrix s) (product (onePlus X) (onePlus N)))) := by
  have gate (X : Matrix n) (hx : Admitted p a X) :
      GroupSecond p a (discrepancy N X d) d ↔ ∃ s, (p ∣ s) ∧ J2 p a
        (matSub (commutator N X) (product (scalarMatrix s) (product (onePlus X) (onePlus N)))) := by
    let C := discrepancy N X d
    let Q := product (onePlus X) (onePlus N)
    have hc : Admitted p a C := concrete_discrepancy_allowed p a N X hn hx d
    have hq : Q = onePlus (composeCorrection X N) := onePlus_product X N
    have he : RowCongruent p a (product C Q) (commutator N X) :=
      concrete_invisible_group_discrepancy p a N X hn hx d hd
    rw [group_second_iff_lie_second p hp a ha C hc d hd,
      lieSecond_scalar_remainder hp ha C hc]
    have scalar_gate (s : Int) (hs : p ∣ s) :
        J2 p a (matSub C (scalarMatrix s)) ↔
        J2 p a (matSub (commutator N X) (product (scalarMatrix s) Q)) := by
      have htransport := row_sub_same he (product (scalarMatrix s) Q)
      rw [← product_sub_left] at htransport
      have hu := j2_right_unit_iff p a (matSub C (scalarMatrix s)) (composeCorrection X N)
        (subtract_admitted_scalar p a C s hc hs) (compose_correction_allowed p a X N hx hn) d hd
      rw [← hq] at hu
      exact ⟨fun h => j2_transfer (row_symm htransport) (hu.mpr h),
        fun h => hu.mp (j2_transfer htransport h)⟩
    exact ⟨fun ⟨s,hs,h⟩ => ⟨s,hs,(scalar_gate s hs).mp h⟩,
      fun ⟨s,hs,h⟩ => ⟨s,hs,(scalar_gate s hs).mpr h⟩⟩
  exact ⟨fun h X hx => (gate X hx).mp (h X hx), fun h X hx => (gate X hx).mpr (h X hx)⟩

/-- The scalar correction cannot simply be deleted for every admitted scalar
and movement. This tests the dropped term, not a claim that Z₃ and L₃ differ. -/
theorem scalar_correction_can_escape_J2 :
    let a : Fin 2 → Nat := fun i => if i = 0 then 5 else 4
    let U : Matrix 2 := elementary 1 0 1
    (2 : Int) ∣ 2 ∧ Admitted 2 a U ∧ ¬ J2 2 a (product (scalarMatrix 2) U) := by
  let a : Fin 2 → Nat := fun i => if i = 0 then 5 else 4
  let U : Matrix 2 := elementary 1 0 1
  let E : Matrix 2 := elementary 1 1 2
  have admit_elementary (i j : Fin 2) (c : Int)
      (hc : InvisibleCoefficient 2 a i j c) : Admitted 2 a (elementary i j c) := by
    intro r v
    by_cases h : r = i ∧ v = j
    · obtain ⟨rfl,rfl⟩ := h
      simpa [elementary] using hc
    · simp [elementary, InvisibleCoefficient,h]
  change (2 : Int) ∣ 2 ∧ Admitted 2 a U ∧ ¬ J2 2 a (product (scalarMatrix 2) U)
  have hE : Admitted 2 a E := admit_elementary 1 1 2 (by unfold InvisibleCoefficient; decide)
  refine ⟨Int.dvd_refl _, admit_elementary 1 0 1 (by unfold InvisibleCoefficient; decide), ?_⟩
  intro h
  have hz := (((h E hE).2 E hE).2) 1 0
  have hval : product E (product E (product (scalarMatrix 2) U)) 1 0 = 8 := by
    rw [show E = elementary 1 1 (2 : Int) by rfl]
    simp [product_left_elementary, product_scalar_left, U, elementary]
  rw [hval] at hz
  exact (by decide : ¬ ((2 : Int)^a 1 ∣ 8)) hz

#print axioms j2_right_unit_iff
#print axioms lie_third_iff_scalar_return
#print axioms group_third_iff_ordered_scalar_return
#print axioms scalar_correction_can_escape_J2


open SignalY.SecondCenterCoefficients SignalY.SecondCenterDecomposition

private theorem j2_add_matrix {n : Nat} {p : Int} {a : Fin n → Nat} {A B : Matrix n}
    (hA : J2 p a A) (hB : J2 p a B) : J2 p a (matAdd A B) := by
  intro Y hy
  rw [product_add_left, product_add_right]
  exact ⟨k_add (hA Y hy).1 (hB Y hy).1, k_add (hA Y hy).2 (hB Y hy).2⟩

private theorem j2_bundle {n : Nat} {p : Int} {a : Fin n → Nat}
    (N : Matrix n) (l : List (Matrix n))
    (h : ∀ X, X ∈ l → J2 p a (commutator N X)) : J2 p a (commutator N (bundle l)) := by
  induction l with
  | nil =>
    have hz : commutator N (bundle []) = matZero n := by
      funext i j
      simp [bundle, commutator,product,matZero]
    rw [hz]
    have h0 (xs : List (Fin n)) : (xs.map (fun _ => (0 : Int))).sum = 0 := by
      induction xs with
      | nil => rfl
      | cons _ _ ih => simp [ih]
    intro X _
    have hL : product (matZero n) X = matZero n := by
      funext i j; simp [product, matZero, h0]
    have hR : product X (matZero n) = matZero n := by
      funext i j; simp [product, matZero, h0]
    rw [hL,hR]
    exact ⟨fun Y _ => ⟨fun i j => by simp [product,matZero,h0],
      fun i j => by simp [product,matZero,h0]⟩,
      fun Y _ => ⟨fun i j => by simp [product,matZero,h0],
        fun i j => by simp [product,matZero,h0]⟩⟩
  | cons A l ih =>
    have he : commutator N (bundle (A::l)) =
        matAdd (commutator N A) (commutator N (bundle l)) := by
      change commutator N (matAdd A (bundle l)) = _
      funext i j
      simp only [commutator, product_add_right, product_add_left, matAdd]
      omega
    rw [he]
    exact j2_add_matrix (h _ (by simp)) (ih (fun B hb => h B (by simp [hb])))

private theorem j2_elementary_lift {n : Nat} {p : Int} {a : Fin n → Nat}
    (N : Matrix n) (h : ∀ i j c, InvisibleCoefficient p a i j c →
      J2 p a (commutator N (elementary i j c)))
    (X : Matrix n) (hx : Admitted p a X) : J2 p a (commutator N X) := by
  rw [← bundle_recover X]
  apply j2_bundle
  intro A hA
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hA
  apply j2_bundle
  intro B hB
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hB
  exact h i j _ (hx i j)

/-- Extract the precision available in J₂ by reaching a maximal source column. -/
private theorem j2_slot_bound {n : Nat} {p : Int} {a : Fin n → Nat} (hp : p ≠ 0)
    (ha : ∀ i, 0 < a i) (m : Fin n) (hm : ∀ i, a i ≤ a m)
    {H : Matrix n} (hH : J2 p a H) (r j : Fin n) :
    p^(a r-1-(a j+1-a m)) ∣ H r j := by
  let c := p^(a j+1-a m)
  have hc : InvisibleCoefficient p a j m c := Int.dvd_refl _
  have hk := (hH _ (HigherCenterScalar.elementary_admitted hc)).1
  have hz := (first_annihilator_exact_support p hp a ha m hm _).mp hk r m
  apply (power_factor_threshold p (H r j) hp (a r-1) (a j+1-a m)).mp
  simpa [kExp,product_right_elementary,c] using hz

private theorem maximal_scalar_in_j2 {n : Nat} {p : Int} {a : Fin n → Nat} (hp : p ≠ 0)
    (ha : ∀ i, 0 < a i) (m : Fin n) (hm : ∀ i, a i ≤ a m)
    (s : Int) (hs : p^(a m-2) ∣ s) : J2 p a (scalarMatrix s) := by
  intro X hx
  rw [show product (scalarMatrix s) X = (fun i j => s * X i j) by
    funext i j; exact product_scalar_left X s i j,
    show product X (scalarMatrix s) = (fun i j => s * X i j) by
      funext i j; exact product_scalar_right X s i j]
  have h (i j : Fin n) : p^(kExp a (a m) i j) ∣ s * X i j := by
    have hi := hm i
    have hj := hm j
    have hle : kExp a (a m) i j ≤ (a m-2)+(a i+1-a j) := by
      unfold kExp
      split <;> omega
    apply Int.dvd_trans (pow_le_dvd p hle)
    obtain ⟨u,hu⟩ := hs
    obtain ⟨v,hv⟩ := hx i j
    refine ⟨u*v,?_⟩
    change X i j = p^(a i+1-a j) * v at hv
    rw [hu,hv,Int.pow_add]
    ac_rfl
  have hk := (first_annihilator_exact_support p hp a ha m hm (fun i j => s * X i j)).mpr h
  exact ⟨hk, hk⟩

private theorem locked_diag_recover {n : Nat} {p : Int} {a : Fin n → Nat} (hp : p ≠ 0)
    (ha : ∀ i, 0 < a i) (m : Fin n) (hm : ∀ i, a i ≤ a m)
    {D W : Matrix n} {s t : Int} (hw : Admitted p a W)
    (hunit : onePlus W m m = 1+p*t)
    (hd : p^(a m-2) ∣ D m m)
    (hr : J2 p a (matSub D (product (scalarMatrix s) (onePlus W)))) :
    J2 p a D := by
  have he : a m+1-a m = 1 := by omega
  have hh := j2_slot_bound hp ha m hm hr m m
  have hc : p^(a m-2) ∣ D m m - s*(1+p*t) := by
    simpa [he,show a m-1-1 = a m-2 by omega,matSub,product_scalar_left,hunit] using hh
  have hs' := Int.dvd_sub hd hc
  rw [show D m m - (D m m - s*(1+p*t)) = s*(1+p*t) by omega] at hs'
  have hs := cancel_one_add_mul p hp _ s t hs'
  have h := j2_add_matrix hr (j2_onePlus (maximal_scalar_in_j2 hp ha m hm s hs) hw)
  have hrew : matAdd (matSub D (product (scalarMatrix s) (onePlus W)))
      (product (scalarMatrix s) (onePlus W)) = D := by
    funext i j
    simp only [matAdd,matSub]
    omega
  rwa [hrew] at h

/-- If every elementary return has an ordered scalar witness, the diagonal
probes first pin the off-diagonal coefficients. Then the same maximal slot
forces the scalar return of every elementary probe into J₂. -/
private theorem remove_ordered_scalars {n : Nat} {p : Int} {a : Fin n → Nat} (hp : p ≠ 0)
    (ha : ∀ i, 0 < a i) (m : Fin n) (hm : ∀ i, a i ≤ a m) (N : Matrix n)
    (h : ∀ i j c, InvisibleCoefficient p a i j c → ∃ s W t,
      Admitted p a W ∧ onePlus W m m = 1+p*t ∧
      J2 p a (matSub (commutator N (elementary i j c))
        (product (scalarMatrix s) (onePlus W)))) :
    ∀ X, Admitted p a X → J2 p a (commutator N X) := by
  have hDiag (i : Fin n) : J2 p a (commutator N (elementary i i p)) := by
    obtain ⟨s,W,t,hw,hq,hr⟩ := h i i p (invisible_admits_diagonal_p p a i)
    apply locked_diag_recover hp ha m hm hw hq _ hr
    rw [diagonal_test_zero]
    exact Int.dvd_zero _
  have hOff (r j : Fin n) (hne : r ≠ j) :
      p^(a r-1-(a j+1-a m)) ∣ p*N r j := by
    have hb := j2_slot_bound hp ha m hm (hDiag j) r j
    rwa [diagonal_test_reads_reverse N (Ne.symm hne) p] at hb
  have hCross (i j : Fin n) (c : Int) (hc : InvisibleCoefficient p a i j c)
      (hne : i ≠ j) (hmij : m = i ∨ m = j) : p^(a m-2) ∣ c * N j i := by
    have hNb := hOff j i (Ne.symm hne)
    have hn := (power_factor_threshold p (N j i) hp (a j-1-(a i+1-a m)) 1).mp
      (by simpa only [Int.pow_one, Int.mul_comm (N j i) p] using hNb)
    have hi := hm i
    have hj := hm j
    have hle : a m-2 ≤ (a i+1-a j)+(a j-1-(a i+1-a m)-1) := by
      rcases hmij with he | he <;> rw [he] at * <;> omega
    apply Int.dvd_trans (pow_le_dvd p hle)
    obtain ⟨u,hu⟩ := hc
    obtain ⟨v,hv⟩ := hn
    refine ⟨u*v,?_⟩
    rw [hu,hv,Int.pow_add]
    ac_rfl
  apply j2_elementary_lift N
  intro i j c hc
  obtain ⟨s,W,t,hw,hq,hr⟩ := h i j c hc
  apply locked_diag_recover hp ha m hm hw hq _ hr
  by_cases hij : i = j
  · subst j
    rw [diagonal_test_zero]
    exact Int.dvd_zero _
  · obtain ⟨h1,h2⟩ := offdiag_test_ordered_returns N i j m c
    unfold commutator
    rw [h1,h2]
    by_cases hmi : m = i
    · have hmj : m ≠ j := fun hx => hij (hmi.symm.trans hx)
      simpa [hmi,hmj,hij,Int.dvd_neg] using hCross i j c hc hij (Or.inl hmi)
    · by_cases hmj : m = j
      · simpa [hmj,hmi,Ne.symm hij,Int.mul_comm c] using hCross i j c hc hij (Or.inr hmj)
      · simp [hmi,hmj]

/-- On this concrete carrier the two third centers have the same
allowed return test. The transport factor is retained until the
maximal diagonal has certified that the scalar lies in J₂. -/
theorem third_centers_common_ordered_return {n : Nat} (p : Int) (hp : p ≠ 0)
    (a : Fin n → Nat) (ha : ∀ i, 0 < a i) (N : Matrix n) (hn : Admitted p a N)
    (d : Nat) (hd : ∀ i, a i ≤ d+1) :
    (GroupThird p a N d ↔ ∀ X, Admitted p a X → J2 p a (commutator N X)) ∧
    (LieThird p a N ↔ ∀ X, Admitted p a X → J2 p a (commutator N X)) := by
  have group_gate := group_third_iff_ordered_scalar_return p hp a ha N hn d hd
  have lie_gate := lie_third_iff_scalar_return p hp a ha N hn
  have zero_at {X : Matrix n} (v : Matrix n) :
      matSub X (product (scalarMatrix (0 : Int)) v) = X := by
    funext i j
    simp [matSub, product_scalar_left]
  have zero_scalar {X : Matrix n} : matSub X (scalarMatrix (0 : Int)) = X := by
    rw [← mul_one (scalarMatrix (0 : Int))]
    exact zero_at _
  have empty_or_lock :
      (∀ X, Admitted p a X → J2 p a (commutator N X)) ∨
      (∃ m, ∀ i, a i ≤ a m) := by
    cases n with
    | zero =>
      exact Or.inl (fun X _ Y _ => ⟨fun Z _ => ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩,
        fun Z _ => ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩⟩)
    | succ n => exact Or.inr (maximal_exponent_index n a)
  constructor
  · rw [group_gate]
    refine ⟨?_,fun h X hx => ⟨0,Int.dvd_zero _,by rw [zero_at]; exact h X hx⟩⟩
    intro h
    rcases empty_or_lock with hv | ⟨m,hm⟩
    · exact hv
    · apply remove_ordered_scalars hp ha m hm N
      intro i j c hc
      let X := elementary i j c
      have hx : Admitted p a X := HigherCenterScalar.elementary_admitted hc
      obtain ⟨s,_,hs⟩ := h X hx
      obtain ⟨t,ht⟩ := discrepancy_diagonal_has_unit_shape p a X N m hx hn
      rw [onePlus_product] at hs ht
      exact ⟨s,composeCorrection X N,t,compose_correction_allowed p a X N hx hn,ht,hs⟩
  · rw [lie_gate]
    refine ⟨?_,fun h X hx => ⟨0,Int.dvd_zero _,by rw [zero_scalar]; exact h X hx⟩⟩
    intro h
    rcases empty_or_lock with hv | ⟨m,hm⟩
    · exact hv
    · apply remove_ordered_scalars hp ha m hm N
      intro i j c hc
      obtain ⟨s,_,hs⟩ := h _ (HigherCenterScalar.elementary_admitted hc)
      have hzero : onePlus (matZero n) = identity n := by
        rw [onePlus_as_add]
        funext r v
        simp [matAdd,matZero]
      refine ⟨s,matZero n,0,fun r v => by simp [matZero, InvisibleCoefficient],?_,?_⟩
      · rw [hzero]
        simp [identity,scalarMatrix]
      · rwa [hzero,mul_one]

theorem group_third_iff_lie_third {n : Nat} (p : Int) (hp : p ≠ 0)
    (a : Fin n → Nat) (ha : ∀ i, 0 < a i) (N : Matrix n) (hn : Admitted p a N)
    (d : Nat) (hd : ∀ i, a i ≤ d+1) : GroupThird p a N d ↔ LieThird p a N :=
  (third_centers_common_ordered_return p hp a ha N hn d hd).1.trans
    (third_centers_common_ordered_return p hp a ha N hn d hd).2.symm

#print axioms third_centers_common_ordered_return
#print axioms group_third_iff_lie_third

end SignalY.ThirdCenterTransport

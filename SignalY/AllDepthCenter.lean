import SignalY.AllDepthAnnihilator
import SignalY.ThirdCenterTransport

namespace SignalY.AllDepthCenter

open SignalY.SecondCenterCoefficients SignalY.SecondCenterMatrixReturns
  SignalY.SecondCenterGroupDiscrepancy SignalY.SecondCenterCorrespondence
  SignalY.SecondCenterDecomposition SignalY.HigherCenterScalar SignalY.AllDepthAnnihilator

/-- Recursive upper central tests on the original row residues. -/
def LieLayer {n : Nat} (p : Int) (a : Fin n → Nat) : Nat → Matrix n → Prop
  | 0 => RowZero p a
  | k+1 => fun N => ∀ X, Admitted p a X → LieLayer p a k (commutator N X)

def GroupLayer {n : Nat} (p : Int) (a : Fin n → Nat) (d : Nat) : Nat → Matrix n → Prop
  | 0 => RowZero p a
  | k+1 => fun N => ∀ X, Admitted p a X → GroupLayer p a d k (discrepancy N X d)

abbrev Returns {n : Nat} (p : Int) (a : Fin n → Nat) (m : Fin n) (k : Nat) (N : Matrix n) :=
  ∀ X, Admitted p a X → OnJ p a m k (commutator N X)

abbrev ScalarRemainder {n : Nat} (p : Int) (a : Fin n → Nat) (m : Fin n) (k : Nat)
    (N : Matrix n) := ∃ s, (p ∣ s) ∧ OnJ p a m k (matSub N (scalarMatrix s))

private theorem onJ_add {n : Nat} {p : Int} {a : Fin n → Nat} {m : Fin n} {k : Nat}
    {A B : Matrix n} (hA : OnJ p a m k A) (hB : OnJ p a m k B) :
    OnJ p a m k (matAdd A B) :=
  fun i j => Int.dvd_add (hA i j) (hB i j)

private theorem onJ_sub {n : Nat} {p : Int} {a : Fin n → Nat} {m : Fin n} {k : Nat}
    {A B : Matrix n} (hA : OnJ p a m k A) (hB : OnJ p a m k B) :
    OnJ p a m k (matSub A B) :=
  fun i j => Int.dvd_sub (hA i j) (hB i j)

private theorem onJ_transfer {n : Nat} {p : Int} {a : Fin n → Nat} {m : Fin n} {k : Nat}
    {A B : Matrix n} (hAB : RowCongruent p a A B) (hB : OnJ p a m k B) :
    OnJ p a m k A := by
  intro i j
  have hle : precision a m k i j ≤ a i := Nat.sub_le ..
  have h := Int.dvd_add (Int.dvd_trans (pow_le_dvd p hle) (hAB i j)) (hB i j)
  rwa [show A i j-B i j+B i j = A i j by omega] at h

private theorem onJ_step {n : Nat} {p : Int} {a : Fin n → Nat} {m : Fin n} {k : Nat}
    {A : Matrix n} (hA : OnJ p a m k A) : OnJ p a m (k+1) A := by
  intro i j
  exact Int.dvd_trans (pow_le_dvd p (by unfold precision; omega)) (hA i j)

private theorem onJ_onePlus {n : Nat} {p : Int} {a : Fin n → Nat} (hp : p ≠ 0)
    {m : Fin n} (hm : ∀ i, a i ≤ a m) {k : Nat} {A U : Matrix n}
    (hA : OnJ p a m k A) (hu : Admitted p a U) : OnJ p a m k (product A (onePlus U)) := by
  rw [onePlus_as_add,product_add_right,mul_one]
  apply onJ_add hA
  have h := (annihilator_exact_all_depths p hp a m hm (k+1) A).mpr (onJ_step hA)
  exact (annihilator_exact_all_depths p hp a m hm k _).mp (h U hu).1

private theorem onJ_right_unit {n : Nat} {p : Int} {a : Fin n → Nat} (hp : p ≠ 0)
    {m : Fin n} (hm : ∀ i, a i ≤ a m) {k d : Nat} (hd : ∀ i, a i ≤ d+1)
    {A U : Matrix n} (ha : Admitted p a A) (hu : Admitted p a U) :
    OnJ p a m k (product A (onePlus U)) ↔ OnJ p a m k A := by
  refine ⟨?_, fun h => onJ_onePlus hp hm h hu⟩
  intro h
  have hback := onJ_onePlus hp hm h (inverse_correction_allowed p a U hu d)
  rw [product_assoc] at hback
  have hinv := row_mul_right (invisible_inverse_series p a U hu d hd).2
    (invisible_mod_compatible p a A ha)
  rw [mul_one] at hinv
  exact onJ_transfer (row_symm hinv) hback

private theorem lie_admitted {n : Nat} {p : Int} {a : Fin n → Nat} {N X : Matrix n}
    (hn : Admitted p a N) (hx : Admitted p a X) : Admitted p a (commutator N X) := by
  have h := lowers_weaken (e := 1) (by decide) (lowers_mul p a 1 1 N X hn hx)
  have h' := lowers_weaken (e := 1) (by decide) (lowers_mul p a 1 1 X N hx hn)
  exact fun i j => Int.dvd_sub (h i j) (h' i j)

private theorem scalar_sub_zero {n : Nat} (A : Matrix n) :
    matSub A (scalarMatrix (0 : Int)) = A := by
  funext i j
  simp [matSub, scalarMatrix]

private theorem scalar_rebuilt {n : Nat} (A B : Matrix n) : matAdd (matSub A B) B = A := by
  funext i j
  simp only [matAdd,matSub]
  omega

private theorem onJ_bundle {n : Nat} {p : Int} {a : Fin n → Nat} {m : Fin n} {k : Nat}
    (N : Matrix n) (l : List (Matrix n))
    (h : ∀ X, X ∈ l → OnJ p a m k (commutator N X)) :
    OnJ p a m k (commutator N (bundle l)) := by
  induction l with
  | nil => intro i j; simp [bundle,commutator,product,matZero]
  | cons A l ih =>
    have he : commutator N (bundle (A::l)) =
        matAdd (commutator N A) (commutator N (bundle l)) := by
      change commutator N (matAdd A (bundle l)) = _
      funext i j
      simp only [commutator, product_add_right, product_add_left, matAdd]
      omega
    rw [he]
    exact onJ_add (h _ (by simp)) (ih (fun B hb => h B (by simp [hb])))

private theorem lift_elementary {n : Nat} {p : Int} {a : Fin n → Nat} {m : Fin n} {k : Nat}
    (N : Matrix n) (h : ∀ i j c, InvisibleCoefficient p a i j c →
      OnJ p a m k (commutator N (elementary i j c))) : Returns p a m k N := by
  intro X hx
  rw [← bundle_recover X]
  apply onJ_bundle
  intro A hA
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hA
  apply onJ_bundle
  intro B hB
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hB
  exact h i j _ (hx i j)

/-- Extract the same scalar from a maximal exponent anchor at every layer. -/
theorem returns_iff_locked_scalar {n : Nat} (p : Int) (hp : p ≠ 0)
    (a : Fin n → Nat) (m : Fin n) (hm : ∀ i, a i ≤ a m) (d : Nat)
    (N : Matrix n) (hn : Admitted p a N) :
    Returns p a m d N ↔ ScalarRemainder p a m (d+1) N := by
  constructor
  · intro h
    refine ⟨N m m,row_not_smaller_divides_p p a m m _ (Nat.le_refl _) (hn m m),?_⟩
    have cmp (j v : Fin n) (c : Int) (hc : InvisibleCoefficient p a j v c) :
        p^(precision a m d j v) ∣ c*(N j j-N v v) := by
      have he := h _ (elementary_admitted hc) j v
      simpa [commutator,product_right_elementary,product_left_elementary,Int.mul_sub,
        Int.mul_comm c (N j j)] using he
    have diag (t : Nat) : ∀ j, height a m j = t →
        p^(precision a m (d+1) j j) ∣ N j j-N m m := by
      induction t with
      | zero =>
        intro j hj
        have hEq : a j = a m := by
          have hle := hm j
          by_cases hlt : a j < a m
          · have hh := height_pos (m := m) hlt
            omega
          · omega
        have he : a j+1-a m = 1 := by omega
        have hc : InvisibleCoefficient p a j m p := by
          simpa only [InvisibleCoefficient,he,Int.pow_one] using Int.dvd_refl p
        have hc' := cmp j m p hc
        have ht := (power_factor_threshold p (N j j-N m m) hp (precision a m d j m) 1).mp
          (by simpa only [Int.pow_one, Int.mul_comm (N j j-N m m) p] using hc')
        have ph : precision a m d j m - 1 = precision a m (d+1) j j := by
          simp [precision,height_max,hj]
          omega
        rwa [ph] at ht
      | succ t ih =>
        intro j hj
        have hlt : a j < a m := by
          have hle := hm j
          by_cases hlt : a j < a m
          · exact hlt
          · have hEq : a j = a m := by omega
            have hzero := height_zero_of_eq (m := m) hEq
            omega
        obtain ⟨v,hv,hh⟩ := next_height hlt
        have hvt : height a m v = t := by omega
        have he : a j+1-a v = 0 := by omega
        have hc : InvisibleCoefficient p a j v 1 := by simp [InvisibleCoefficient,he]
        have hc' := cmp j v 1 hc
        have hprec : precision a m d j v = precision a m (d+1) j j := by
          unfold precision
          omega
        have hlink : p^(precision a m (d+1) j j) ∣ N j j-N v v := by
          simpa [hprec] using hc'
        have htail := Int.dvd_trans (pow_le_dvd p (precision_diag_mono hm (Nat.le_of_lt hv) (d+1)))
          (ih v hvt)
        have hsum := Int.dvd_add hlink htail
        rwa [show N j j-N v v+(N v v-N m m) = N j j-N m m by omega] at hsum
    intro i j
    by_cases he : i = j
    · subst j
      simpa [matSub,scalarMatrix] using diag _ i rfl
    · obtain ⟨v,hv⟩ := right_witness hm d j
      let c := p^(weight a j v)
      have hc : InvisibleCoefficient p a j v c := Int.dvd_refl _
      have ht := h _ (elementary_admitted hc) i v
      have hprod : p^(precision a m d i v) ∣ N i j * p^(weight a j v) := by
        simpa [commutator,product_right_elementary,product_left_elementary,he,c] using ht
      have hdiv := (power_factor_threshold p (N i j) hp _ _).mp hprod
      rw [hv i] at hdiv
      simpa [matSub,scalarMatrix,he] using hdiv
  · rintro ⟨s,_,h⟩ X hx
    let H := matSub N (scalarMatrix s)
    have hJ := (annihilator_exact_all_depths p hp a m hm (d+1) H).mpr h
    have he : commutator N X = matSub (product H X) (product X H) := by
      funext i j
      simp only [commutator,H,product_sub_left,product_sub_right,product_scalar_left,product_scalar_right,matSub]
      omega
    rw [he]
    exact onJ_sub ((annihilator_exact_all_depths p hp a m hm d _).mp (hJ X hx).1)
      ((annihilator_exact_all_depths p hp a m hm d _).mp (hJ X hx).2)

private theorem scalar_onJ {n : Nat} {p : Int} {a : Fin n → Nat} {m : Fin n}
    (hm : ∀ i, a i ≤ a m) (k : Nat) (s : Int) (hs : p^(a m-k) ∣ s) :
    OnJ p a m k (scalarMatrix s) := by
  intro i j
  by_cases he : i = j
  · subst j
    have hh := precision_diag_mono hm (hm i) k
    have hp : precision a m k m m = a m-k := by simp [precision,height_max]
    rw [hp] at hh
    simpa [scalarMatrix] using Int.dvd_trans (pow_le_dvd p hh) hs
  · simp [scalarMatrix,he]

private theorem maximal_diagonal_cancel {n : Nat} {p : Int} {a : Fin n → Nat}
    (hp : p ≠ 0) {m : Fin n} (hm : ∀ i, a i ≤ a m) {k : Nat}
    {D W : Matrix n} (hw : Admitted p a W)
    {s t : Int} (hu : onePlus W m m = 1+p*t)
    (hd : p^(a m-k) ∣ D m m)
    (hr : OnJ p a m k (matSub D (product (scalarMatrix s) (onePlus W)))) :
    OnJ p a m k D := by
  have he : p^(a m-k) ∣ D m m - s*(1+p*t) := by
    simpa [precision,height_max,matSub,product_scalar_left,hu] using hr m m
  have h := Int.dvd_sub hd he
  rw [show D m m - (D m m - s*(1+p*t)) = s*(1+p*t) by omega] at h
  have hs := cancel_one_add_mul p hp _ s t h
  have hr' := onJ_add hr (onJ_onePlus hp hm (scalar_onJ hm k s hs) hw)
  rwa [scalar_rebuilt] at hr'

/-- Diagonal probes force the off-diagonal return at the maximal slot to
have the same precision. The argument needs k>0 and does not divide by 2. -/
private theorem remove_scalars {n : Nat} {p : Int} {a : Fin n → Nat}
    (hp : p ≠ 0) (m : Fin n) (hm : ∀ i, a i ≤ a m) (k : Nat) (hk : 0 < k)
    (N : Matrix n)
    (h : ∀ X, Admitted p a X → ∃ s W t, Admitted p a W ∧
      onePlus W m m = 1+p*t ∧ OnJ p a m k
        (matSub (commutator N X) (product (scalarMatrix s) (onePlus W)))) :
    Returns p a m k N := by
  have hDiag (i : Fin n) : OnJ p a m k (commutator N (elementary i i p)) := by
    obtain ⟨s,W,t,hw,hu,hr⟩ := h _ (elementary_admitted (invisible_admits_diagonal_p p a i))
    apply maximal_diagonal_cancel hp hm hw hu _ hr
    rw [diagonal_test_zero]
    exact Int.dvd_zero _
  have hOff (j i : Fin n) (hne : j ≠ i) :
      p^(precision a m k j i - 1) ∣ N j i := by
    have hb := hDiag i j i
    rw [diagonal_test_reads_reverse N (Ne.symm hne) p] at hb
    exact (power_factor_threshold p (N j i) hp _ 1).mp
      (by simpa only [Int.pow_one, Int.mul_comm (N j i) p] using hb)
  have hCross (i j : Fin n) (c : Int) (hc : InvisibleCoefficient p a i j c)
      (hne : i ≠ j) (hmij : m = i ∨ m = j) : p^(a m-k) ∣ c * N j i := by
    have hi := hm i
    have hj := hm j
    have hle : a m-k ≤ weight a i j + (precision a m k j i - 1) := by
      rcases hmij with he | he
      · subst i
        unfold weight precision
        rw [height_max]
        omega
      · subst j
        by_cases hi' : a i < a m
        · have hh := height_pos (m := m) hi'
          unfold weight precision
          omega
        · have hiEq : a i = a m := by omega
          have hh := height_zero_of_eq (m := m) hiEq
          unfold weight precision
          rw [hh]
          omega
    exact dvd_ordered_product hle hc (hOff j i (Ne.symm hne))
  apply lift_elementary N
  intro i j c hc
  obtain ⟨s,W,t,hw,hu,hr⟩ := h _ (elementary_admitted hc)
  apply maximal_diagonal_cancel hp hm hw hu _ hr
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

private theorem group_return_onJ {n : Nat} {p : Int} {a : Fin n → Nat}
    (hp : p ≠ 0) {m : Fin n} (hm : ∀ i, a i ≤ a m) {d k : Nat}
    (hd : ∀ i, a i ≤ d+1) {N X : Matrix n} (hn : Admitted p a N) (hx : Admitted p a X) :
    OnJ p a m k (discrepancy N X d) ↔ OnJ p a m k (commutator N X) := by
  let C := discrepancy N X d
  let U := composeCorrection X N
  have hC : Admitted p a C := concrete_discrepancy_allowed p a N X hn hx d
  have hU : Admitted p a U := compose_correction_allowed p a X N hx hn
  have he := concrete_invisible_group_discrepancy p a N X hn hx d hd
  rw [onePlus_product] at he
  exact ⟨fun h => onJ_transfer (row_symm he) (onJ_onePlus hp hm h hU),
    fun h => (onJ_right_unit hp hm hd hC hU).mp (onJ_transfer he h)⟩

private theorem group_scalar_witness {n : Nat} {p : Int} {a : Fin n → Nat}
    (hp : p ≠ 0) {m : Fin n} (hm : ∀ i, a i ≤ a m) {d k : Nat}
    (hd : ∀ i, a i ≤ d+1) {N X : Matrix n} (hn : Admitted p a N) (hx : Admitted p a X)
    (h : ScalarRemainder p a m k (discrepancy N X d)) :
    ∃ s W t, Admitted p a W ∧ onePlus W m m = 1+p*t ∧
      OnJ p a m k (matSub (commutator N X) (product (scalarMatrix s) (onePlus W))) := by
  obtain ⟨s,_,hs⟩ := h
  let U := composeCorrection X N
  have hU : Admitted p a U := compose_correction_allowed p a X N hx hn
  have he := concrete_invisible_group_discrepancy p a N X hn hx d hd
  obtain ⟨t,ht⟩ := discrepancy_diagonal_has_unit_shape p a X N m hx hn
  rw [onePlus_product] at he ht
  refine ⟨s,U,t,hU,ht,?_⟩
  have hr := onJ_onePlus hp hm hs hU
  rw [product_sub_left] at hr
  exact onJ_transfer (row_symm (row_sub_same he (product (scalarMatrix s) (onePlus U)))) hr

private theorem lie_scalar_witness {n : Nat} {p : Int} {a : Fin n → Nat}
    {m : Fin n} {k : Nat} {N X : Matrix n} (h : ScalarRemainder p a m k (commutator N X)) :
    ∃ s W t, Admitted p a W ∧ onePlus W m m = 1+p*t ∧
      OnJ p a m k (matSub (commutator N X) (product (scalarMatrix s) (onePlus W))) := by
  obtain ⟨s,_,hs⟩ := h
  have hzero : onePlus (matZero n) = identity n := by
    rw [onePlus_as_add]
    funext r v
    simp [matAdd,matZero]
  refine ⟨s,matZero n,0,fun r v => by simp [matZero,InvisibleCoefficient],?_,?_⟩
  · rw [hzero]
    simp [identity,scalarMatrix]
  · rwa [hzero,mul_one]

/-- The joint induction: both layers have the same return gate, and the
same recoverable scalar remainder feeds the next layer. -/
theorem joint_layer_and_scalar {n : Nat} (p : Int) (hp : p ≠ 0) (a : Fin n → Nat)
    (m : Fin n) (hm : ∀ i, a i ≤ a m) (d : Nat) (hd : ∀ i, a i ≤ d+1) (k : Nat)
    (N : Matrix n) (hn : Admitted p a N) :
    (GroupLayer p a d (k+1) N ↔ Returns p a m k N) ∧
    (LieLayer p a (k+1) N ↔ Returns p a m k N) ∧
    (Returns p a m k N ↔ ScalarRemainder p a m (k+1) N) := by
  induction k generalizing N with
  | zero =>
    refine ⟨⟨?_,?_⟩, ⟨?_,?_⟩, returns_iff_locked_scalar p hp a m hm 0 N hn⟩
    · intro h X hx
      have h' : OnJ p a m 0 (discrepancy N X d) := by
        simpa [GroupLayer,LieLayer,OnJ,precision,RowZero] using h X hx
      exact (group_return_onJ hp hm hd hn hx).mp h'
    · intro h X hx
      have h' := (group_return_onJ hp hm hd hn hx).mpr (h X hx)
      simpa [GroupLayer,OnJ,precision,RowZero] using h'
    · intro h X hx
      simpa [GroupLayer,LieLayer,OnJ,precision,RowZero] using h X hx
    · intro h X hx
      simpa [LieLayer,OnJ,precision,RowZero] using h X hx
  | succ k ih =>
    have GS (Y : Matrix n) (hy : Admitted p a Y) :
        GroupLayer p a d (k+1) Y ↔ ScalarRemainder p a m (k+1) Y :=
      (ih Y hy).1.trans (ih Y hy).2.2
    have LS (Y : Matrix n) (hy : Admitted p a Y) :
        LieLayer p a (k+1) Y ↔ ScalarRemainder p a m (k+1) Y :=
      (ih Y hy).2.1.trans (ih Y hy).2.2
    refine ⟨⟨?_,?_⟩, ⟨?_,?_⟩, returns_iff_locked_scalar p hp a m hm (k+1) N hn⟩
    · intro h
      apply remove_scalars hp m hm (k+1) (by omega) N
      intro X hx
      exact group_scalar_witness hp hm hd hn hx
        ((GS _ (concrete_discrepancy_allowed p a N X hn hx d)).mp (h X hx))
    · intro h X hx
      apply (GS _ (concrete_discrepancy_allowed p a N X hn hx d)).mpr
      exact ⟨0,Int.dvd_zero _,by rw [scalar_sub_zero]; exact (group_return_onJ hp hm hd hn hx).mpr (h X hx)⟩
    · intro h
      apply remove_scalars hp m hm (k+1) (by omega) N
      intro X hx
      exact lie_scalar_witness ((LS _ (lie_admitted hn hx)).mp (h X hx))
    · intro h X hx
      apply (LS _ (lie_admitted hn hx)).mpr
      exact ⟨0,Int.dvd_zero _,by rw [scalar_sub_zero]; exact h X hx⟩

private theorem empty_layers (p : Int) (a : Fin 0 → Nat) (d k : Nat) (N : Matrix 0) :
    GroupLayer p a d k N ∧ LieLayer p a k N := by
  induction k generalizing N with
  | zero => exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ k ih => exact ⟨fun _ _ => (ih _).1, fun _ _ => (ih _).2⟩

/-- Signal Y's concrete group and Lie upper centers coincide at every depth,
for all admitted inputs and any inverse depth covering the row exponents. -/
theorem group_iff_lie_all_depths {n : Nat} (p : Int) (hp : p ≠ 0) (a : Fin n → Nat)
    (d : Nat) (hd : ∀ i, a i ≤ d+1) (k : Nat) (N : Matrix n) (hn : Admitted p a N) :
    GroupLayer p a d k N ↔ LieLayer p a k N := by
  cases k with
  | zero => rfl
  | succ k =>
    cases n with
    | zero =>
      have h := empty_layers p a d (k+1) N
      exact ⟨fun _ => h.2, fun _ => h.1⟩
    | succ n =>
      obtain ⟨m,hm⟩ := maximal_exponent_index n a
      have h := joint_layer_and_scalar p hp a m hm d hd k N hn
      exact h.1.trans h.2.1.symm

/-- The recursive tests at depths one through three retain the already
published predicates, with the same bound on the inverse-series depth. -/
theorem low_depth_binding {n : Nat} (p : Int) (hp : p ≠ 0) (a : Fin n → Nat)
    (d : Nat) (hd : ∀ i, a i ≤ d+1) (N : Matrix n) (hn : Admitted p a N) :
    (GroupLayer p a d 1 N ↔ GroupCentral p a N) ∧
    (GroupLayer p a d 2 N ↔ GroupSecond p a N d) ∧
    (GroupLayer p a d 3 N ↔ SignalY.ThirdCenterTransport.GroupThird p a N d) ∧
    (LieLayer p a 1 N ↔ LieCentral p a N) ∧
    (LieLayer p a 2 N ↔ LieSecond p a N) ∧
    (LieLayer p a 3 N ↔ SignalY.ThirdCenterTransport.LieThird p a N) := by
  have first (Y : Matrix n) (hy : Admitted p a Y) :
      GroupLayer p a d 1 Y ↔ GroupCentral p a Y :=
    (group_iff_lie_all_depths p hp a d hd 1 Y hy).trans (group_central_iff_lie p a Y).symm
  have second (Y : Matrix n) (hy : Admitted p a Y) : GroupLayer p a d 2 Y ↔ GroupSecond p a Y d := by
    constructor <;> intro h X hx
    · exact (first _ (concrete_discrepancy_allowed p a Y X hy hx d)).mp (h X hx)
    · exact (first _ (concrete_discrepancy_allowed p a Y X hy hx d)).mpr (h X hx)
  refine ⟨first N hn, second N hn, ⟨?_,?_⟩, Iff.rfl, Iff.rfl, Iff.rfl⟩
  · intro h X hx
    exact (second _ (concrete_discrepancy_allowed p a N X hn hx d)).mp (h X hx)
  · intro h X hx
    exact (second _ (concrete_discrepancy_allowed p a N X hn hx d)).mpr (h X hx)

/-- By the maximal row exponent, the whole admitted carrier is in both
center sequences. This is a bound, not a claim of minimal saturation. -/
theorem layers_saturate {n : Nat} (p : Int) (hp : p ≠ 0) (a : Fin n → Nat)
    (m : Fin n) (hm : ∀ i, a i ≤ a m) (d : Nat) (hd : ∀ i, a i ≤ d+1)
    (k : Nat) (hk : a m ≤ k+1) (N : Matrix n) (hn : Admitted p a N) :
    GroupLayer p a d (k+1) N ∧ LieLayer p a (k+1) N := by
  have h := joint_layer_and_scalar p hp a m hm d hd k N hn
  have hN : OnJ p a m (k+1) N := by
    intro i j
    have hBound := (rank_bounds (occupied a) (hm j)).2
    have hj := hm j
    have hle : precision a m (k+1) i j ≤ a i+1-a j := by
      unfold precision height
      omega
    exact Int.dvd_trans (pow_le_dvd p hle) (hn i j)
  have hr := h.2.2.mpr ⟨0,Int.dvd_zero _,by rwa [scalar_sub_zero]⟩
  exact ⟨h.1.mpr hr,h.2.1.mpr hr⟩

#print axioms returns_iff_locked_scalar
#print axioms joint_layer_and_scalar
#print axioms group_iff_lie_all_depths
#print axioms low_depth_binding
#print axioms layers_saturate
end SignalY.AllDepthCenter

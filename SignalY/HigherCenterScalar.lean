import SignalY.SecondCenterCorrespondence

namespace SignalY.HigherCenterScalar

open SignalY.SecondCenterCoefficients SignalY.SecondCenterMatrixReturns
  SignalY.SecondCenterGroupDiscrepancy SignalY.SecondCenterDecomposition
  SignalY.SecondCenterCorrespondence

abbrev K {n : Nat} (p : Int) (a : Fin n → Nat) :=
  FullAnnihilator p a (InvisibleCoefficient p a)
abbrev Admitted {n : Nat} (p : Int) (a : Fin n → Nat) :=
  Allowed (InvisibleCoefficient p a)

def J2 {n : Nat} (p : Int) (a : Fin n → Nat) (H : Matrix n) : Prop :=
  ∀ X, Admitted p a X → K p a (product H X) ∧ K p a (product X H)

/-- K keeps terminal residues only in maximal source columns. -/
def kExp {n : Nat} (a : Fin n → Nat) (M : Nat) (i j : Fin n) : Nat :=
  if a j < M then a i else a i-1

abbrev OnK {n : Nat} (p : Int) (a : Fin n → Nat) (M : Nat) (X : Matrix n) :=
  ∀ i j, p^(kExp a M i j) ∣ X i j

private theorem pow_le_dvd (p : Int) {u v : Nat} (h : u ≤ v) : p^u ∣ p^v := by
  have he : v = u+(v-u) := by omega
  exact ⟨p^(v-u), (congrArg (fun k : Nat => p^k) he).trans (Int.pow_add _ _ _)⟩

private theorem mul_factor {q c b t : Int} (h : q ∣ c*b) (ht : b ∣ t) : q ∣ c*t := by
  obtain ⟨v,rfl⟩ := ht
  rw [← Int.mul_assoc]
  exact Int.dvd_mul_of_dvd_left h

private theorem terminal {n : Nat} {p : Int} {a : Fin n → Nat} {M : Nat}
    {i j : Fin n} {b : Int} (h : p^(kExp a M i j) ∣ b) : p^(a i-1) ∣ b := by
  apply Int.dvd_trans (pow_le_dvd p _) h
  unfold kExp
  split <;> omega

private theorem full_row_into_k {n : Nat} {p : Int} {a : Fin n → Nat} {M : Nat}
    {i j : Fin n} {b : Int} (h : p^a i ∣ b) : p^(kExp a M i j) ∣ b := by
  apply Int.dvd_trans (pow_le_dvd p _) h
  unfold kExp
  split <;> omega

private theorem sum_dvd {α : Type} (xs : List α) (d : Int) (f : α → Int)
    (h : ∀ x, x ∈ xs → d ∣ f x) : d ∣ (xs.map f).sum := by
  induction xs with
  | nil => exact Int.dvd_zero _
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Int.dvd_add (h x (by simp)) (ih (fun y hy => h y (by simp [hy])))

private theorem one_admitted {n : Nat} {p : Int} {a : Fin n → Nat}
    {i j : Fin n} (h : a i < a j) : InvisibleCoefficient p a i j 1 := by
  have he : a i+1-a j = 0 := by omega
  simp [InvisibleCoefficient, he]

private theorem elementary_admitted {n : Nat} {p : Int} {a : Fin n → Nat}
    {i j : Fin n} {c : Int} (h : InvisibleCoefficient p a i j c) :
    Admitted p a (elementary i j c) := by
  intro r v
  by_cases h' : r = i ∧ v = j
  · obtain ⟨rfl,rfl⟩ := h'; simpa [elementary] using h
  · simp [elementary, InvisibleCoefficient,h']

theorem first_annihilator_exact_support {n : Nat} (p : Int) (hp : p ≠ 0)
    (a : Fin n → Nat) (ha : ∀ i, 0 < a i) (m : Fin n)
    (hm : ∀ i, a i ≤ a m) (H : Matrix n) : K p a H ↔ OnK p a (a m) H := by
  constructor
  · intro h i j
    by_cases hj : a j < a m
    · have hE := (h _ (elementary_admitted (one_admitted (p := p) hj))).1 i m
      simpa [kExp,hj,product_right_elementary] using hE
    · have hE := (h _ (elementary_admitted (invisible_admits_diagonal_p p a j))).1 i j
      have he : a i = (a i-1)+1 := by have hh := ha i; omega
      have hpH : p^a i ∣ p*H i j := by
        simpa [product_right_elementary, Int.mul_comm] using hE
      rw [he] at hpH
      simpa [kExp,hj] using (return_terminal p (H i j) hp (a i-1)).mp hpH
  · intro h
    apply (elementary_iff_full_annihilator p a _ (invisible_admits_zero p a) H).mp
    intro i j c hc
    constructor <;> intro r v
    · rw [product_right_elementary]
      by_cases hv : v = j
      · subst v
        simp only [ite_true]
        by_cases hi : a i < a m
        · exact Int.dvd_mul_of_dvd_left (by simpa [kExp,hi] using h r i)
        · have him : a i = a m := by have hmi := hm i; omega
          have hpc := row_not_smaller_divides_p p a i j c (by rw [him]; exact hm j) hc
          have hH := terminal (h r i)
          have he : a r = a r-1+1 := by have hpos := ha r; omega
          rcases hH with ⟨y,hy⟩
          rcases hpc with ⟨z,hz⟩
          refine ⟨y*z,?_⟩
          rw [he, Int.pow_succ, hy,hz]
          ac_rfl
      · simp [hv]
    · rw [product_left_elementary]
      by_cases hr : r = i
      · subst r
        simp only [ite_true]
        have hthreshold := (invisible_coefficient_threshold p c hp (a i) (a j) (ha j)).mpr hc
        exact mul_factor hthreshold (terminal (h j v))
      · simp [hr]

private theorem lift_ordered_tests {n : Nat} (p : Int) (a : Fin n → Nat) (M : Nat)
    (H : Matrix n) (h : ∀ i j c, InvisibleCoefficient p a i j c →
      OnK p a M (product H (elementary i j c)) ∧ OnK p a M (product (elementary i j c) H))
    (X : Matrix n) (hx : Admitted p a X) :
    OnK p a M (product H X) ∧ OnK p a M (product X H) := by
  constructor <;> intro r v <;> unfold product <;> apply sum_dvd
  · intro i _
    simpa [product_right_elementary] using (h i v _ (hx i v)).1 r v
  · intro j _
    simpa [product_left_elementary] using (h r j _ (hx r j)).2 r v

private theorem cmp_k {n : Nat} {p : Int} {a : Fin n → Nat} {m : Fin n}
    {C : Matrix n}
    (hC : ∀ X, Admitted p a X → OnK p a (a m) (commutator C X))
    (i j : Fin n) (c : Int) (hc : InvisibleCoefficient p a i j c) :
    p^(kExp a (a m) i j) ∣ c*(C i i-C j j) := by
  have hx := hC _ (elementary_admitted hc) i j
  simpa [commutator,product_right_elementary,product_left_elementary,Int.mul_sub,
    Int.mul_comm c (C i i)] using hx

/-- A single maximal diagonal witness works for J2 as well as for K.
Below it, the right ordered return is zero; at the maximal column it is terminal.
Then the original commutator determines the left return without merging the two. -/
theorem locked_second_center_J2 {n : Nat} (p : Int) (hp : p ≠ 0)
    (a : Fin n → Nat) (ha : ∀ i, 0 < a i) (m : Fin n)
    (hm : ∀ i, a i ≤ a m) (C : Matrix n) (hC : AnnihilatorTest p a C) :
    J2 p a (matSub C (scalarMatrix (C m m))) := by
  let H := matSub C (scalarMatrix (C m m))
  change J2 p a H
  have ktest (X : Matrix n) (hx : Admitted p a X) :=
    (first_annihilator_exact_support p hp a ha m hm _).mp (hC X hx)
  have diag (i : Fin n) : H i i = C i i-C m m := by simp [H,matSub,scalarMatrix]
  have off (i j : Fin n) (h : i ≠ j) : H i j = C i j := by simp [H,matSub,scalarMatrix,h]
  have small (j : Fin n) (hj : a j < a m) : p^(a j-1) ∣ H j j := by
    have hd := cmp_k ktest j m 1 (one_admitted hj)
    simpa [kExp,diag] using hd
  have big (j : Fin n) (hj : a j = a m) : p^(a m-2) ∣ H j j := by
    by_cases hn : 2 ≤ a m
    · have hn' : a j+1-a m = 1 := by omega
      have hpm : InvisibleCoefficient p a j m p := by
        simpa only [InvisibleCoefficient,hn',Int.pow_one] using Int.dvd_refl p
      have hcmp := cmp_k ktest j m p hpm
      have he : a j-1 = (a m-2)+1 := by omega
      apply (return_terminal p (H j j) hp _).mp
      simpa [kExp,he,diag] using hcmp
    · have he : a m-2 = 0 := by omega
      simp [he]
  have test (i j : Fin n) (c : Int) (hc : InvisibleCoefficient p a i j c) :
      OnK p a (a m) (product H (elementary i j c)) ∧
        OnK p a (a m) (product (elementary i j c) H) := by
    have hrdiag : p^(kExp a (a m) i j) ∣ c*H j j := by
      rcases Nat.lt_or_eq_of_le (hm j) with hs | hs
      · apply full_row_into_k
        exact mul_factor ((invisible_coefficient_threshold p c hp _ _ (ha j)).mpr hc) (small j hs)
      · have hB := big j hs
        by_cases hi : a i < a m
        · exact Int.dvd_mul_of_dvd_right (Int.dvd_trans (pow_le_dvd p (by simp [kExp,hs]; omega)) hB)
        · have him : a i = a m := by have hmi := hm i; omega
          have hd : p ∣ c := row_not_smaller_divides_p p a i j c (by omega) hc
          by_cases hh : 2 ≤ a m
          · have he : kExp a (a m) i j = (a m-2)+1 := by simp [kExp,hs,him]; omega
            obtain ⟨b,hb⟩ := hB
            obtain ⟨e,he'⟩ := hd
            refine ⟨b*e,?_⟩
            rw [he, Int.pow_succ,hb,he']
            ac_rfl
          · have hi0 : kExp a (a m) i j = 0 := by simp [kExp,hs,him]; omega
            simp [hi0]
    have hcomm := ktest _ (elementary_admitted hc)
    constructor <;> intro r v
    · rw [product_right_elementary]
      by_cases hv : v = j
      · subst v
        simp only [ite_true]
        by_cases hr : r = i
        · subst r
          have hcmp := cmp_k ktest i j c hc
          have he : H i i*c = c*(C i i-C j j)+c*H j j := by
            simp only [diag,Int.mul_sub]
            rw [Int.mul_comm (C i i-C m m) c,Int.mul_sub]
            omega
          rw [he]; exact Int.dvd_add hcmp hrdiag
        · rw [off _ _ hr]
          simpa [commutator,product_right_elementary,product_left_elementary,hr] using hcomm r j
      · simp [hv]
    · rw [product_left_elementary]
      by_cases hr : r = i
      · subst r
        simp only [ite_true]
        by_cases hv : v = j
        · subst v; exact hrdiag
        · rw [off _ _ (Ne.symm hv)]
          have hh := hcomm i v
          simp [commutator,product_right_elementary,product_left_elementary,hv] at hh
          exact hh
      · simp [hr]
  intro X hx
  obtain ⟨hL,hR⟩ := lift_ordered_tests p a (a m) H test X hx
  exact ⟨(first_annihilator_exact_support p hp a ha m hm _).mpr hL,
    (first_annihilator_exact_support p hp a ha m hm _).mpr hR⟩

private theorem k_sub {n : Nat} (p : Int) (a : Fin n → Nat)
    (A B : Matrix n) (hA : K p a A) (hB : K p a B) : K p a (matSub A B) := by
  intro X hx
  obtain ⟨hLa,hRa⟩ := hA X hx
  obtain ⟨hLb,hRb⟩ := hB X hx
  constructor <;> intro i j
  · rw [product_sub_left]
    exact Int.dvd_sub (hLa i j) (hLb i j)
  · rw [product_sub_right]
    exact Int.dvd_sub (hRa i j) (hRb i j)

private theorem subtract_admitted_scalar {n : Nat} (p : Int) (a : Fin n → Nat)
    (C : Matrix n) (s : Int) (hC : Admitted p a C) (hs : p ∣ s) :
    Admitted p a (matSub C (scalarMatrix s)) := by
  intro i j
  by_cases h : i = j
  · subst j
    have he : a i+1-a i = 1 := by omega
    have hc := hC i i
    simp only [InvisibleCoefficient,he,Int.pow_one] at hc
    simpa [InvisibleCoefficient,he,matSub,scalarMatrix,Int.pow_one] using Int.dvd_sub hc hs
  · simpa [matSub,scalarMatrix,h] using hC i j

/-- The next scalar reconstruction gate in §7.334:
the second Lie center is exactly S+J2 on the original residue carrier. -/
theorem lie_second_iff_scalar_J2 {n : Nat} (p : Int) (hp : p ≠ 0)
    (a : Fin n → Nat) (ha : ∀ i, 0 < a i)
    (C : Matrix n) (had : Admitted p a C) :
    LieSecond p a C ↔
      ∃ s H, (p ∣ s) ∧ Admitted p a H ∧ J2 p a H ∧ C = matAdd (scalarMatrix s) H := by
  rw [lie_second_iff_annihilator p hp a ha C had]
  constructor
  · intro hc
    cases n with
    | zero =>
      refine ⟨0,C,Int.dvd_zero _,had,?_,?_⟩
      · intro X hx; exact ⟨fun Y hy => ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩,
          fun Y hy => ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩⟩
      · funext i; exact Fin.elim0 i
    | succ n =>
      obtain ⟨m,hm⟩ := maximal_exponent_index n a
      have hs := row_not_smaller_divides_p p a m m _ (Nat.le_refl _) (had m m)
      refine ⟨C m m,matSub C (scalarMatrix (C m m)),hs,
        subtract_admitted_scalar p a C _ had hs,locked_second_center_J2 p hp a ha m hm C hc,?_⟩
      funext i j
      simp only [matAdd,matSub]
      omega
  · rintro ⟨s,H,_,_,hH,rfl⟩ X hx
    have he : commutator (matAdd (scalarMatrix s) H) X =
        matSub (product H X) (product X H) := by
      funext i j
      simp only [commutator,product_add_left,product_add_right,product_scalar_left,
        product_scalar_right,matAdd,matSub]
      omega
    rw [he]
    exact k_sub p a _ _ (hH X hx).1 (hH X hx).2

#print axioms first_annihilator_exact_support
#print axioms locked_second_center_J2
#print axioms lie_second_iff_scalar_J2

end SignalY.HigherCenterScalar

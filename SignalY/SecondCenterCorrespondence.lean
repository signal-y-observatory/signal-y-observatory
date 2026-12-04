import SignalY.SecondCenterDecomposition

namespace SignalY.SecondCenterCorrespondence
open SignalY.SecondCenterCoefficients SignalY.SecondCenterMatrixReturns
  SignalY.SecondCenterGroupDiscrepancy SignalY.SecondCenterDecomposition

private abbrev K {n : Nat} (p : Int) (a : Fin n → Nat) :=
  FullAnnihilator p a (InvisibleCoefficient p a)
private abbrev Admitted {n : Nat} (p : Int) (a : Fin n → Nat) :=
  Allowed (InvisibleCoefficient p a)

def discrepancy {n : Nat} (N X : Matrix n) (d : Nat) : Matrix n :=
  groupDiscrepancy (onePlus N) (onePlus X)
    (onePlus (inverseCorrection N d)) (onePlus (inverseCorrection X d))

def LieSecond {n : Nat} (p : Int) (a : Fin n → Nat) (N : Matrix n) : Prop :=
  ∀ X, Admitted p a X → LieCentral p a (commutator N X)

def GroupSecond {n : Nat} (p : Int) (a : Fin n → Nat) (N : Matrix n) (d : Nat) : Prop :=
  ∀ X, Admitted p a X → GroupCentral p a (discrepancy N X d)

def AnnihilatorTest {n : Nat} (p : Int) (a : Fin n → Nat) (N : Matrix n) : Prop :=
  ∀ X, Admitted p a X → K p a (commutator N X)

private theorem elementary_admitted {n : Nat} (p : Int) (a : Fin n → Nat) (i j : Fin n)
    (c : Int) (hc : InvisibleCoefficient p a i j c) : Admitted p a (elementary i j c) := by
  intro r v
  by_cases h : r = i ∧ v = j
  · obtain ⟨rfl,rfl⟩ := h
    simpa [elementary] using hc
  · simp [elementary, InvisibleCoefficient, h]

private theorem ann_congr {n : Nat} {p : Int} {a : Fin n → Nat} {A B : Matrix n}
    (he : RowCongruent p a A B) (hB : K p a B) : K p a A := by
  intro X hx
  have h1 := row_mul_left he X
  have h2 := row_mul_right he (invisible_mod_compatible p a X hx)
  obtain ⟨hL,hR⟩ := hB X hx
  constructor <;> intro r v
  · have heq : product A X r v = (product A X r v-product B X r v)+product B X r v := by omega
    rw [heq]; exact Int.dvd_add (h1 r v) (hL r v)
  · have heq : product X A r v = (product X A r v-product X B r v)+product X B r v := by omega
    rw [heq]; exact Int.dvd_add (h2 r v) (hR r v)

private theorem ann_add {n : Nat} {p : Int} {a : Fin n → Nat} {A B : Matrix n}
    (hA : K p a A) (hB : K p a B) : K p a (matAdd A B) := by
  intro X hx
  obtain ⟨ha,ha'⟩ := hA X hx
  obtain ⟨hb,hb'⟩ := hB X hx
  constructor <;> intro r v
  · rw [product_add_left]; exact Int.dvd_add (ha r v) (hb r v)
  · rw [product_add_right]; exact Int.dvd_add (ha' r v) (hb' r v)

private def bundle {n : Nat} (l : List (Matrix n)) : Matrix n :=
  l.foldr matAdd (matZero n)

private theorem bundle_coord {n : Nat} (l : List (Matrix n)) (i j : Fin n) :
    bundle l i j = (l.map (fun Y => Y i j)).sum := by
  induction l with
  | nil => rfl
  | cons _ _ ih => simp [bundle, matAdd, ← ih, bundle]

private theorem sum_pick {α : Type} [DecidableEq α] (l : List α)
    (hl : l.Nodup) (j : α) (c : Int) :
    (l.map (fun k => if k = j then c else 0)).sum = if j ∈ l then c else 0 := by
  induction l with
  | nil => simp
  | cons k l ih =>
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp hl
    by_cases hkj : k = j
    · subst k; simp [ih ht, hn]
    · simp [ih ht, hkj, Ne.symm hkj]

private theorem bundle_recover {n : Nat} (X : Matrix n) :
    bundle ((List.finRange n).map fun i =>
      bundle ((List.finRange n).map (fun j => elementary i j (X i j)))) = X := by
  have hrow (i r v : Fin n) :
      bundle ((List.finRange n).map (fun j => elementary i j (X i j))) r v =
        if i = r then X r v else 0 := by
    rw [bundle_coord, List.map_map]
    have he : (fun x => elementary i x (X i x) r v) =
        (fun x => if x = v then (if i = r then X r v else 0) else 0) := by
      funext j
      by_cases h : j = v
      · subst j; by_cases e : i = r
        · subst i; simp [elementary]
        · simp [elementary, e, Ne.symm e]
      · simp [elementary, h, Ne.symm h]
    change ((List.finRange n).map (fun x => elementary i x (X i x) r v)).sum = _
    rw [he, sum_pick _ (List.nodup_finRange n), ite_eq_left (List.mem_finRange v)]
  funext r v
  rw [bundle_coord, List.map_map]
  change ((List.finRange n).map (fun i =>
    bundle ((List.finRange n).map (fun j => elementary i j (X i j))) r v)).sum = _
  rw [show (fun i => bundle ((List.finRange n).map (fun j => elementary i j (X i j))) r v) =
      (fun i => if i = r then X r v else 0) from funext (fun i => hrow i r v)]
  rw [sum_pick _ (List.nodup_finRange n), ite_eq_left (List.mem_finRange r)]

private theorem ann_of_bundle_commutators {n : Nat} (p : Int) (a : Fin n → Nat)
    (N : Matrix n) (l : List (Matrix n))
    (h : ∀ X, X ∈ l → K p a (commutator N X)) : K p a (commutator N (bundle l)) := by
  induction l with
  | nil =>
    have hz : commutator N (bundle []) = matZero n := by
      funext i j
      simp [bundle, commutator, product, matZero]
    rw [hz]
    have h0 (xs : List (Fin n)) : (xs.map (fun _ => (0 : Int))).sum = 0 := by
      induction xs with
      | nil => rfl
      | cons _ _ ih => simp [ih]
    intro X _; constructor <;> intro i j <;> simp [product, matZero, h0]
  | cons A l ih =>
    have he : commutator N (bundle (A::l)) =
        matAdd (commutator N A) (commutator N (bundle l)) := by
      change commutator N (matAdd A (bundle l)) = _
      funext i j
      simp only [commutator, product_add_right, product_add_left, matAdd]
      omega
    rw [he]
    exact ann_add (h _ (by simp)) (ih (fun B hb => h B (by simp [hb])))

theorem annihilator_test_of_elementary {n : Nat} (p : Int) (a : Fin n → Nat)
    (N : Matrix n) (h : ∀ i j c, InvisibleCoefficient p a i j c →
      K p a (commutator N (elementary i j c))) : AnnihilatorTest p a N := by
  intro X hx
  rw [← bundle_recover X]
  apply ann_of_bundle_commutators
  intro A hA
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hA
  apply ann_of_bundle_commutators
  intro B hB
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hB
  exact h i j _ (hx i j)

/-- Every return has an admitted one-plus multiplier, an anchored scalar,
and a witnessed two-sided annihilator component. -/
private def ReturnWitnesses {n : Nat} (p : Int) (a : Fin n → Nat) (N : Matrix n) : Prop :=
  ∀ X, Admitted p a X → ∃ s H W, K p a H ∧ Admitted p a W ∧
    RowCongruent p a (commutator N X) (matAdd (product (scalarMatrix s) (onePlus W)) H)

private theorem recover_annihilator {n : Nat} {p : Int} {a : Fin n → Nat}
    (D H W : Matrix n) (s : Int) (hS : K p a (scalarMatrix s))
    (hH : K p a H) (hW : Admitted p a W)
    (he : RowCongruent p a D (matAdd (product (scalarMatrix s) (onePlus W)) H)) :
    K p a D := by
  apply ann_congr (row_trans he _) (ann_add hS hH)
  intro i j
  simp only [onePlus_as_add, product_add_right, mul_one, matAdd]
  have h := (hS W hW).1 i j
  have heq : scalarMatrix s i j+product (scalarMatrix s) W i j+H i j -
      (scalarMatrix s i j+H i j) = product (scalarMatrix s) W i j := by omega
  rw [heq]; exact h

private theorem witnesses_imply_annihilator {n : Nat} (p : Int) (hp : p ≠ 0)
    (a : Fin n → Nat) (ha : ∀ i, 0 < a i) (N : Matrix n)
    (h : ReturnWitnesses p a N) : AnnihilatorTest p a N := by
  cases n with
  | zero =>
    intro X _ Y _; constructor <;> intro i <;> exact Fin.elim0 i
  | succ n =>
    obtain ⟨m,hm⟩ := maximal_exponent_index n a
    let k := a m-1
    have he : a m = k+1 := by have hh := ha m; dsimp [k]; omega
    have hb (i : Fin (n+1)) : a i ≤ k+1 := by rw [← he]; exact hm i
    have testTerm (X H W : Matrix (n+1)) (s : Int)
        (hH : K p a H) (hW : Admitted p a W)
        (hret : p^k ∣ commutator N X m m)
        (heq : RowCongruent p a (commutator N X)
          (matAdd (product (scalarMatrix s) (onePlus W)) H)) :
        K p a (commutator N X) := by
      have hE := (elementary_iff_full_annihilator p a _ (invisible_admits_zero p a) H).mpr hH
      have hterm := annihilator_diagonal_terminal p hp a _ H m k he
        (invisible_admits_diagonal_p p a m) hE
      have hwp := row_not_smaller_divides_p p a m m _ (Nat.le_refl _) (hW m m)
      obtain ⟨t,ht⟩ := hwp
      have hq := heq m m
      simp only [matAdd, product_scalar_left, onePlus, eq_self, ite_true, ht, he] at hq
      have hs := scalar_zero_from_row_congruence p hp k s t _ _ hret hterm hq
      exact recover_annihilator _ H W s
        (terminal_scalar_in_full_annihilator p s a k hb hs) hH hW heq
    have diag (i : Fin (n+1)) : K p a (commutator N (elementary i i p)) := by
      obtain ⟨s,H,W,hH,hW,heq⟩ := h _ (elementary_admitted p a i i p
        (invisible_admits_diagonal_p p a i))
      apply testTerm _ H W s hH hW _ heq
      simp [diagonal_test_zero]
    apply annihilator_test_of_elementary
    intro i j c hc
    obtain ⟨s,H,W,hH,hW,heq⟩ := h _ (elementary_admitted p a i j c hc)
    apply testTerm _ H W s hH hW _ heq
    by_cases hij : i = j
    · subst j
      have hz : commutator N (elementary i i c) m m = 0 := diagonal_test_zero N i m c
      rw [hz]; exact Int.dvd_zero _
    · have hE := (elementary_iff_full_annihilator p a _ (invisible_admits_zero p a) _).mpr (diag i)
      have hr := diagonal_test_extracts_reverse_annihilator p a _ N i j hij hE
      have hret := offdiag_diagonal_return_killed_by_p p a _ N i j m c hc hr
      rw [he] at hret
      exact (return_terminal p _ hp k).mp hret

private theorem commutator_admitted {n : Nat} (p : Int) (a : Fin n → Nat) (N X : Matrix n)
    (hn : Admitted p a N) (hx : Admitted p a X) : Admitted p a (commutator N X) := by
  change LowersBy p a 1 (matAdd (product N X) (matNeg (product X N)))
  exact lowers_weaken (e := 1) (d := 2) (by decide)
    (lowers_add (lowers_mul p a 1 1 N X hn hx) (lowers_neg (lowers_mul p a 1 1 X N hx hn)))

theorem lie_second_iff_annihilator {n : Nat} (p : Int) (hp : p ≠ 0)
    (a : Fin n → Nat) (ha : ∀ i, 0 < a i)
    (N : Matrix n) (hn : Admitted p a N) : LieSecond p a N ↔ AnnihilatorTest p a N := by
  constructor
  · intro h
    apply witnesses_imply_annihilator p hp a ha N
    intro X hx
    have hcen := (group_central_iff_lie p a _).mpr (h X hx)
    obtain ⟨s,H,_,_,hH,he⟩ := (group_center_iff_locked_scalar p hp a ha _
      (commutator_admitted p a N X hn hx)).mp hcen
    refine ⟨s,H,matZero n,hH,invisible_admits_zero p a,?_⟩
    have hz : onePlus (matZero n) = identity n := by
      funext i j; simp [onePlus, matZero, identity, scalarMatrix]
    rw [hz,mul_one, ← he]
    exact row_refl p a _
  · intro h X hx Y hy i j
    obtain ⟨hL,hR⟩ := h X hx Y hy
    exact Int.dvd_sub (hL i j) (hR i j)

theorem group_second_implies_annihilator {n : Nat} (p : Int) (hp : p ≠ 0)
    (a : Fin n → Nat) (ha : ∀ i, 0 < a i) (N : Matrix n)
    (hn : Admitted p a N) (d : Nat) (hd : ∀ i, a i ≤ d+1) :
    GroupSecond p a N d → AnnihilatorTest p a N := by
  intro h
  apply witnesses_imply_annihilator p hp a ha N
  intro X hx
  obtain ⟨s,H,_,_,hH,_,he⟩ := central_discrepancy_equation_nine p hp a ha N X hn hx d hd (h X hx)
  refine ⟨s,H,composeCorrection X N,hH,compose_correction_allowed p a X N hx hn,?_⟩
  intro i j
  rw [← onePlus_product]
  simpa [matAdd, product_scalar_left] using he i j

/-- Work backward from the retained product ordering; do not commute away
the inverse factors. The annihilator makes the commutator correction exact modulo rows. -/
theorem discrepancy_eq_commutator_of_annihilator {n : Nat} (p : Int)
    (a : Fin n → Nat) (N X : Matrix n) (hn : Admitted p a N) (hx : Admitted p a X)
    (d : Nat) (hd : ∀ i, a i ≤ d+1) (hK : K p a (commutator N X)) :
    RowCongruent p a (discrepancy N X d) (commutator N X) := by
  let C := discrepancy N X d
  let D := commutator N X
  let g := onePlus N
  let h := onePlus X
  let gi := onePlus (inverseCorrection N d)
  let hi := onePlus (inverseCorrection X d)
  let Q := product h g
  let T := product gi hi
  have hQT : RowCongruent p a (product Q T) (identity n) := by
    change RowCongruent p a (product (product h g) (product gi hi)) (identity n)
    rw [← product_assoc (product h g) gi hi, product_assoc h g gi]
    have hg := (invisible_inverse_series p a N hn d hd).2
    have hh := (invisible_inverse_series p a X hx d hd).2
    have hstep := row_mul_left (row_mul_right hg (onePlus_mod_compatible p a X hx)) hi
    rw [mul_one] at hstep
    exact row_trans hstep hh
  have hCQ : RowCongruent p a (product C Q) D :=
    concrete_invisible_group_discrepancy p a N X hn hx d hd
  have hD : RowCongruent p a (product D Q) D := by
    have hxN := compose_correction_allowed p a X N hx hn
    have hzero := (hK (composeCorrection X N) hxN).1
    intro i j
    change p^a i ∣ product D (product h g) i j-D i j
    change p^a i ∣ product D (product (onePlus X) (onePlus N)) i j-D i j
    rw [onePlus_product, onePlus_as_add, product_add_right, mul_one]
    have he : matAdd D (product D (composeCorrection X N)) i j-D i j =
        product D (composeCorrection X N) i j := by simp only [matAdd]; omega
    rw [he]; exact hzero i j
  have hcancel := row_mul_left (row_trans hCQ (row_symm hD)) T
  rw [product_assoc C Q T, product_assoc D Q T] at hcancel
  have hCmod := invisible_mod_compatible p a C (concrete_discrepancy_allowed p a N X hn hx d)
  have hDmod := invisible_mod_compatible p a D (commutator_admitted p a N X hn hx)
  have hleft := row_mul_right hQT hCmod
  have hright := row_mul_right hQT hDmod
  rw [mul_one] at hleft hright
  exact row_trans (row_symm hleft) (row_trans hcancel hright)

/-- Both containments of the all-primes second-center theorem, on Signal Y's
concrete mixed-exponent carrier and with the original residue row identities. -/
theorem group_second_iff_annihilator {n : Nat} (p : Int) (hp : p ≠ 0)
    (a : Fin n → Nat) (ha : ∀ i, 0 < a i) (N : Matrix n)
    (hn : Admitted p a N) (d : Nat) (hd : ∀ i, a i ≤ d+1) :
    GroupSecond p a N d ↔ AnnihilatorTest p a N := by
  refine ⟨group_second_implies_annihilator p hp a ha N hn d hd, ?_⟩
  intro haK X hx
  apply (group_central_iff_lie p a _).mpr
  have hK := haK X hx
  have he := discrepancy_eq_commutator_of_annihilator p a N X hn hx d hd hK
  have hC := ann_congr he hK
  intro Y hy i j
  obtain ⟨hL,hR⟩ := hC Y hy
  exact Int.dvd_sub (hL i j) (hR i j)

theorem group_second_iff_lie_second {n : Nat} (p : Int) (hp : p ≠ 0)
    (a : Fin n → Nat) (ha : ∀ i, 0 < a i) (N : Matrix n)
    (hn : Admitted p a N) (d : Nat) (hd : ∀ i, a i ≤ d+1) :
    GroupSecond p a N d ↔ LieSecond p a N :=
  (group_second_iff_annihilator p hp a ha N hn d hd).trans
    (lie_second_iff_annihilator p hp a ha N hn).symm

#print axioms annihilator_test_of_elementary
#print axioms lie_second_iff_annihilator
#print axioms discrepancy_eq_commutator_of_annihilator
#print axioms group_second_iff_annihilator
#print axioms group_second_iff_lie_second

end SignalY.SecondCenterCorrespondence

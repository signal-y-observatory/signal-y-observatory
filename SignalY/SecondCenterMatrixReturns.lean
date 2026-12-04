import SignalY.SecondCenterCoefficients

namespace SignalY.SecondCenterMatrixReturns
open SignalY.SecondCenterCoefficients

abbrev Matrix (n : Nat) := Fin n → Fin n → Int

def elementary {n : Nat} (i j : Fin n) (c : Int) : Matrix n :=
  fun r s => if r = i ∧ s = j then c else 0

def product {n : Nat} (X Y : Matrix n) (r s : Fin n) : Int :=
  ((List.finRange n).map (fun k => X r k * Y k s)).sum

def commutator {n : Nat} (X Y : Matrix n) : Matrix n :=
  fun r s => product X Y r s - product Y X r s

private theorem sum_pick {α : Type} [DecidableEq α] (l : List α)
    (hl : l.Nodup) (j : α) (c : Int) :
    (l.map (fun k => if k = j then c else 0)).sum = if j ∈ l then c else 0 := by
  induction l with
  | nil => simp
  | cons k l ih =>
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp hl
    by_cases hkj : k = j
    · subst k
      simp [ih ht, hn]
    · simp [ih ht, hkj, Ne.symm hkj]

private theorem sum_zero_map {α : Type} (l : List α) :
    (l.map (fun _ => (0 : Int))).sum = 0 := by
  induction l with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem product_right_elementary {n : Nat} (N : Matrix n)
    (i j r s : Fin n) (c : Int) :
    product N (elementary i j c) r s = if s = j then N r i * c else 0 := by
  unfold product
  by_cases hs : s = j
  · simp only [hs, ite_true]
    have hf : (fun k => N r k * elementary i j c k j) =
        (fun k => if k = i then N r i*c else 0) := by
      funext k
      by_cases hki : k = i
      · simp [elementary, hki]
      · simp [elementary, hki]
    rw [hf, sum_pick _ (List.nodup_finRange n), ite_eq_left (List.mem_finRange i)]
  · simp [elementary, hs, sum_zero_map]

theorem product_left_elementary {n : Nat} (N : Matrix n)
    (i j r s : Fin n) (c : Int) :
    product (elementary i j c) N r s = if r = i then c * N j s else 0 := by
  unfold product
  by_cases hr : r = i
  · simp only [hr, ite_true]
    have hf : (fun k => elementary i j c i k * N k s) =
        (fun k => if k = j then c*N j s else 0) := by
      funext k
      by_cases hkj : k = j
      · simp [elementary, hkj]
      · simp [elementary, hkj]
    rw [hf, sum_pick _ (List.nodup_finRange n), ite_eq_left (List.mem_finRange j)]
  · simp [elementary, hr, sum_zero_map]

theorem diagonal_test_zero {n : Nat} (N : Matrix n) (i r : Fin n) (p : Int) :
    commutator N (elementary i i p) r r = 0 := by
  simp only [commutator, product_right_elementary, product_left_elementary]
  by_cases hr : r = i
  · simp [hr, Int.mul_comm p]
  · simp [hr]

theorem diagonal_test_reads_reverse {n : Nat} (N : Matrix n) {i j : Fin n}
    (hij : i ≠ j) (p : Int) :
    commutator N (elementary i i p) j i = p * N j i := by
  simp [commutator, product_right_elementary, product_left_elementary, Ne.symm hij,
    Int.mul_comm p]

theorem offdiag_test_ordered_returns {n : Nat} (N : Matrix n) (i j r : Fin n)
    (c : Int) :
    product N (elementary i j c) r r = (if r = j then N j i*c else 0) ∧
    product (elementary i j c) N r r = (if r = i then c*N j i else 0) := by
  constructor
  · rw [product_right_elementary]
    split <;> simp_all
  · rw [product_left_elementary]
    split <;> simp_all

/-- Exact membership of a matrix in the zero residue class, row by row. -/
def RowZero {n : Nat} (p : Int) (a : Fin n → Nat) (M : Matrix n) : Prop :=
  ∀ r s, p^a r ∣ M r s

/-- Two-sided annihilation on the specified elementary tests. Compared with full K for entrywise carriers below. -/
def ElementaryAnnihilator {n : Nat} (p : Int) (a : Fin n → Nat)
    (test : Fin n → Fin n → Int → Prop) (C : Matrix n) : Prop :=
  ∀ i j c, test i j c →
    RowZero p a (product C (elementary i j c)) ∧
    RowZero p a (product (elementary i j c) C)

def Allowed {n : Nat} (test : Fin n → Fin n → Int → Prop)
    (C : Matrix n) : Prop := ∀ i j, test i j (C i j)

def FullAnnihilator {n : Nat} (p : Int) (a : Fin n → Nat)
    (test : Fin n → Fin n → Int → Prop) (C : Matrix n) : Prop :=
  ∀ X, Allowed test X → RowZero p a (product C X) ∧ RowZero p a (product X C)

private theorem dvd_sum_map {α : Type} (l : List α) (d : Int) (f : α → Int)
    (h : ∀ x, x ∈ l → d ∣ f x) : d ∣ (l.map f).sum := by
  induction l with
  | nil => exact Int.dvd_zero _
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    apply Int.dvd_add
    · exact h x (by simp)
    · exact ih (fun z hz => h z (by simp [hz]))

/-- Exact generation: for an entrywise carrier, checking every allowed
elementary coefficient is sufficient for checking every allowed matrix.
Zero admission is only needed to make every such elementary test itself
an allowed matrix in the reverse implication. -/
theorem elementary_iff_full_annihilator {n : Nat} (p : Int) (a : Fin n → Nat)
    (test : Fin n → Fin n → Int → Prop) (hz : ∀ i j, test i j 0)
    (C : Matrix n) : ElementaryAnnihilator p a test C ↔ FullAnnihilator p a test C := by
  constructor
  · intro hc X hx
    constructor <;> intro r s <;> unfold product <;> apply dvd_sum_map
    · intro k _
      have hh := (hc k s (X k s) (hx k s)).1 r s
      simpa [product_right_elementary] using hh
    · intro k _
      have hh := (hc r k (X r k) (hx r k)).2 r s
      simpa [product_left_elementary] using hh
  · intro hc i j c hx
    apply hc (elementary i j c)
    intro r s
    by_cases h : r = i ∧ s = j
    · rcases h with ⟨hr,hs⟩
      subst r; subst s
      simpa [elementary] using hx
    · simpa [elementary, h] using hz r s

theorem annihilator_diagonal_terminal {n : Nat} (p : Int) (hp : p ≠ 0)
    (a : Fin n → Nat) (test : Fin n → Fin n → Int → Prop)
    (C : Matrix n) (m : Fin n) (k : Nat) (ha : a m = k+1)
    (ht : test m m p) (hc : ElementaryAnnihilator p a test C) :
    p^k ∣ C m m := by
  have hh := (hc m m p ht).2 m m
  exact (return_terminal p (C m m) hp k).mp (by simpa [ha, product_left_elementary] using hh)

theorem isolate_annihilating_coefficient {n : Nat} (p : Int)
    (a : Fin n → Nat) (test : Fin n → Fin n → Int → Prop)
    (C : Matrix n) (i j : Fin n) (hc : ElementaryAnnihilator p a test C) :
    ElementaryAnnihilator p a test (elementary i j (C i j)) := by
  intro u v c ht
  obtain ⟨hl,hr⟩ := hc u v c ht
  constructor <;> intro r s
  · by_cases h : s = v ∧ r = i ∧ u = j
    · rcases h with ⟨h1,h2,h3⟩
      subst s; subst r; subst u
      simpa [product_right_elementary, elementary] using hl i v
    · simp only [product_right_elementary, elementary]
      by_cases h1 : s = v <;> by_cases h2 : r = i ∧ u = j
      · exact False.elim (h ⟨h1,h2⟩)
      all_goals simp [h1, h2]
  · by_cases h : r = u ∧ v = i ∧ s = j
    · rcases h with ⟨h1,h2,h3⟩
      subst r; subst v; subst s
      simpa [product_left_elementary, elementary] using hr u j
    · simp only [product_left_elementary, elementary]
      by_cases h1 : r = u <;> by_cases h2 : v = i ∧ s = j
      · exact False.elim (h ⟨h1,h2⟩)
      all_goals simp [h1, h2]

theorem diagonal_test_extracts_reverse_annihilator {n : Nat}
    (p : Int) (a : Fin n → Nat) (test : Fin n → Fin n → Int → Prop)
    (N : Matrix n) (i j : Fin n) (hij : i ≠ j)
    (h : ElementaryAnnihilator p a test (commutator N (elementary i i p))) :
    ElementaryAnnihilator p a test (elementary j i (p*N j i)) := by
  have hc := isolate_annihilating_coefficient p a test _ j i h
  rw [diagonal_test_reads_reverse N hij p] at hc
  exact hc

/-- Paired algebraic products carry the two return witnesses, with distinct
row moduli allowed. This starts from the manuscript's reverse-coefficient
annihilator hypothesis, not from second-centrality. -/
theorem reverse_annihilator_kills_ordered_returns {n : Nat}
    (p : Int) (a : Fin n → Nat) (test : Fin n → Fin n → Int → Prop) (N : Matrix n)
    (i j : Fin n) (c : Int) (ht : test i j c)
    (hk : ElementaryAnnihilator p a test (elementary j i (p*N j i))) :
    (p^a j ∣ p*(N j i*c)) ∧ (p^a i ∣ p*(c*N j i)) := by
  obtain ⟨hl,hr⟩ := hk i j c ht
  have h1 := hl j j
  have h2 := hr i i
  simp [elementary, product_right_elementary] at h1 h2
  constructor
  · simpa [Int.mul_assoc] using h1
  · simpa [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm] using h2

theorem offdiag_diagonal_return_killed_by_p {n : Nat}
    (p : Int) (a : Fin n → Nat) (test : Fin n → Fin n → Int → Prop) (N : Matrix n)
    (i j r : Fin n) (c : Int) (ht : test i j c)
    (hk : ElementaryAnnihilator p a test (elementary j i (p*N j i))) :
    p^a r ∣ p*commutator N (elementary i j c) r r := by
  obtain ⟨h1,h2⟩ := reverse_annihilator_kills_ordered_returns p a test N i j c ht hk
  obtain ⟨hL,hR⟩ := offdiag_test_ordered_returns N i j r c
  unfold commutator
  rw [hL,hR,Int.mul_sub]
  apply Int.dvd_sub
  · by_cases h : r = j
    · subst r
      simpa using h1
    · simp [h]
  · by_cases h : r = i
    · subst r
      simpa using h2
    · simp [h]

/-- The maximal-row return supplies the missing input to scalar
elimination. The remainder's row divisibility and discrepancy identity
are kept as explicit hypotheses, not silently imported. -/
theorem offdiag_return_scalar_elimination {n : Nat}
    (p : Int) (hp : p ≠ 0) (a : Fin n → Nat)
    (test : Fin n → Fin n → Int → Prop) (N : Matrix n)
    (i j m : Fin n) (k : Nat) (ha : a m = k+1)
    (c s t h : Int) (ht : test i j c)
    (hk : ElementaryAnnihilator p a test (elementary j i (p*N j i)))
    (he : commutator N (elementary i j c) m m = s*(1+p*t)+h)
    (hh : p^k ∣ h) : p^k ∣ s := by
  apply return_test_scalar_zero p hp k s t _ h he _ hh
  simpa only [ha] using offdiag_diagonal_return_killed_by_p p a test N i j m c ht hk

/-- Compose isolation of the reverse coefficient with its return
to the maximal diagonal and scalar elimination. -/
theorem scalar_elimination_from_diagonal_test {n : Nat}
    (p : Int) (hp : p ≠ 0) (a : Fin n → Nat)
    (test : Fin n → Fin n → Int → Prop) (N : Matrix n)
    (i j m : Fin n) (hij : i ≠ j) (k : Nat) (ha : a m = k+1)
    (c s t h : Int) (ht : test i j c)
    (hdiag : ElementaryAnnihilator p a test (commutator N (elementary i i p)))
    (he : commutator N (elementary i j c) m m = s*(1+p*t)+h)
    (hh : p^k ∣ h) : p^k ∣ s :=
  offdiag_return_scalar_elimination p hp a test N i j m k ha c s t h ht
    (diagonal_test_extracts_reverse_annihilator p a test N i j hij hdiag) he hh

/-- The concrete coefficient carrier from the order-p generator test. -/
def InvisibleCoefficient {n : Nat} (p : Int) (a : Fin n → Nat)
    (i j : Fin n) (c : Int) : Prop := p^(a i+1-a j) ∣ c

theorem invisible_admits_zero {n : Nat} (p : Int) (a : Fin n → Nat) :
    ∀ i j, InvisibleCoefficient p a i j 0 := by
  intro i j
  exact Int.dvd_zero _

theorem invisible_admits_diagonal_p {n : Nat} (p : Int) (a : Fin n → Nat)
    (m : Fin n) : InvisibleCoefficient p a m m p := by
  unfold InvisibleCoefficient
  have h : a m+1-a m = 1 := by omega
  rw [h, Int.pow_one]
  exact ⟨1, by simp⟩

/-- Production of the maximal-row hypothesis from the explicit
mixed-exponent coefficients and both ordered products. The remaining
input is the discrepancy decomposition with its unit witness. -/
theorem mixed_exponent_return_scalar_elimination {n : Nat}
    (p : Int) (hp : p ≠ 0) (a : Fin n → Nat) (N H : Matrix n)
    (i j m : Fin n) (hij : i ≠ j) (k : Nat) (ha : a m = k+1)
    (c s t : Int) (ht : InvisibleCoefficient p a i j c)
    (hdiag : FullAnnihilator p a (InvisibleCoefficient p a)
      (commutator N (elementary i i p)))
    (hH : FullAnnihilator p a (InvisibleCoefficient p a) H)
    (he : commutator N (elementary i j c) m m = s*(1+p*t)+H m m) :
    p^k ∣ s := by
  have hgate C :=
    elementary_iff_full_annihilator p a (InvisibleCoefficient p a)
      (invisible_admits_zero p a) C
  have hh := annihilator_diagonal_terminal p hp a _ H m k ha
    (invisible_admits_diagonal_p p a m) ((hgate H).mpr hH)
  exact scalar_elimination_from_diagonal_test p hp a _ N i j m hij k ha
    c s t _ ht ((hgate _).mpr hdiag) he hh

private theorem dvd_pow_of_le (p : Int) (x y : Nat) (h : x ≤ y) :
    p^x ∣ p^y := by
  refine ⟨p^(y-x), ?_⟩
  have he : y = x+(y-x) := by omega
  exact (congrArg (fun n : Nat => p^n) he).trans (Int.pow_add _ _ _)

theorem row_not_smaller_divides_p {n : Nat} (p : Int)
    (a : Fin n → Nat) (i j : Fin n) (c : Int) (ha : a j ≤ a i)
    (hc : InvisibleCoefficient p a i j c) : p ∣ c := by
  have h : 1 ≤ a i+1-a j := by omega
  have h' := dvd_pow_of_le p 1 (a i+1-a j) h
  rw [Int.pow_one] at h'
  exact Int.dvd_trans h' hc

def onePlus {n : Nat} (X : Matrix n) (r s : Fin n) : Int :=
  (if r = s then 1 else 0) + X r s

private theorem sum_map_difference {α : Type} (l : List α) (f g : α → Int) :
    (l.map f).sum - (l.map g).sum = (l.map (fun k => f k-g k)).sum := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    omega

/-- The diagonal multiplier of (I+X)(I+N) is congruent to one
modulo p, even in mixed exponents. For each cross term, at least
one of the two coefficient directions is divisible by p. -/
theorem discrepancy_diagonal_has_unit_shape {n : Nat} (p : Int)
    (a : Fin n → Nat) (X N : Matrix n) (m : Fin n)
    (hX : Allowed (InvisibleCoefficient p a) X)
    (hN : Allowed (InvisibleCoefficient p a) N) :
    ∃ t : Int, product (onePlus X) (onePlus N) m m = 1+p*t := by
  let l := List.finRange n
  let f := fun k => onePlus X m k * onePlus N k m
  let g := fun k => if k = m then (1 : Int) else 0
  have hg : (l.map g).sum = 1 := by
    change ((List.finRange n).map (fun k => if k=m then (1:Int) else 0)).sum = 1
    rw [sum_pick _ (List.nodup_finRange n), ite_eq_left (List.mem_finRange m)]
  have hsum : p ∣ (l.map (fun k => f k-g k)).sum := by
    apply dvd_sum_map
    intro k _
    by_cases h : k = m
    · subst k
      obtain ⟨u,hu⟩ := row_not_smaller_divides_p p a m m (X m m) (by omega) (hX m m)
      obtain ⟨v,hv⟩ := row_not_smaller_divides_p p a m m (N m m) (by omega) (hN m m)
      refine ⟨u+v+p*u*v, ?_⟩
      simp [f,g,onePlus,hu,hv]
      grind
    · have he : f k - g k = X m k * N k m := by
        simp [f,g,onePlus,h,Ne.symm h]
      rw [he]
      rcases Nat.le_total (a k) (a m) with hle | hle
      · exact Int.dvd_mul_of_dvd_left (row_not_smaller_divides_p p a m k _ hle (hX m k))
      · rw [Int.mul_comm]
        exact Int.dvd_mul_of_dvd_left (row_not_smaller_divides_p p a k m _ hle (hN k m))
  rw [← sum_map_difference, hg] at hsum
  obtain ⟨t,ht⟩ := hsum
  exact ⟨t, by change (l.map f).sum = 1+p*t; omega⟩

theorem mixed_exponent_scalar_diagonal_test {n : Nat}
    (p : Int) (hp : p ≠ 0) (a : Fin n → Nat) (N H : Matrix n)
    (i m : Fin n) (k : Nat) (ha : a m = k+1) (s : Int)
    (hN : Allowed (InvisibleCoefficient p a) N)
    (hH : FullAnnihilator p a (InvisibleCoefficient p a) H)
    (he : commutator N (elementary i i p) m m =
      s*product (onePlus (elementary i i p)) (onePlus N) m m + H m m) :
    p^k ∣ s := by
  have hx : Allowed (InvisibleCoefficient p a) (elementary i i p) := by
    intro r v
    by_cases h : r = i ∧ v = i
    · rcases h with ⟨h1,h2⟩
      subst r; subst v
      simpa [elementary] using invisible_admits_diagonal_p p a i
    · simpa [elementary,h] using invisible_admits_zero p a r v
  obtain ⟨t,ht⟩ := discrepancy_diagonal_has_unit_shape p a _ N m hx hN
  have hH' := (elementary_iff_full_annihilator p a _ (invisible_admits_zero p a) H).mpr hH
  have hh := annihilator_diagonal_terminal p hp a _ H m k ha
    (invisible_admits_diagonal_p p a m) hH'
  rw [ht, diagonal_test_zero] at he
  exact maximal_diagonal_scalar_zero p hp k s t 0 _ he (Int.dvd_zero _) hh

theorem mixed_exponent_scalar_offdiag_test {n : Nat}
    (p : Int) (hp : p ≠ 0) (a : Fin n → Nat) (N H : Matrix n)
    (i j m : Fin n) (hij : i ≠ j) (k : Nat) (ha : a m = k+1)
    (c s : Int) (hN : Allowed (InvisibleCoefficient p a) N)
    (hc : InvisibleCoefficient p a i j c)
    (hdiag : FullAnnihilator p a (InvisibleCoefficient p a)
      (commutator N (elementary i i p)))
    (hH : FullAnnihilator p a (InvisibleCoefficient p a) H)
    (he : commutator N (elementary i j c) m m =
      s*product (onePlus (elementary i j c)) (onePlus N) m m + H m m) :
    p^k ∣ s := by
  have hx : Allowed (InvisibleCoefficient p a) (elementary i j c) := by
    intro r v
    by_cases h : r = i ∧ v = j
    · rcases h with ⟨h1,h2⟩
      subst r; subst v
      simpa [elementary] using hc
    · simpa [elementary,h] using invisible_admits_zero p a r v
  obtain ⟨t,ht⟩ := discrepancy_diagonal_has_unit_shape p a _ N m hx hN
  rw [ht] at he
  exact mixed_exponent_return_scalar_elimination p hp a N H i j m hij k ha
    c s t hc hdiag hH he

def scalarMatrix {n : Nat} (s : Int) : Matrix n :=
  fun r v => if r = v then s else 0

theorem product_scalar_left {n : Nat} (X : Matrix n) (s : Int)
    (r v : Fin n) : product (scalarMatrix s) X r v = s*X r v := by
  unfold product
  have hf : (fun j => scalarMatrix s r j * X j v) =
      (fun j => if j = r then s*X r v else 0) := by
    funext j
    by_cases h : j = r
    · simp [scalarMatrix,h]
    · simp [scalarMatrix,h,Ne.symm h]
  rw [hf, sum_pick _ (List.nodup_finRange n), ite_eq_left (List.mem_finRange r)]

theorem product_scalar_right {n : Nat} (X : Matrix n) (s : Int)
    (r v : Fin n) : product X (scalarMatrix s) r v = s*X r v := by
  unfold product
  have hf : (fun j => X r j * scalarMatrix s j v) =
      (fun j => if j = v then s*X r v else 0) := by
    funext j
    by_cases h : j = v
    · simp [scalarMatrix,h,Int.mul_comm]
    · simp [scalarMatrix,h]
  rw [hf, sum_pick _ (List.nodup_finRange n), ite_eq_left (List.mem_finRange v)]

/-- Scalar elimination now has the needed codomain: p^k | s makes
sI vanish in both products against the whole invisible matrix carrier,
provided all row exponents are at most k+1. -/
theorem terminal_scalar_in_full_annihilator {n : Nat} (p s : Int)
    (a : Fin n → Nat) (k : Nat) (hmax : ∀ r, a r ≤ k+1)
    (hs : p^k ∣ s) :
    FullAnnihilator p a (InvisibleCoefficient p a) (scalarMatrix s) := by
  intro X hx
  have hterm (r v : Fin n) : p^a r ∣ s*X r v := by
    by_cases hr : a r ≤ k
    · exact Int.dvd_mul_of_dvd_left (Int.dvd_trans (dvd_pow_of_le p _ _ hr) hs)
    · have he : a r = k+1 := by have h := hmax r; omega
      have hle : a v ≤ a r := by rw [he]; exact hmax v
      obtain ⟨u,hu⟩ := hs
      obtain ⟨b,hb⟩ := row_not_smaller_divides_p p a r v _ hle (hx r v)
      refine ⟨u*b, ?_⟩
      rw [he,Int.pow_succ,hu,hb]
      ac_rfl
  constructor <;> intro r v
  · rw [product_scalar_left]
    exact hterm r v
  · rw [product_scalar_right]
    exact hterm r v

/-- Row congruence is enough; no choice of representatives has to
make the manuscript's discrepancy equation hold as an integer equality. -/
theorem scalar_zero_from_row_congruence (p : Int) (hp : p ≠ 0)
    (k : Nat) (s t d h : Int)
    (hd : p^k ∣ d) (hh : p^k ∣ h)
    (he : p^(k+1) ∣ d-(s*(1+p*t)+h)) : p^k ∣ s := by
  have herr := Int.dvd_trans (dvd_pow_of_le p k (k+1) (by omega)) he
  have heq : s*(1+p*t) = d-h-(d-(s*(1+p*t)+h)) := by omega
  apply cancel_one_add_mul p hp k s t
  rw [heq]
  exact Int.dvd_sub (Int.dvd_sub hd hh) herr

theorem mixed_exponent_offdiag_row_congruence {n : Nat}
    (p : Int) (hp : p ≠ 0) (a : Fin n → Nat) (N H : Matrix n)
    (i j m : Fin n) (hij : i ≠ j) (k : Nat) (ha : a m = k+1)
    (c s : Int) (hN : Allowed (InvisibleCoefficient p a) N)
    (hc : InvisibleCoefficient p a i j c)
    (hdiag : FullAnnihilator p a (InvisibleCoefficient p a)
      (commutator N (elementary i i p)))
    (hH : FullAnnihilator p a (InvisibleCoefficient p a) H)
    (he : p^a m ∣ commutator N (elementary i j c) m m -
      (s*product (onePlus (elementary i j c)) (onePlus N) m m + H m m)) :
    p^k ∣ s := by
  have hx : Allowed (InvisibleCoefficient p a) (elementary i j c) := by
    intro r v
    by_cases h : r = i ∧ v = j
    · rcases h with ⟨h1,h2⟩
      subst r; subst v
      simpa [elementary] using hc
    · simpa [elementary,h] using invisible_admits_zero p a r v
  let T := InvisibleCoefficient p a
  have hz := invisible_admits_zero p a
  have hk := diagonal_test_extracts_reverse_annihilator p a T N i j hij
    ((elementary_iff_full_annihilator p a T hz _).mpr hdiag)
  have hd := offdiag_diagonal_return_killed_by_p p a T N i j m c hc hk
  have hh := annihilator_diagonal_terminal p hp a T H m k ha
    (invisible_admits_diagonal_p p a m)
    ((elementary_iff_full_annihilator p a T hz _).mpr hH)
  obtain ⟨t,ht⟩ := discrepancy_diagonal_has_unit_shape p a _ N m hx hN
  rw [ha,ht] at he
  rw [ha] at hd
  exact scalar_zero_from_row_congruence p hp k s t _ _ ((return_terminal p _ hp k).mp hd) hh he

#print axioms elementary_iff_full_annihilator
#print axioms annihilator_diagonal_terminal
#print axioms diagonal_test_zero
#print axioms diagonal_test_reads_reverse
#print axioms offdiag_test_ordered_returns
#print axioms reverse_annihilator_kills_ordered_returns
#print axioms offdiag_return_scalar_elimination
#print axioms scalar_elimination_from_diagonal_test
#print axioms mixed_exponent_return_scalar_elimination
#print axioms discrepancy_diagonal_has_unit_shape
#print axioms mixed_exponent_scalar_diagonal_test
#print axioms mixed_exponent_scalar_offdiag_test
#print axioms terminal_scalar_in_full_annihilator
#print axioms mixed_exponent_offdiag_row_congruence
end SignalY.SecondCenterMatrixReturns

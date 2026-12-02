import SignalY.AffineLockedLattice
namespace EuclideanFamilies
def aNorm (a b : Int) : Int := 2*(a*a) - 2*(a*b) + 2*(b*b)
theorem a2_even (a b : Int) : aNorm a b = 2*(a*a-a*b+b*b) := by
  unfold aNorm
  omega
theorem a2_squares (a b : Int) : aNorm a b = a*a+b*b+(a-b)*(a-b) := by
  unfold aNorm
  simp [Int.sub_mul, Int.mul_sub, Int.mul_comm b a]
  omega
def norm : List Int → Int
| [] => 0
| x::xs => x*x + norm xs
def coordSum : List Int → Int
| [] => 0
| x::xs => x + coordSum xs
theorem norm_parity (xs : List Int) : norm xs % 2 = coordSum xs % 2 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [norm, coordSum]
    have h : (x*x)%2 = x%2 := by
      rw [Int.mul_emod]
      have h0 : 0 ≤ x%2 := Int.emod_nonneg _ (by decide)
      have h1 : x%2 < 2 := Int.emod_lt_of_pos _ (by decide)
      have hh : x%2 = 0 ∨ x%2 = 1 := by omega
      rcases hh with hh | hh <;> simp [hh]
    omega
def D (xs : List Int) : Prop := coordSum xs % 2 = 0
theorem d_even (xs : List Int) (h : D xs) : norm xs % 2 = 0 := by
  rw [norm_parity]
  exact h
private theorem sq_nonneg (a : Int) : 0 ≤ a*a := by
  by_cases h : 0 ≤ a
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -a := by omega
    have hh := Int.mul_nonneg hn hn
    rw [Int.neg_mul, Int.mul_neg, Int.neg_neg] at hh
    exact hh
theorem a2_nonnegative (a b : Int) : 0 ≤ aNorm a b := by
  rw [a2_squares]
  have h1 := sq_nonneg a
  have h2 := sq_nonneg b
  have h3 := sq_nonneg (a-b)
  omega
theorem norm_nonnegative (xs : List Int) : 0 ≤ norm xs := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    have h := sq_nonneg x
    simp only [norm]
    omega
def A (xs : List Int) : Prop := coordSum xs = 0
theorem a_even (xs : List Int) (h : A xs) : norm xs % 2 = 0 := by
  rw [norm_parity]
  unfold A at h
  simp [h]
def add : List Int → List Int → List Int
| [], ys => ys
| xs, [] => xs
| x::xs, y::ys => (x+y)::add xs ys
theorem sum_add (xs ys : List Int) : coordSum (add xs ys) = coordSum xs + coordSum ys := by
  induction xs generalizing ys with
  | nil => simp [add, coordSum]
  | cons x xs ih =>
    cases ys with
    | nil => simp [add, coordSum]
    | cons y ys =>
      simp only [add, coordSum, ih]
      omega
theorem a_closed (xs ys : List Int) (hx : A xs) (hy : A ys) : A (add xs ys) := by
  unfold A at *
  rw [sum_add, hx, hy]
  decide
theorem d_closed (xs ys : List Int) (hx : D xs) (hy : D ys) : D (add xs ys) := by
  unfold D at *
  rw [sum_add]
  omega
theorem add_length (xs ys : List Int) (h : xs.length = ys.length) : (add xs ys).length = xs.length := by
  induction xs generalizing ys with
  | nil => simp [add]; simpa using h.symm
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      simp [add, ih ys h]
def Fixed (n : Nat) := {xs : List Int // xs.length = n}
def fixedAdd {n : Nat} (x y : Fixed n) : Fixed n :=
  ⟨add x.val y.val, (add_length _ _ (x.property.trans y.property.symm)).trans x.property⟩
theorem fixed_a_closed {n : Nat} (x y : Fixed n) (hx : A x.val) (hy : A y.val) : A (fixedAdd x y).val := a_closed _ _ hx hy
theorem fixed_d_closed {n : Nat} (x y : Fixed n) (hx : D x.val) (hy : D y.val) : D (fixedAdd x y).val := d_closed _ _ hx hy
def neg : List Int → List Int
| [] => []
| x::xs => (-x)::neg xs
theorem neg_length (xs : List Int) : (neg xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [neg, ih]
theorem sum_neg (xs : List Int) : coordSum (neg xs) = -coordSum xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [neg, coordSum, ih]; omega
def fixedNeg {n : Nat} (x : Fixed n) : Fixed n :=
  ⟨neg x.val, (neg_length _).trans x.property⟩
theorem fixed_a_neg {n : Nat} (x : Fixed n) (h : A x.val) : A (fixedNeg x).val := by
  change coordSum (neg x.val) = 0
  rw [sum_neg]
  unfold A at h
  omega
theorem fixed_d_neg {n : Nat} (x : Fixed n) (h : D x.val) : D (fixedNeg x).val := by
  change coordSum (neg x.val) % 2 = 0
  rw [sum_neg]
  unfold D at h
  omega
def zeros : Nat → List Int
| 0 => []
| n+1 => 0 :: zeros n
theorem zeros_length (n : Nat) : (zeros n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [zeros, ih]
theorem zeros_sum (n : Nat) : coordSum (zeros n) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [zeros, coordSum, ih]
def fixedZero (n : Nat) : Fixed n := ⟨zeros n, zeros_length n⟩
theorem fixed_zero_a (n : Nat) : A (fixedZero n).val := zeros_sum n
theorem fixed_zero_d (n : Nat) : D (fixedZero n).val := by
  change coordSum (zeros n) % 2 = 0
  rw [zeros_sum]
  decide
theorem add_neg (xs : List Int) : add xs (neg xs) = zeros xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [add, neg, zeros, ih]; omega
theorem fixed_inverse {n : Nat} (x : Fixed n) : fixedAdd x (fixedNeg x) = fixedZero n := by
  apply Subtype.ext
  change add x.val (neg x.val) = zeros n
  rw [add_neg, x.property]
theorem square_zero (x : Int) (h : x*x = 0) : x = 0 := by
  rcases Int.mul_eq_zero.mp h with h | h <;> exact h
theorem norm_zero (xs : List Int) : norm xs = 0 ↔ xs = zeros xs.length := by
  induction xs with
  | nil => simp [norm, zeros]
  | cons x xs ih =>
    constructor
    · intro h
      have h1 := sq_nonneg x
      have h2 := norm_nonnegative xs
      change x*x + norm xs = 0 at h
      have hx : x*x = 0 := by omega
      have ht : norm xs = 0 := by omega
      have he := square_zero x hx
      change x::xs = 0::zeros xs.length
      exact (congrArg (fun t => t :: xs) he).trans (congrArg (List.cons 0) (ih.mp ht))
    · intro h
      change x::xs = 0::zeros xs.length at h
      have hh := List.cons.inj h
      simp [norm, hh.1, ih.mpr hh.2]
theorem fixed_norm_zero {n : Nat} (x : Fixed n) : norm x.val = 0 ↔ x = fixedZero n := by
  constructor
  · intro h
    apply Subtype.ext
    change x.val = zeros n
    exact ((norm_zero x.val).mp h).trans (congrArg zeros x.property)
  · intro h
    apply (norm_zero x.val).mpr
    rw [x.property]
    exact congrArg Subtype.val h
theorem fixed_positive {n : Nat} (x : Fixed n) (h : x ≠ fixedZero n) : 0 < norm x.val := by
  have hn := norm_nonnegative x.val
  have hz : norm x.val ≠ 0 := fun e => h ((fixed_norm_zero x).mp e)
  omega
def dot : List Int → List Int → Int
| x::xs, y::ys => x*y + dot xs ys
| _, _ => 0
theorem dot_self (xs : List Int) : dot xs xs = norm xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [dot, norm, ih]
theorem dot_symm (xs ys : List Int) : dot xs ys = dot ys xs := by
  induction xs generalizing ys with
  | nil => cases ys <;> rfl
  | cons x xs ih =>
    cases ys with
    | nil => rfl
    | cons y ys => simp [dot, Int.mul_comm x y, ih ys]
theorem dot_add (xs ys zs : List Int) : dot (add xs ys) zs = dot xs zs + dot ys zs := by
  induction xs generalizing ys zs with
  | nil => simp [add, dot]
  | cons x xs ih =>
    cases ys with
    | nil => cases zs <;> simp [add, dot]
    | cons y ys =>
      cases zs with
      | nil => simp [dot]
      | cons z zs =>
        simp only [add, dot, Int.add_mul, ih]
        omega
def unit : Nat → Nat → List Int
| 0, _ => []
| n+1, 0 => 1 :: zeros n
| n+1, i+1 => 0 :: unit n i
theorem unit_length (n i : Nat) : (unit n i).length = n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => cases i <;> simp [unit, zeros_length, ih]
theorem unit_sum (n i : Nat) (h : i < n) : coordSum (unit n i) = 1 := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => simp [unit, coordSum, zeros_sum]
    | succ i => simp [unit, coordSum, ih i (by omega)]
theorem dot_zero_left (n : Nat) (xs : List Int) : dot (zeros n) xs = 0 := by
  induction n generalizing xs with
  | zero => cases xs <;> rfl
  | succ n ih => cases xs <;> simp [zeros, dot, ih]
theorem dot_unit (n i j : Nat) (hi : i < n) (hj : j < n) :
    dot (unit n i) (unit n j) = if i = j then 1 else 0 := by
  induction n generalizing i j with
  | zero => omega
  | succ n ih =>
    cases i <;> cases j
    · simp [unit, dot, dot_zero_left]
    · simp [unit, dot, dot_zero_left]
    · simp [unit, dot, dot_symm (unit n _) (zeros n), dot_zero_left]
    · simp only [unit, dot, Int.zero_mul, Int.zero_add, Nat.succ.injEq]
      apply ih <;> omega
def aRoot (n i j : Nat) := add (unit n i) (neg (unit n j))
def dRoot (n i j : Nat) := add (unit n i) (unit n j)
theorem aRoot_member (n i j : Nat) (hi : i < n) (hj : j < n) : A (aRoot n i j) := by
  unfold A aRoot
  rw [sum_add, sum_neg, unit_sum n i hi, unit_sum n j hj]
  decide
theorem dRoot_member (n i j : Nat) (hi : i < n) (hj : j < n) : D (dRoot n i j) := by
  unfold D dRoot
  rw [sum_add, unit_sum n i hi, unit_sum n j hj]
  decide
theorem aRoot_length (n i j : Nat) : (aRoot n i j).length = n := by
  unfold aRoot
  have h : (unit n i).length = (neg (unit n j)).length := by rw [neg_length, unit_length, unit_length]
  exact (add_length _ _ h).trans (unit_length n i)
theorem dRoot_length (n i j : Nat) : (dRoot n i j).length = n := by
  unfold dRoot
  have h : (unit n i).length = (unit n j).length := by rw [unit_length, unit_length]
  exact (add_length _ _ h).trans (unit_length n i)
theorem dot_neg (xs ys : List Int) : dot (neg xs) ys = -dot xs ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> rfl
  | cons x xs ih =>
    cases ys with
    | nil => rfl
    | cons y ys =>
      simp only [neg, dot, Int.neg_mul, ih]
      omega
theorem dot_add_right (xs ys zs : List Int) : dot xs (add ys zs) = dot xs ys + dot xs zs := by
  rw [dot_symm xs (add ys zs), dot_add, dot_symm ys xs, dot_symm zs xs]
theorem dot_neg_right (xs ys : List Int) : dot xs (neg ys) = -dot xs ys := by
  rw [dot_symm xs (neg ys), dot_neg, dot_symm ys xs]
theorem aRoot_gram (n i j k l : Nat) (hi : i < n) (hj : j < n) (hk : k < n) (hl : l < n) :
    dot (aRoot n i j) (aRoot n k l) =
    (if i = k then 1 else 0) - (if i = l then 1 else 0) -
    (if j = k then 1 else 0) + (if j = l then 1 else 0) := by
  unfold aRoot
  rw [dot_add, dot_add_right, dot_neg, dot_neg_right, dot_add_right, dot_neg_right]
  rw [dot_unit n i k hi hk, dot_unit n i l hi hl, dot_unit n j k hj hk, dot_unit n j l hj hl]
  omega
theorem dRoot_gram (n i j k l : Nat) (hi : i < n) (hj : j < n) (hk : k < n) (hl : l < n) :
    dot (dRoot n i j) (dRoot n k l) =
    (if i = k then 1 else 0) + (if i = l then 1 else 0) +
    (if j = k then 1 else 0) + (if j = l then 1 else 0) := by
  unfold dRoot
  rw [dot_add, dot_add_right, dot_add_right]
  rw [dot_unit n i k hi hk, dot_unit n i l hi hl, dot_unit n j k hj hk, dot_unit n j l hj hl]
  omega
theorem adRoot_gram (n i j k l : Nat) (hi : i < n) (hj : j < n) (hk : k < n) (hl : l < n) :
    dot (aRoot n i j) (dRoot n k l) =
    (if i = k then 1 else 0) + (if i = l then 1 else 0) -
    (if j = k then 1 else 0) - (if j = l then 1 else 0) := by
  unfold aRoot dRoot
  rw [dot_add, dot_add_right, dot_neg, dot_add_right]
  rw [dot_unit n i k hi hk, dot_unit n i l hi hl, dot_unit n j k hj hk, dot_unit n j l hj hl]
  omega
theorem aRoot_norm (n i j : Nat) (hi : i < n) (hj : j < n) (hne : i ≠ j) :
    norm (aRoot n i j) = 2 := by
  rw [← dot_self, aRoot_gram n i j i j hi hj hi hj]
  simp [hne, Ne.symm hne]
theorem dRoot_norm (n i j : Nat) (hi : i < n) (hj : j < n) (hne : i ≠ j) :
    norm (dRoot n i j) = 2 := by
  rw [← dot_self, dRoot_gram n i j i j hi hj hi hj]
  simp [hne, Ne.symm hne]
-- Doubled coordinates: E8 = D8 union (D8 + (1/2,...,1/2)).
def parityAll (xs : List Int) (r : Int) : Prop := ∀ x ∈ xs, x % 2 = r
def E8 (xs : List Int) : Prop :=
  xs.length = 8 ∧ (parityAll xs 0 ∨ parityAll xs 1) ∧ coordSum xs % 4 = 0
theorem parity_add (xs ys : List Int) (r s : Int) (h : xs.length = ys.length)
    (hx : parityAll xs r) (hy : parityAll ys s) :
    parityAll (add xs ys) ((r+s)%2) := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => intro x hx; simp [add] at hx
    | cons y ys => simp at h
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      have hl : xs.length = ys.length := by simpa using h
      have hx0 := hx x (by simp)
      have hy0 := hy y (by simp)
      have hxt : parityAll xs r := fun z hz => hx z (by simp [hz])
      have hyt : parityAll ys s := fun z hz => hy z (by simp [hz])
      have ht := ih ys hl hxt hyt
      intro z hz
      simp only [add, List.mem_cons] at hz
      rcases hz with e | hz
      · subst z
        rw [Int.add_emod, hx0, hy0]
      · exact ht z hz
theorem e8_closed (xs ys : List Int) (hx : E8 xs) (hy : E8 ys) : E8 (add xs ys) := by
  obtain ⟨hlx,hpx,hsx⟩ := hx
  obtain ⟨hly,hpy,hsy⟩ := hy
  have hl := hlx.trans hly.symm
  refine ⟨(add_length xs ys hl).trans hlx, ?_, ?_⟩
  · rcases hpx with hx | hx <;> rcases hpy with hy | hy
    · left; exact parity_add xs ys 0 0 hl hx hy
    · right; exact parity_add xs ys 0 1 hl hx hy
    · right; exact parity_add xs ys 1 0 hl hx hy
    · left; exact parity_add xs ys 1 1 hl hx hy
  · rw [sum_add]
    omega
theorem parity_neg (xs : List Int) (r : Int) (hr : r = 0 ∨ r = 1)
    (h : parityAll xs r) : parityAll (neg xs) r := by
  induction xs with
  | nil => intro x hx; simp [neg] at hx
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht : parityAll xs r := fun z hz => h z (by simp [hz])
    intro z hz
    simp only [neg, List.mem_cons] at hz
    rcases hz with e | hz
    · subst z
      rcases hr with e | e <;> omega
    · exact ih ht z hz
theorem e8_neg (xs : List Int) (h : E8 xs) : E8 (neg xs) := by
  obtain ⟨hl,hp,hs⟩ := h
  refine ⟨(neg_length xs).trans hl, ?_, ?_⟩
  · rcases hp with h | h
    · exact Or.inl (parity_neg xs 0 (Or.inl rfl) h)
    · exact Or.inr (parity_neg xs 1 (Or.inr rfl) h)
  · rw [sum_neg]
    omega
theorem e8_zero : E8 [0,0,0,0,0,0,0,0] := by
  refine ⟨rfl, Or.inl ?_, by decide⟩
  intro x hx
  simp at hx
  subst x
  decide
theorem e8_half_root : E8 [1,1,1,1,1,1,1,1] := by
  refine ⟨rfl, Or.inr ?_, by decide⟩
  intro x hx
  simp at hx
  subst x
  decide
theorem e8_half_root_norm : norm [1,1,1,1,1,1,1,1] = 8 := by decide
theorem square_even_mod8 (x : Int) (h : x % 2 = 0) : x*x % 8 = 2*x % 8 := by
  rw [Int.mul_emod]
  have hb : 0 ≤ x % 8 := Int.emod_nonneg _ (by decide)
  have ht : x % 8 < 8 := Int.emod_lt_of_pos _ (by decide)
  have hp : x % 8 = 0 ∨ x % 8 = 2 ∨ x % 8 = 4 ∨ x % 8 = 6 := by omega
  rw [Int.mul_emod 2 x]
  rcases hp with e | e | e | e <;> simp [e]
theorem square_odd_mod8 (x : Int) (h : x % 2 = 1) : x*x % 8 = 1 := by
  rw [Int.mul_emod]
  have hb : 0 ≤ x % 8 := Int.emod_nonneg _ (by decide)
  have ht : x % 8 < 8 := Int.emod_lt_of_pos _ (by decide)
  have hp : x % 8 = 1 ∨ x % 8 = 3 ∨ x % 8 = 5 ∨ x % 8 = 7 := by omega
  rcases hp with e | e | e | e <;> simp [e]
theorem norm_even_coordinates (xs : List Int) (h : parityAll xs 0) :
    norm xs % 8 = (2*coordSum xs)%8 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx := square_even_mod8 x (h x (by simp))
    have ht := ih (fun z hz => h z (by simp [hz]))
    simp only [norm, coordSum]
    omega
theorem norm_odd_coordinates (xs : List Int) (h : parityAll xs 1) :
    norm xs % 8 = (Int.ofNat xs.length)%8 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx := square_odd_mod8 x (h x (by simp))
    have ht := ih (fun z hz => h z (by simp [hz]))
    change (x*x + norm xs)%8 = (Int.ofNat xs.length + 1)%8
    omega
theorem e8_even (xs : List Int) (h : E8 xs) : norm xs % 8 = 0 := by
  obtain ⟨hl,hp,hs⟩ := h
  rcases hp with hp | hp
  · rw [norm_even_coordinates xs hp]; omega
  · rw [norm_odd_coordinates xs hp, hl]; decide
theorem norm_add (xs ys : List Int) : norm (add xs ys) = norm xs + norm ys + 2*dot xs ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [add, norm, dot]
  | cons x xs ih =>
    cases ys with
    | nil => simp [add, norm, dot]
    | cons y ys =>
      simp only [add, norm, dot, ih, Int.add_mul, Int.mul_add, Int.mul_comm y x]
      omega
theorem e8_integral (xs ys : List Int) (hx : E8 xs) (hy : E8 ys) : dot xs ys % 4 = 0 := by
  have h1 := e8_even xs hx
  have h2 := e8_even ys hy
  have h3 := e8_even (add xs ys) (e8_closed xs ys hx hy)
  rw [norm_add] at h3
  omega
-- E7 is the orthogonal complement of a root in E8.
-- E6 is the orthogonal complement of an A2 root subsystem.
def exceptionalR1 : List Int := [2,-2,0,0,0,0,0,0]
def exceptionalR2 : List Int := [0,2,-2,0,0,0,0,0]
def E7 (xs : List Int) : Prop := E8 xs ∧ dot xs exceptionalR1 = 0
def E6 (xs : List Int) : Prop := E7 xs ∧ dot xs exceptionalR2 = 0
theorem exceptionalR1_member : E8 exceptionalR1 := by
  refine ⟨rfl, Or.inl ?_, by decide⟩
  intro x hx
  simp [exceptionalR1] at hx
  rcases hx with h | h | h <;> subst x <;> decide
theorem exceptionalR2_member : E8 exceptionalR2 := by
  refine ⟨rfl, Or.inl ?_, by decide⟩
  intro x hx
  simp [exceptionalR2] at hx
  rcases hx with h | h | h | h <;> subst x <;> decide
theorem exceptionalA2_gram :
    dot exceptionalR1 exceptionalR1 = 8 ∧
    dot exceptionalR2 exceptionalR2 = 8 ∧
    dot exceptionalR1 exceptionalR2 = -4 := by decide
theorem e7_into_e8 (xs : List Int) (h : E7 xs) : E8 xs := h.1
theorem e6_into_e7 (xs : List Int) (h : E6 xs) : E7 xs := h.1
theorem e7_closed (xs ys : List Int) (hx : E7 xs) (hy : E7 ys) : E7 (add xs ys) := by
  refine ⟨e8_closed xs ys hx.1 hy.1, ?_⟩
  rw [dot_add, hx.2, hy.2]
  decide
theorem e6_closed (xs ys : List Int) (hx : E6 xs) (hy : E6 ys) : E6 (add xs ys) := by
  refine ⟨e7_closed xs ys hx.1 hy.1, ?_⟩
  rw [dot_add, hx.2, hy.2]
  decide
theorem e7_neg (xs : List Int) (h : E7 xs) : E7 (neg xs) := by
  refine ⟨e8_neg xs h.1, ?_⟩
  rw [dot_neg, h.2]
  decide
theorem e6_neg (xs : List Int) (h : E6 xs) : E6 (neg xs) := by
  refine ⟨e7_neg xs h.1, ?_⟩
  rw [dot_neg, h.2]
  decide
theorem e7_zero : E7 [0,0,0,0,0,0,0,0] := ⟨e8_zero, by decide⟩
theorem e6_zero : E6 [0,0,0,0,0,0,0,0] := ⟨e7_zero, by decide⟩
theorem e7_even (xs : List Int) (h : E7 xs) : norm xs % 8 = 0 := e8_even xs h.1
theorem e6_even (xs : List Int) (h : E6 xs) : norm xs % 8 = 0 := e7_even xs h.1
theorem e7_integral (xs ys : List Int) (hx : E7 xs) (hy : E7 ys) : dot xs ys % 4 = 0 :=
  e8_integral xs ys hx.1 hy.1
theorem e6_integral (xs ys : List Int) (hx : E6 xs) (hy : E6 ys) : dot xs ys % 4 = 0 :=
  e7_integral xs ys hx.1 hy.1
def gram (bs : List (List Int)) : List (List Int) := bs.map (fun x => bs.map (fun y => dot x y / 4))
def minorCol (j : Nat) (m : List (List Int)) := m.map (fun r => r.take j ++ r.drop (j+1))
def determinant : Nat → List (List Int) → Int
| 0, _ => 1
| n+1, m => ((m.headD []).zipIdx).foldl (fun s (a,j) => s + (if a = 0 then 0 else (if j%2=0 then a else -a) * determinant n (minorCol j m.tail))) 0
def basisE6 : List (List Int) := [[0,0,0,-2,2,0,0,0],[0,0,0,2,2,0,0,0],[0,0,0,0,-2,2,0,0],[0,0,0,0,0,-2,2,0],[1,1,1,-1,-1,-1,-1,1],[-1,-1,-1,1,-1,-1,-1,1]]
theorem basisE6_members : ∀ x ∈ basisE6, E6 x ∧ norm x = 8 := by
  intro x hx
  simp [basisE6] at hx
  rcases hx with h | h | h | h | h | h <;> subst x <;> (refine ⟨?_, by decide⟩; repeat' first | apply And.intro | decide | (first | left; intro t ht; simp at ht; omega | right; intro t ht; simp at ht; omega))
theorem gramE6 : gram basisE6 = [[2,0,-1,0,0,-1],[0,2,-1,0,-1,0],[-1,-1,2,-1,0,0],[0,0,-1,2,0,0],[0,-1,0,0,2,0],[-1,0,0,0,0,2]] := by decide
def basisE7 : List (List Int) := [[2,2,0,0,0,0,0,0],[0,0,-2,2,0,0,0,0],[0,0,2,2,0,0,0,0],[0,0,0,-2,2,0,0,0],[0,0,0,0,-2,2,0,0],[0,0,0,0,0,-2,2,0],[-1,-1,1,-1,-1,-1,-1,1]]
theorem basisE7_members : ∀ x ∈ basisE7, E7 x ∧ norm x = 8 := by
  intro x hx
  simp [basisE7] at hx
  rcases hx with h | h | h | h | h | h | h <;> subst x <;> (refine ⟨?_, by decide⟩; repeat' first | apply And.intro | decide | (first | left; intro t ht; simp at ht; omega | right; intro t ht; simp at ht; omega))
theorem gramE7 : gram basisE7 = [[2,0,0,0,0,0,-1],[0,2,0,-1,0,0,-1],[0,0,2,-1,0,0,0],[0,-1,-1,2,-1,0,0],[0,0,0,-1,2,-1,0],[0,0,0,0,-1,2,0],[-1,-1,0,0,0,0,2]] := by decide
def basisE8 : List (List Int) := [[-2,2,0,0,0,0,0,0],[2,2,0,0,0,0,0,0],[0,-2,2,0,0,0,0,0],[0,0,-2,2,0,0,0,0],[0,0,0,-2,2,0,0,0],[0,0,0,0,-2,2,0,0],[0,0,0,0,0,-2,2,0],[1,-1,-1,-1,-1,-1,-1,1]]
theorem basisE8_members : ∀ x ∈ basisE8, E8 x ∧ norm x = 8 := by
  intro x hx
  simp [basisE8] at hx
  rcases hx with h | h | h | h | h | h | h | h <;> subst x <;> (refine ⟨?_, by decide⟩; repeat' first | apply And.intro | decide | (first | left; intro t ht; simp at ht; omega | right; intro t ht; simp at ht; omega))
theorem gramE8 : gram basisE8 = [[2,0,-1,0,0,0,0,-1],[0,2,-1,0,0,0,0,0],[-1,-1,2,-1,0,0,0,0],[0,0,-1,2,-1,0,0,0],[0,0,0,-1,2,-1,0,0],[0,0,0,0,-1,2,-1,0],[0,0,0,0,0,-1,2,0],[-1,0,0,0,0,0,0,2]] := by decide

def coeffE8 (x0 x1 x2 x3 x4 x5 x6 x7 : Int) : List Int := [((-1)*x0 + (1)*x1 + (1)*x2 + (1)*x3 + (1)*x4 + (1)*x5 + (1)*x6 + (7)*x7)/4,((1)*x0 + (1)*x1 + (1)*x2 + (1)*x3 + (1)*x4 + (1)*x5 + (1)*x6 + (5)*x7)/4,((2)*x2 + (2)*x3 + (2)*x4 + (2)*x5 + (2)*x6 + (10)*x7)/4,((2)*x3 + (2)*x4 + (2)*x5 + (2)*x6 + (8)*x7)/4,((2)*x4 + (2)*x5 + (2)*x6 + (6)*x7)/4,((2)*x5 + (2)*x6 + (4)*x7)/4,((2)*x6 + (2)*x7)/4,((4)*x7)/4]
def synthE8 (c0 c1 c2 c3 c4 c5 c6 c7 : Int) : List Int := [(-2)*c0 + (2)*c1 + (1)*c7,(2)*c0 + (2)*c1 + (-2)*c2 + (-1)*c7,(2)*c2 + (-2)*c3 + (-1)*c7,(2)*c3 + (-2)*c4 + (-1)*c7,(2)*c4 + (-2)*c5 + (-1)*c7,(2)*c5 + (-2)*c6 + (-1)*c7,(2)*c6 + (-1)*c7,(1)*c7]
theorem recoverE8 (c0 c1 c2 c3 c4 c5 c6 c7 : Int) :
    coeffE8 ((-2)*c0 + (2)*c1 + (1)*c7) ((2)*c0 + (2)*c1 + (-2)*c2 + (-1)*c7) ((2)*c2 + (-2)*c3 + (-1)*c7) ((2)*c3 + (-2)*c4 + (-1)*c7) ((2)*c4 + (-2)*c5 + (-1)*c7) ((2)*c5 + (-2)*c6 + (-1)*c7) ((2)*c6 + (-1)*c7) ((1)*c7) = [c0,c1,c2,c3,c4,c5,c6,c7] := by
  unfold coeffE8
  simp only [List.cons.injEq]
  repeat' apply And.intro
  all_goals first | exact True.intro | rfl | omega
set_option maxHeartbeats 2000000 in
theorem spanE8 (x0 x1 x2 x3 x4 x5 x6 x7 : Int) (h : E8 [x0,x1,x2,x3,x4,x5,x6,x7]) :
    synthE8 (((-1)*x0 + (1)*x1 + (1)*x2 + (1)*x3 + (1)*x4 + (1)*x5 + (1)*x6 + (7)*x7)/4) (((1)*x0 + (1)*x1 + (1)*x2 + (1)*x3 + (1)*x4 + (1)*x5 + (1)*x6 + (5)*x7)/4) (((2)*x2 + (2)*x3 + (2)*x4 + (2)*x5 + (2)*x6 + (10)*x7)/4) (((2)*x3 + (2)*x4 + (2)*x5 + (2)*x6 + (8)*x7)/4) (((2)*x4 + (2)*x5 + (2)*x6 + (6)*x7)/4) (((2)*x5 + (2)*x6 + (4)*x7)/4) (((2)*x6 + (2)*x7)/4) (((4)*x7)/4) = [x0,x1,x2,x3,x4,x5,x6,x7] := by
  obtain ⟨_,hp,hs⟩ := h
  simp [coordSum] at hs
  rcases hp with hp | hp
  all_goals
    have px0 := hp x0 (by simp)
    have px1 := hp x1 (by simp)
    have px2 := hp x2 (by simp)
    have px3 := hp x3 (by simp)
    have px4 := hp x4 (by simp)
    have px5 := hp x5 (by simp)
    have px6 := hp x6 (by simp)
    have px7 := hp x7 (by simp)
    unfold synthE8
    simp only [List.cons.injEq]
    repeat' apply And.intro
    all_goals first | exact True.intro | rfl | omega
#print axioms recoverE8
#print axioms spanE8

end EuclideanFamilies
open SignalY.Recovery SignalY.AffineLockedLattice SignalY.ThreeLatticeSequence
namespace SignalY.AffineEuclideanRecovery
theorem recover_integer (a b : Int) (h : encode (SignalY.FastWidth.width (signedCode a)) (SignalY.ExtendedCarrier.carrier (SignalY.FastWidth.width (signedCode a)) (signedCode a)) = signedCode b) : a = b := by
  apply signedCode_injective
  rw [signed_carrier_recovery] at h
  exact h
#print axioms recover_integer
def coefficientRoot (cs : List Int) : Tracework.Rel Nat Int := fun i z => cs[i]? = some z
theorem locked_coefficient {n k : Nat} (cs : List Int) (s : LockedState Nat Int (coefficientRoot cs) (k+n)) (i : Nat) (a b : Int) (h : (advance s).relation i a) (hc : encode (SignalY.FastWidth.width (signedCode a)) (SignalY.ExtendedCarrier.carrier (SignalY.FastWidth.width (signedCode a)) (signedCode a)) = signedCode b) : cs[i]? = some b := by
  have e := recover_integer a b hc
  rw [advance_locked s] at h
  subst b
  exact h
#print axioms locked_coefficient
end SignalY.AffineEuclideanRecovery
namespace SignalY.AffineEuclideanRecovery
open EuclideanFamilies
theorem lockedE8 {n k : Nat} (x0 x1 x2 x3 x4 x5 x6 x7 : Int) (s : LockedState Nat Int (coefficientRoot (coeffE8 x0 x1 x2 x3 x4 x5 x6 x7)) (k+n)) (i : Nat) (a b : Int) (h : (advance s).relation i a) (hc : encode (SignalY.FastWidth.width (signedCode a)) (SignalY.ExtendedCarrier.carrier (SignalY.FastWidth.width (signedCode a)) (signedCode a)) = signedCode b) : (coeffE8 x0 x1 x2 x3 x4 x5 x6 x7)[i]? = some b := locked_coefficient _ s i a b h hc
#print axioms lockedE8
end SignalY.AffineEuclideanRecovery
namespace EuclideanFamilies
 def weightedBasis (cs : List Int) (bs : List (List Int)) : List Int := (cs.zip bs).foldl (fun acc cb => add acc (cb.2.map (fun x => cb.1*x))) [0,0,0,0,0,0,0,0]
 theorem synthE8_basis (c0 c1 c2 c3 c4 c5 c6 c7 : Int) : weightedBasis [c0,c1,c2,c3,c4,c5,c6,c7] basisE8 = synthE8 c0 c1 c2 c3 c4 c5 c6 c7 := by
  simp [weightedBasis, basisE8, synthE8, add] <;> omega
#print axioms synthE8_basis
end EuclideanFamilies
namespace EuclideanFamilies
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem detE6 : determinant 6 (gram basisE6) = 3 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem detE7 : determinant 7 (gram basisE7) = 2 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem detE8 : determinant 8 (gram basisE8) = 1 := by decide
#print axioms detE6
#print axioms detE7
#print axioms detE8
end EuclideanFamilies
namespace SignalY.AffineEuclideanRecovery
open EuclideanFamilies
 theorem e7_constraint (x0 x1 x2 x3 x4 x5 x6 x7 : Int) (h : E7 [x0,x1,x2,x3,x4,x5,x6,x7]) : x0 = x1 := by
  have hh := h.2
  simp [exceptionalR1, dot] at hh
  omega
 theorem e6_constraint (x0 x1 x2 x3 x4 x5 x6 x7 : Int) (h : E6 [x0,x1,x2,x3,x4,x5,x6,x7]) : x0 = x1 /\ x1 = x2 := by
  refine And.intro (e7_constraint _ _ _ _ _ _ _ _ h.1) ?_
  have hh := h.2
  simp [exceptionalR2, dot] at hh
  omega
#print axioms e7_constraint
#print axioms e6_constraint
end SignalY.AffineEuclideanRecovery

open EuclideanFamilies
namespace SignalY.AffineEuclideanRecovery
def coeffE7 (x0 x1 x2 x3 x4 x5 x6 x7 : Int) : List Int := [((2)*x0 + (0)*x2 + (0)*x3 + (0)*x4 + (0)*x5 + (0)*x6 + (2)*x7)/4,((0)*x0 + (-1)*x2 + (1)*x3 + (1)*x4 + (1)*x5 + (1)*x6 + (5)*x7)/4,((0)*x0 + (1)*x2 + (1)*x3 + (1)*x4 + (1)*x5 + (1)*x6 + (3)*x7)/4,((0)*x0 + (0)*x2 + (0)*x3 + (2)*x4 + (2)*x5 + (2)*x6 + (6)*x7)/4,((0)*x0 + (0)*x2 + (0)*x3 + (0)*x4 + (2)*x5 + (2)*x6 + (4)*x7)/4,((0)*x0 + (0)*x2 + (0)*x3 + (0)*x4 + (0)*x5 + (2)*x6 + (2)*x7)/4,((0)*x0 + (0)*x2 + (0)*x3 + (0)*x4 + (0)*x5 + (0)*x6 + (4)*x7)/4]
def synthE7 (c0 c1 c2 c3 c4 c5 c6 : Int) : List Int := [(2)*c0 + (0)*c1 + (0)*c2 + (0)*c3 + (0)*c4 + (0)*c5 + (-1)*c6,(2)*c0 + (0)*c1 + (0)*c2 + (0)*c3 + (0)*c4 + (0)*c5 + (-1)*c6,(0)*c0 + (-2)*c1 + (2)*c2 + (0)*c3 + (0)*c4 + (0)*c5 + (1)*c6,(0)*c0 + (2)*c1 + (2)*c2 + (-2)*c3 + (0)*c4 + (0)*c5 + (-1)*c6,(0)*c0 + (0)*c1 + (0)*c2 + (2)*c3 + (-2)*c4 + (0)*c5 + (-1)*c6,(0)*c0 + (0)*c1 + (0)*c2 + (0)*c3 + (2)*c4 + (-2)*c5 + (-1)*c6,(0)*c0 + (0)*c1 + (0)*c2 + (0)*c3 + (0)*c4 + (2)*c5 + (-1)*c6,(0)*c0 + (0)*c1 + (0)*c2 + (0)*c3 + (0)*c4 + (0)*c5 + (1)*c6]
theorem recoverE7 (c0 c1 c2 c3 c4 c5 c6 : Int) : coeffE7 ((2)*c0 + (0)*c1 + (0)*c2 + (0)*c3 + (0)*c4 + (0)*c5 + (-1)*c6) ((2)*c0 + (0)*c1 + (0)*c2 + (0)*c3 + (0)*c4 + (0)*c5 + (-1)*c6) ((0)*c0 + (-2)*c1 + (2)*c2 + (0)*c3 + (0)*c4 + (0)*c5 + (1)*c6) ((0)*c0 + (2)*c1 + (2)*c2 + (-2)*c3 + (0)*c4 + (0)*c5 + (-1)*c6) ((0)*c0 + (0)*c1 + (0)*c2 + (2)*c3 + (-2)*c4 + (0)*c5 + (-1)*c6) ((0)*c0 + (0)*c1 + (0)*c2 + (0)*c3 + (2)*c4 + (-2)*c5 + (-1)*c6) ((0)*c0 + (0)*c1 + (0)*c2 + (0)*c3 + (0)*c4 + (2)*c5 + (-1)*c6) ((0)*c0 + (0)*c1 + (0)*c2 + (0)*c3 + (0)*c4 + (0)*c5 + (1)*c6) = [c0,c1,c2,c3,c4,c5,c6] := by
  unfold coeffE7
  simp only [List.cons.injEq]
  repeat' apply And.intro
  all_goals first | exact True.intro | omega
#print axioms recoverE7
def coeffE6 (x0 x1 x2 x3 x4 x5 x6 x7 : Int) : List Int := [((-1)*x0 + (-1)*x3 + (1)*x4 + (1)*x5 + (1)*x6 + (3)*x7)/4,((1)*x0 + (1)*x3 + (1)*x4 + (1)*x5 + (1)*x6 + (3)*x7)/4,((0)*x0 + (0)*x3 + (0)*x4 + (2)*x5 + (2)*x6 + (4)*x7)/4,((0)*x0 + (0)*x3 + (0)*x4 + (0)*x5 + (2)*x6 + (2)*x7)/4,((2)*x0 + (0)*x3 + (0)*x4 + (0)*x5 + (0)*x6 + (2)*x7)/4,((-2)*x0 + (0)*x3 + (0)*x4 + (0)*x5 + (0)*x6 + (2)*x7)/4]
def synthE6 (c0 c1 c2 c3 c4 c5 : Int) : List Int := [(0)*c0 + (0)*c1 + (0)*c2 + (0)*c3 + (1)*c4 + (-1)*c5,(0)*c0 + (0)*c1 + (0)*c2 + (0)*c3 + (1)*c4 + (-1)*c5,(0)*c0 + (0)*c1 + (0)*c2 + (0)*c3 + (1)*c4 + (-1)*c5,(-2)*c0 + (2)*c1 + (0)*c2 + (0)*c3 + (-1)*c4 + (1)*c5,(2)*c0 + (2)*c1 + (-2)*c2 + (0)*c3 + (-1)*c4 + (-1)*c5,(0)*c0 + (0)*c1 + (2)*c2 + (-2)*c3 + (-1)*c4 + (-1)*c5,(0)*c0 + (0)*c1 + (0)*c2 + (2)*c3 + (-1)*c4 + (-1)*c5,(0)*c0 + (0)*c1 + (0)*c2 + (0)*c3 + (1)*c4 + (1)*c5]
theorem recoverE6 (c0 c1 c2 c3 c4 c5 : Int) : coeffE6 ((0)*c0 + (0)*c1 + (0)*c2 + (0)*c3 + (1)*c4 + (-1)*c5) ((0)*c0 + (0)*c1 + (0)*c2 + (0)*c3 + (1)*c4 + (-1)*c5) ((0)*c0 + (0)*c1 + (0)*c2 + (0)*c3 + (1)*c4 + (-1)*c5) ((-2)*c0 + (2)*c1 + (0)*c2 + (0)*c3 + (-1)*c4 + (1)*c5) ((2)*c0 + (2)*c1 + (-2)*c2 + (0)*c3 + (-1)*c4 + (-1)*c5) ((0)*c0 + (0)*c1 + (2)*c2 + (-2)*c3 + (-1)*c4 + (-1)*c5) ((0)*c0 + (0)*c1 + (0)*c2 + (2)*c3 + (-1)*c4 + (-1)*c5) ((0)*c0 + (0)*c1 + (0)*c2 + (0)*c3 + (1)*c4 + (1)*c5) = [c0,c1,c2,c3,c4,c5] := by
  unfold coeffE6
  simp only [List.cons.injEq]
  repeat' apply And.intro
  all_goals first | exact True.intro | omega
#print axioms recoverE6
end SignalY.AffineEuclideanRecovery
namespace SignalY.AffineEuclideanRecovery
open EuclideanFamilies
theorem spanE7 (x0 x1 x2 x3 x4 x5 x6 x7 : Int) (h : E7 [x0,x1,x2,x3,x4,x5,x6,x7]) :
  synthE7 (((2)*x0 + (0)*x2 + (0)*x3 + (0)*x4 + (0)*x5 + (0)*x6 + (2)*x7)/4) (((0)*x0 + (-1)*x2 + (1)*x3 + (1)*x4 + (1)*x5 + (1)*x6 + (5)*x7)/4) (((0)*x0 + (1)*x2 + (1)*x3 + (1)*x4 + (1)*x5 + (1)*x6 + (3)*x7)/4) (((0)*x0 + (0)*x2 + (0)*x3 + (2)*x4 + (2)*x5 + (2)*x6 + (6)*x7)/4) (((0)*x0 + (0)*x2 + (0)*x3 + (0)*x4 + (2)*x5 + (2)*x6 + (4)*x7)/4) (((0)*x0 + (0)*x2 + (0)*x3 + (0)*x4 + (0)*x5 + (2)*x6 + (2)*x7)/4) (((0)*x0 + (0)*x2 + (0)*x3 + (0)*x4 + (0)*x5 + (0)*x6 + (4)*x7)/4) = [x0,x1,x2,x3,x4,x5,x6,x7] := by
  have he := e7_constraint _ _ _ _ _ _ _ _ h
  have hb := h.1
  have hp := hb.2.1
  have hs := hb.2.2
  simp [coordSum] at hs
  rcases hp with hp | hp
  all_goals
    have px0 := hp x0 (by simp)
    have px1 := hp x1 (by simp)
    have px2 := hp x2 (by simp)
    have px3 := hp x3 (by simp)
    have px4 := hp x4 (by simp)
    have px5 := hp x5 (by simp)
    have px6 := hp x6 (by simp)
    have px7 := hp x7 (by simp)
    unfold synthE7
    simp only [List.cons.injEq]
    repeat' apply And.intro
    all_goals first | exact True.intro | omega
#print axioms spanE7
theorem spanE6 (x0 x1 x2 x3 x4 x5 x6 x7 : Int) (h : E6 [x0,x1,x2,x3,x4,x5,x6,x7]) :
  synthE6 (((-1)*x0 + (-1)*x3 + (1)*x4 + (1)*x5 + (1)*x6 + (3)*x7)/4) (((1)*x0 + (1)*x3 + (1)*x4 + (1)*x5 + (1)*x6 + (3)*x7)/4) (((0)*x0 + (0)*x3 + (0)*x4 + (2)*x5 + (2)*x6 + (4)*x7)/4) (((0)*x0 + (0)*x3 + (0)*x4 + (0)*x5 + (2)*x6 + (2)*x7)/4) (((2)*x0 + (0)*x3 + (0)*x4 + (0)*x5 + (0)*x6 + (2)*x7)/4) (((-2)*x0 + (0)*x3 + (0)*x4 + (0)*x5 + (0)*x6 + (2)*x7)/4) = [x0,x1,x2,x3,x4,x5,x6,x7] := by
  have he := e6_constraint _ _ _ _ _ _ _ _ h; have he1 := he.1; have he2 := he.2
  have hb := h.1.1
  have hp := hb.2.1
  have hs := hb.2.2
  simp [coordSum] at hs
  rcases hp with hp | hp
  all_goals
    have px0 := hp x0 (by simp)
    have px1 := hp x1 (by simp)
    have px2 := hp x2 (by simp)
    have px3 := hp x3 (by simp)
    have px4 := hp x4 (by simp)
    have px5 := hp x5 (by simp)
    have px6 := hp x6 (by simp)
    have px7 := hp x7 (by simp)
    unfold synthE6
    simp only [List.cons.injEq]
    repeat' apply And.intro
    all_goals first | exact True.intro | omega
#print axioms spanE6
end SignalY.AffineEuclideanRecovery

namespace SignalY.AffineEuclideanRecovery
open EuclideanFamilies
theorem synthE6_basis (c0 c1 c2 c3 c4 c5 : Int) : weightedBasis [c0,c1,c2,c3,c4,c5] basisE6 = synthE6 c0 c1 c2 c3 c4 c5 := by
  simp [weightedBasis, basisE6, synthE6, add] <;> omega
#print axioms synthE6_basis
theorem synthE7_basis (c0 c1 c2 c3 c4 c5 c6 : Int) : weightedBasis [c0,c1,c2,c3,c4,c5,c6] basisE7 = synthE7 c0 c1 c2 c3 c4 c5 c6 := by
  simp [weightedBasis, basisE7, synthE7, add] <;> omega
#print axioms synthE7_basis
end SignalY.AffineEuclideanRecovery

namespace SignalY.AffineEuclideanRecovery
open SignalY.Recovery SignalY.AffineLockedLattice SignalY.ThreeLatticeSequence
open EuclideanFamilies
 theorem lockedE7 {n k : Nat} (x0 x1 x2 x3 x4 x5 x6 x7 : Int) (s : LockedState Nat Int (coefficientRoot (coeffE7 x0 x1 x2 x3 x4 x5 x6 x7)) (k+n)) (i : Nat) (a b : Int) (h : (advance s).relation i a) (hc : encode (SignalY.FastWidth.width (signedCode a)) (SignalY.ExtendedCarrier.carrier (SignalY.FastWidth.width (signedCode a)) (signedCode a)) = signedCode b) : (coeffE7 x0 x1 x2 x3 x4 x5 x6 x7)[i]? = some b := locked_coefficient _ s i a b h hc
 theorem lockedE6 {n k : Nat} (x0 x1 x2 x3 x4 x5 x6 x7 : Int) (s : LockedState Nat Int (coefficientRoot (coeffE6 x0 x1 x2 x3 x4 x5 x6 x7)) (k+n)) (i : Nat) (a b : Int) (h : (advance s).relation i a) (hc : encode (SignalY.FastWidth.width (signedCode a)) (SignalY.ExtendedCarrier.carrier (SignalY.FastWidth.width (signedCode a)) (signedCode a)) = signedCode b) : (coeffE6 x0 x1 x2 x3 x4 x5 x6 x7)[i]? = some b := locked_coefficient _ s i a b h hc
#print axioms lockedE7
#print axioms lockedE6
end SignalY.AffineEuclideanRecovery
open SignalY.Recovery SignalY.RecursiveAffine SignalY.AffineProjection SignalY.ThreeLatticeSequence SignalY.AffineLockedLattice SignalY.AffineEuclideanRecovery
namespace SignalY.AffineEuclideanRecovery
 theorem coefficient_cycle {n k : Nat} (cs : List Int) (s : LockedState Nat Int (coefficientRoot cs) (k+n)) (p : Word n) (i : Nat) (a b : Int) (h : (advance s).relation i a) (hc : encode (SignalY.FastWidth.width (signedCode a)) (SignalY.ExtendedCarrier.carrier (SignalY.FastWidth.width (signedCode a)) (signedCode a)) = signedCode b) : (advance s).relation = coefficientRoot cs /\ (exactStage n k s.carrier p <-> (advance s).carrier p) /\ ((advance s).carrier p <-> Hull (Image n k s.carrier) p) /\ cs[i]? = some b := by
  have q := locked_exact_affine s p
  exact And.intro q.1 (And.intro q.2.1 (And.intro q.2.2 (locked_coefficient cs s i a b h hc)))
#print axioms coefficient_cycle
end SignalY.AffineEuclideanRecovery
open EuclideanFamilies
namespace SignalY.AffineEuclideanRecovery
 def synthA (cs : List Int) : List Int := (-coordSum cs) :: cs
 theorem recoverA (cs : List Int) : (synthA cs).tail = cs := rfl
 theorem spanA (x : Int) (xs : List Int) (h : A (x::xs)) : synthA xs = x::xs := by
  unfold A at h
  simp [coordSum] at h
  simp [synthA]
  omega
 def synthD (c : Int) (cs : List Int) : List Int := (2*c-coordSum cs)::cs
 theorem recoverD (c : Int) (cs : List Int) : coordSum (synthD c cs)/2 = c /\ (synthD c cs).tail = cs := by
  constructor
  . simp [synthD, coordSum]
  . rfl
 theorem spanD (x : Int) (xs : List Int) (h : D (x::xs)) : synthD (coordSum (x::xs)/2) xs = x::xs := by
  unfold D at h
  simp [coordSum] at h
  simp [synthD, coordSum]
  omega
#print axioms recoverA
#print axioms spanA
#print axioms recoverD
#print axioms spanD
end SignalY.AffineEuclideanRecovery
namespace SignalY.AffineEuclideanRecovery
open SignalY.Recovery SignalY.RecursiveAffine SignalY.AffineProjection SignalY.ThreeLatticeSequence SignalY.AffineLockedLattice
theorem recovered_family_cycle {V C : Type} (synth : C → V) (coeff : V → C)
    (pack : C → List Int) (v : V) (hv : synth (coeff v) = v)
    {n k : Nat} (s : LockedState Nat Int (coefficientRoot (pack (coeff v))) (k+n))
    (p : Word n) (i : Nat) (a b : Int)
    (h : (advance s).relation i a)
    (hc : encode (SignalY.FastWidth.width (signedCode a))
      (SignalY.ExtendedCarrier.carrier (SignalY.FastWidth.width (signedCode a)) (signedCode a)) = signedCode b) :
    synth (coeff v) = v ∧
    (advance s).relation = coefficientRoot (pack (coeff v)) ∧
    (exactStage n k s.carrier p ↔ (advance s).carrier p) ∧
    ((advance s).carrier p ↔ Hull (Image n k s.carrier) p) ∧
    (pack (coeff v))[i]? = some b :=
  ⟨hv, coefficient_cycle (pack (coeff v)) s p i a b h hc⟩
#print axioms recovered_family_cycle
end SignalY.AffineEuclideanRecovery

namespace SignalY.AffineEuclideanRecovery
open EuclideanFamilies SignalY.Recovery SignalY.RecursiveAffine SignalY.AffineProjection SignalY.ThreeLatticeSequence SignalY.AffineLockedLattice
theorem lockedA_cycle (x : Int) (xs : List Int) (ha : A (x::xs))
    {n k : Nat} (s : LockedState Nat Int (coefficientRoot xs) (k+n))
    (p : Word n) (i : Nat) (a b : Int)
    (h : (advance s).relation i a)
    (hc : encode (SignalY.FastWidth.width (signedCode a))
      (SignalY.ExtendedCarrier.carrier (SignalY.FastWidth.width (signedCode a)) (signedCode a)) = signedCode b) :
    synthA xs = x::xs ∧
    (advance s).relation = coefficientRoot xs ∧
    (exactStage n k s.carrier p ↔ (advance s).carrier p) ∧
    ((advance s).carrier p ↔ Hull (Image n k s.carrier) p) ∧
    xs[i]? = some b :=
  recovered_family_cycle synthA List.tail id (x::xs) (spanA x xs ha) s p i a b h hc
theorem synthA_member (cs : List Int) : A (synthA cs) := by
  simp [A, synthA, coordSum] <;> omega
#print axioms lockedA_cycle
#print axioms synthA_member
end SignalY.AffineEuclideanRecovery

namespace SignalY.AffineEuclideanRecovery
open EuclideanFamilies SignalY.Recovery SignalY.RecursiveAffine SignalY.AffineProjection SignalY.ThreeLatticeSequence SignalY.AffineLockedLattice
def coeffD (v : List Int) : Int × List Int := (coordSum v / 2, v.tail)
def packD (c : Int × List Int) : List Int := c.1 :: c.2
theorem lockedD_cycle (x : Int) (xs : List Int) (hd : D (x::xs))
    {n k : Nat} (s : LockedState Nat Int (coefficientRoot (packD (coeffD (x::xs)))) (k+n))
    (p : Word n) (i : Nat) (a b : Int)
    (h : (advance s).relation i a)
    (hc : encode (SignalY.FastWidth.width (signedCode a))
      (SignalY.ExtendedCarrier.carrier (SignalY.FastWidth.width (signedCode a)) (signedCode a)) = signedCode b) :
    synthD (coordSum (x::xs)/2) xs = x::xs ∧
    (advance s).relation = coefficientRoot (packD (coeffD (x::xs))) ∧
    (exactStage n k s.carrier p ↔ (advance s).carrier p) ∧
    ((advance s).carrier p ↔ Hull (Image n k s.carrier) p) ∧
    (packD (coeffD (x::xs)))[i]? = some b :=
  recovered_family_cycle (fun c : Int × List Int => synthD c.1 c.2) coeffD packD (x::xs) (spanD x xs hd) s p i a b h hc
theorem synthD_member (c : Int) (cs : List Int) : D (synthD c cs) := by
  simp [D, synthD, coordSum] <;> omega
#print axioms lockedD_cycle
#print axioms synthD_member
end SignalY.AffineEuclideanRecovery

namespace SignalY.AffineEuclideanRecovery
open EuclideanFamilies SignalY.Recovery SignalY.RecursiveAffine SignalY.AffineProjection SignalY.ThreeLatticeSequence SignalY.AffineLockedLattice
theorem lockedE8_cycle (x0 x1 x2 x3 x4 x5 x6 x7 : Int)
    (he : E8 [x0,x1,x2,x3,x4,x5,x6,x7])
    {n k : Nat} (s : LockedState Nat Int (coefficientRoot (coeffE8 x0 x1 x2 x3 x4 x5 x6 x7)) (k+n))
    (p : Word n) (i : Nat) (a b : Int)
    (h : (advance s).relation i a)
    (hc : encode (SignalY.FastWidth.width (signedCode a))
      (SignalY.ExtendedCarrier.carrier (SignalY.FastWidth.width (signedCode a)) (signedCode a)) = signedCode b) :
    weightedBasis (coeffE8 x0 x1 x2 x3 x4 x5 x6 x7) basisE8 = [x0,x1,x2,x3,x4,x5,x6,x7] ∧
    (advance s).relation = coefficientRoot (coeffE8 x0 x1 x2 x3 x4 x5 x6 x7) ∧
    (exactStage n k s.carrier p ↔ (advance s).carrier p) ∧
    ((advance s).carrier p ↔ Hull (Image n k s.carrier) p) ∧
    (coeffE8 x0 x1 x2 x3 x4 x5 x6 x7)[i]? = some b := by
  have hv : weightedBasis (coeffE8 x0 x1 x2 x3 x4 x5 x6 x7) basisE8 = [x0,x1,x2,x3,x4,x5,x6,x7] := by
    unfold coeffE8
    rw [synthE8_basis]
    exact spanE8 x0 x1 x2 x3 x4 x5 x6 x7 he
  exact recovered_family_cycle (fun c => weightedBasis c basisE8) (fun _ => coeffE8 x0 x1 x2 x3 x4 x5 x6 x7) id [x0,x1,x2,x3,x4,x5,x6,x7] hv s p i a b h hc
#print axioms lockedE8_cycle
end SignalY.AffineEuclideanRecovery

namespace SignalY.AffineEuclideanRecovery
open EuclideanFamilies SignalY.Recovery SignalY.RecursiveAffine SignalY.AffineProjection SignalY.ThreeLatticeSequence SignalY.AffineLockedLattice
theorem lockedE7_cycle (x0 x1 x2 x3 x4 x5 x6 x7 : Int)
    (he : E7 [x0,x1,x2,x3,x4,x5,x6,x7])
    {n k : Nat} (s : LockedState Nat Int (coefficientRoot (coeffE7 x0 x1 x2 x3 x4 x5 x6 x7)) (k+n))
    (p : Word n) (i : Nat) (a b : Int)
    (h : (advance s).relation i a)
    (hc : encode (SignalY.FastWidth.width (signedCode a))
      (SignalY.ExtendedCarrier.carrier (SignalY.FastWidth.width (signedCode a)) (signedCode a)) = signedCode b) :
    weightedBasis (coeffE7 x0 x1 x2 x3 x4 x5 x6 x7) basisE7 = [x0,x1,x2,x3,x4,x5,x6,x7] ∧
    (advance s).relation = coefficientRoot (coeffE7 x0 x1 x2 x3 x4 x5 x6 x7) ∧
    (exactStage n k s.carrier p ↔ (advance s).carrier p) ∧
    ((advance s).carrier p ↔ Hull (Image n k s.carrier) p) ∧
    (coeffE7 x0 x1 x2 x3 x4 x5 x6 x7)[i]? = some b := by
  have hv : weightedBasis (coeffE7 x0 x1 x2 x3 x4 x5 x6 x7) basisE7 = [x0,x1,x2,x3,x4,x5,x6,x7] := by
    unfold coeffE7
    rw [synthE7_basis]
    exact spanE7 x0 x1 x2 x3 x4 x5 x6 x7 he
  exact recovered_family_cycle (fun c => weightedBasis c basisE7) (fun _ => coeffE7 x0 x1 x2 x3 x4 x5 x6 x7) id [x0,x1,x2,x3,x4,x5,x6,x7] hv s p i a b h hc
#print axioms lockedE7_cycle
end SignalY.AffineEuclideanRecovery

namespace SignalY.AffineEuclideanRecovery
open EuclideanFamilies SignalY.Recovery SignalY.RecursiveAffine SignalY.AffineProjection SignalY.ThreeLatticeSequence SignalY.AffineLockedLattice
theorem lockedE6_cycle (x0 x1 x2 x3 x4 x5 x6 x7 : Int)
    (he : E6 [x0,x1,x2,x3,x4,x5,x6,x7])
    {n k : Nat} (s : LockedState Nat Int (coefficientRoot (coeffE6 x0 x1 x2 x3 x4 x5 x6 x7)) (k+n))
    (p : Word n) (i : Nat) (a b : Int)
    (h : (advance s).relation i a)
    (hc : encode (SignalY.FastWidth.width (signedCode a))
      (SignalY.ExtendedCarrier.carrier (SignalY.FastWidth.width (signedCode a)) (signedCode a)) = signedCode b) :
    weightedBasis (coeffE6 x0 x1 x2 x3 x4 x5 x6 x7) basisE6 = [x0,x1,x2,x3,x4,x5,x6,x7] ∧
    (advance s).relation = coefficientRoot (coeffE6 x0 x1 x2 x3 x4 x5 x6 x7) ∧
    (exactStage n k s.carrier p ↔ (advance s).carrier p) ∧
    ((advance s).carrier p ↔ Hull (Image n k s.carrier) p) ∧
    (coeffE6 x0 x1 x2 x3 x4 x5 x6 x7)[i]? = some b := by
  have hv : weightedBasis (coeffE6 x0 x1 x2 x3 x4 x5 x6 x7) basisE6 = [x0,x1,x2,x3,x4,x5,x6,x7] := by
    unfold coeffE6
    rw [synthE6_basis]
    exact spanE6 x0 x1 x2 x3 x4 x5 x6 x7 he
  exact recovered_family_cycle (fun c => weightedBasis c basisE6) (fun _ => coeffE6 x0 x1 x2 x3 x4 x5 x6 x7) id [x0,x1,x2,x3,x4,x5,x6,x7] hv s p i a b h hc
#print axioms lockedE6_cycle
end SignalY.AffineEuclideanRecovery

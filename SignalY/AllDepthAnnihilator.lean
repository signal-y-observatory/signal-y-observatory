import SignalY.HigherCenterScalar

namespace SignalY.AllDepthAnnihilator

open SignalY.SecondCenterCoefficients SignalY.SecondCenterMatrixReturns
  SignalY.SecondCenterGroupDiscrepancy SignalY.HigherCenterScalar

/-- Number of occupied positive exponent levels up to t (multiplicity is irrelevant). -/
def rank (seen : Nat → Bool) : Nat → Nat
  | 0 => 0
  | t+1 => rank seen t + if seen (t+1) then 1 else 0

def occupied {n : Nat} (a : Fin n → Nat) (t : Nat) : Bool :=
  (List.finRange n).any (fun i => a i == t)

theorem occupied_iff {n : Nat} (a : Fin n → Nat) (t : Nat) :
    occupied a t = true ↔ ∃ i, a i = t := by
  simp [occupied,List.any_eq_true]

theorem rank_bounds (seen : Nat → Bool) {u v : Nat} (h : u ≤ v) :
    rank seen u ≤ rank seen v ∧ rank seen v ≤ rank seen u + (v-u) := by
  induction v with
  | zero => have hu : u = 0 := by omega
            simp [hu]
  | succ v ih =>
    by_cases hv : u ≤ v
    · have hb := ih hv
      rw [rank]
      split <;> omega
    · have hu : u = v+1 := by omega
      simp [hu]

theorem rank_strict (seen : Nat → Bool) {u v : Nat} (h : u < v) (hv : seen v = true) :
    rank seen u < rank seen v := by
  cases v with
  | zero => omega
  | succ v =>
    have hb := (rank_bounds seen (show u ≤ v by omega)).1
    rw [rank, hv]
    simp only [ite_true]
    omega

private theorem first_rise (seen : Nat → Bool) {u v : Nat} (h : u ≤ v)
    (hr : rank seen u < rank seen v) :
    ∃ t, u < t ∧ t ≤ v ∧ seen t = true ∧ rank seen t = rank seen u+1 := by
  induction v with
  | zero => have hu : u = 0 := by omega
            simp [hu] at hr
  | succ v ih =>
    have huv : u ≤ v := by
      by_cases hnot : u ≤ v
      · exact hnot
      · have he : u = v+1 := by omega
        simp [he] at hr
    by_cases hb : rank seen u < rank seen v
    · obtain ⟨t,ht,ht',hs,he⟩ := ih huv hb
      exact ⟨t,ht,by omega,hs,he⟩
    · have he : rank seen v = rank seen u := by
        have hmono := (rank_bounds seen huv).1
        omega
      have hs : seen (v+1) = true := by
        rw [rank,he] at hr
        split at hr <;> simp_all
      exact ⟨v+1,by omega,by omega,hs,by simp [rank,he,hs]⟩

def height {n : Nat} (a : Fin n → Nat) (m j : Fin n) : Nat :=
  rank (occupied a) (a m) - rank (occupied a) (a j)

def weight {n : Nat} (a : Fin n → Nat) (i j : Fin n) : Nat :=
  a i+1-a j

def precision {n : Nat} (a : Fin n → Nat) (m : Fin n) (d : Nat) (i j : Fin n) : Nat :=
  a i - (d-height a m j)

theorem height_max {n : Nat} (a : Fin n → Nat) (m : Fin n) : height a m m = 0 := by
  simp [height]

theorem height_pos {n : Nat} {a : Fin n → Nat} {m j : Fin n} (hj : a j < a m) :
    0 < height a m j := by
  have h := rank_strict (occupied a) hj ((occupied_iff a _).mpr ⟨m,rfl⟩)
  unfold height
  omega

theorem height_zero_of_eq {n : Nat} {a : Fin n → Nat} {m j : Fin n} (hj : a j = a m) :
    height a m j = 0 := by simp [height,hj]

theorem next_height {n : Nat} {a : Fin n → Nat} {m j : Fin n} (hj : a j < a m) :
    ∃ v, a j < a v ∧ height a m j = height a m v+1 := by
  have hm := (occupied_iff a (a m)).mpr ⟨m,rfl⟩
  obtain ⟨t,ht,ht',hs,hr⟩ := first_rise (occupied a) (Nat.le_of_lt hj)
    (rank_strict (occupied a) hj hm)
  obtain ⟨v,hv⟩ := (occupied_iff a t).mp hs
  have hh := (rank_bounds (occupied a) ht').1
  refine ⟨v,by omega,?_⟩
  unfold height
  rw [hv,hr]
  omega

theorem precision_diag_mono {n : Nat} {a : Fin n → Nat} {m i j : Fin n}
    (hm : ∀ r, a r ≤ a m) (hij : a i ≤ a j) (d : Nat) :
    precision a m d i i ≤ precision a m d j j := by
  have hb := rank_bounds (occupied a) hij
  have hmj := (rank_bounds (occupied a) (hm j)).1
  unfold precision height
  omega

theorem weight_height_bound {n : Nat} {a : Fin n → Nat} {m : Fin n}
    (hm : ∀ r, a r ≤ a m) (i j : Fin n) :
    1+height a m j ≤ height a m i + weight a i j := by
  have hmi := (rank_bounds (occupied a) (hm i)).1
  have hmj := (rank_bounds (occupied a) (hm j)).1
  by_cases h : a i < a j
  · have hs := rank_strict (occupied a) h ((occupied_iff a _).mpr ⟨j,rfl⟩)
    unfold height weight
    omega
  · have hb := rank_bounds (occupied a) (show a j ≤ a i by omega)
    unfold height weight
    omega

theorem right_precision {n : Nat} {a : Fin n → Nat} {m : Fin n}
    (hm : ∀ r, a r ≤ a m) (d : Nat) (r i j : Fin n) :
    precision a m d r j ≤ precision a m (d+1) r i + weight a i j := by
  have h := weight_height_bound hm i j
  unfold precision
  omega

theorem left_precision {n : Nat} (a : Fin n → Nat) (m : Fin n) (d : Nat) (i r j : Fin n) :
    precision a m d i j ≤ weight a i r + precision a m (d+1) r j := by
  unfold precision weight
  omega

/-- The next occupied exponent is a zero-cost step. At the top, repeat the
maximal level at cost one. This witnesses the optimum at every depth. -/
theorem right_witness {n : Nat} {a : Fin n → Nat} {m : Fin n}
    (hm : ∀ r, a r ≤ a m) (d : Nat) (j : Fin n) :
    ∃ v, ∀ r, precision a m d r v - weight a j v = precision a m (d+1) r j := by
  by_cases hj : a j < a m
  · obtain ⟨v,hv,hh⟩ := next_height hj
    refine ⟨v,fun r => ?_⟩
    unfold precision weight
    omega
  · have hEq : a j = a m := by have hh := hm j; omega
    have hz := height_zero_of_eq (m := m) hEq
    refine ⟨j,fun r => ?_⟩
    unfold precision weight
    omega

/-- Zero at depth 0, then both ordered products land at the preceding level. -/
def J {n : Nat} (p : Int) (a : Fin n → Nat) : Nat → Matrix n → Prop
  | 0 => RowZero p a
  | d+1 => fun H => ∀ X, Admitted p a X → J p a d (product H X) ∧ J p a d (product X H)

def OnJ {n : Nat} (p : Int) (a : Fin n → Nat) (m : Fin n) (d : Nat) (H : Matrix n) : Prop :=
  ∀ i j, p^(precision a m d i j) ∣ H i j

private theorem sum_power_dvd {α : Type} (f : α → Int) (xs : List α) (q : Int)
    (h : ∀ i, i ∈ xs → q ∣ f i) : q ∣ (xs.map f).sum := by
  induction xs with
  | nil => exact Int.dvd_zero _
  | cons i xs ih =>
    simp only [List.map_cons,List.sum_cons]
    exact Int.dvd_add (h i (by simp)) (ih (fun j hj => h j (by simp [hj])))

theorem dvd_ordered_product {p x y : Int} {b c e : Nat}
    (he : e ≤ b+c) (hx : p^b ∣ x) (hy : p^c ∣ y) : p^e ∣ x*y := by
  apply Int.dvd_trans (pow_le_dvd p he)
  rcases hx with ⟨u,hu⟩
  rcases hy with ⟨v,hv⟩
  refine ⟨u*v,?_⟩
  rw [hu,hv,Int.pow_add]
  ac_rfl

theorem annihilator_exact_all_depths {n : Nat} (p : Int) (hp : p ≠ 0)
    (a : Fin n → Nat) (m : Fin n) (hm : ∀ i, a i ≤ a m) (d : Nat)
    (H : Matrix n) : J p a d H ↔ OnJ p a m d H := by
  induction d generalizing H with
  | zero => simp [J,OnJ,RowZero,precision]
  | succ d ih =>
    constructor
    · intro h r j
      obtain ⟨v,hv⟩ := right_witness hm d j
      let c := p^(weight a j v)
      have hc : InvisibleCoefficient p a j v c := Int.dvd_refl _
      have ht := (ih _).mp ((h _ (elementary_admitted hc)).1) r v
      have hd : p^(precision a m d r v) ∣ H r j * p^(weight a j v) := by
        simpa [product_right_elementary,c] using ht
      have hk := (power_factor_threshold p (H r j) hp _ _).mp hd
      rwa [hv r] at hk
    · intro h X hx
      constructor <;> apply (ih _).mpr <;> intro i j <;> unfold product <;> apply sum_power_dvd
      · intro r _
        exact dvd_ordered_product (right_precision hm d i r j) (h i r) (hx r j)
      · intro r _
        exact dvd_ordered_product (left_precision a m d i r j) (hx i r) (h r j)

#print axioms annihilator_exact_all_depths
end SignalY.AllDepthAnnihilator

import SignalY.SimultaneousSmithRecovery

/-! Manuscript §7.320.2. A supplied integral reduction must preserve
congruence in both directions at every precision used in the proof. -/
namespace SignalY.SmithPrecisionLoss
open NestedResidueProjection
open SimultaneousSmithRecovery (Change)
open CompatibleSignedResidues (emod_eq_iff_dvd)

abbrev Coordinates (a b : Nat) := (Fin a → Int) × (Fin b → Int)

def Cong {a b : Nat} (p h : Nat) (x y : Coordinates a b) : Prop :=
  (∀ i, modulus p h ∣ x.1 i-y.1 i) ∧ (∀ j, modulus p h ∣ x.2 j-y.2 j)

theorem weaken {a b p h k : Nat} (hk : k ≤ h) {x y : Coordinates a b}
    (H : Cong p h x y) : Cong p k x y :=
  ⟨fun i => Int.dvd_trans (modulus_dvd hk) (H.1 i),
   fun j => Int.dvd_trans (modulus_dvd hk) (H.2 j)⟩

theorem same_residue_iff {a b p h : Nat} (x y : Coordinates a b) :
    Cong p h x y ↔
      (∀ i, x.1 i % modulus p h = y.1 i % modulus p h) ∧
      (∀ j, x.2 j % modulus p h = y.2 j % modulus p h) := by
  constructor
  · intro H
    exact ⟨fun i => (emod_eq_iff_dvd _ _ _).mpr (H.1 i),
      fun j => (emod_eq_iff_dvd _ _ _).mpr (H.2 j)⟩
  · intro H
    exact ⟨fun i => (emod_eq_iff_dvd _ _ _).mp (H.1 i),
      fun j => (emod_eq_iff_dvd _ _ _).mp (H.2 j)⟩

def diagonal {a f z : Nat} (d : Fin a → Int) (x : Coordinates a f) : Coordinates a z :=
  (fun i => d i * x.1 i, fun _ => 0)

structure CongruenceChange (p a b : Nat) extends Change (Coordinates a b) (Coordinates a b) where
  congruence : ∀ h x y, Cong p h (forward x) (forward y) ↔ Cong p h x y

private def dot : {n : Nat} → (Fin n → Int) → (Fin n → Int) → Int
  | 0, _, _ => 0
  | n+1, a, x => a 0*x 0 + dot (n := n) (fun i => a i.succ) (fun i => x i.succ)

private theorem dvd_subsum (q a b c d : Int) (h₀ : q ∣ a-c) (h₁ : q ∣ b-d) :
    q ∣ (a+b)-(c+d) := by
  rw [show (a+b)-(c+d) = (a-c)+(b-d) by omega]
  exact Int.dvd_add h₀ h₁

private theorem dot_cong (q : Int) (n : Nat) (c x y : Fin n → Int)
    (H : ∀ i, q ∣ x i-y i) : q ∣ dot c x - dot c y := by
  induction n with
  | zero => simp [dot]
  | succ n ih =>
    have hh : q ∣ c 0*(x 0-y 0) := Int.dvd_mul_of_dvd_right (H 0)
    have ht := ih (fun i => c i.succ) (fun i => x i.succ) (fun i => y i.succ) (fun i => H i.succ)
    rw [Int.mul_sub] at hh
    exact dvd_subsum q _ _ _ _ hh ht

/-- Integer row combinations preserve congruence at every precision. Split
coordinates allow a genuine rectangular matrix, including its free columns
and zero rows, without padding either side. -/
def matrixAction {a b c d : Nat}
    (a₀ : Fin c → Fin a → Int) (a₁ : Fin c → Fin b → Int)
    (a₂ : Fin d → Fin a → Int) (a₃ : Fin d → Fin b → Int)
    (x : Coordinates a b) : Coordinates c d :=
  (fun i => dot (a₀ i) x.1 + dot (a₁ i) x.2,
   fun j => dot (a₂ j) x.1 + dot (a₃ j) x.2)

theorem matrix_cong {a b c d : Nat} (p h : Nat)
    (a₀ : Fin c → Fin a → Int) (a₁ : Fin c → Fin b → Int)
    (a₂ : Fin d → Fin a → Int) (a₃ : Fin d → Fin b → Int)
    (x y : Coordinates a b) (H : Cong p h x y) :
    Cong p h (matrixAction a₀ a₁ a₂ a₃ x) (matrixAction a₀ a₁ a₂ a₃ y) := by
  constructor
  · intro i
    exact dvd_subsum _ _ _ _ _ (dot_cong _ a (a₀ i) x.1 y.1 H.1)
      (dot_cong _ b (a₁ i) x.2 y.2 H.2)
  · intro j
    exact dvd_subsum _ _ _ _ _ (dot_cong _ a (a₂ j) x.1 y.1 H.1)
      (dot_cong _ b (a₃ j) x.2 y.2 H.2)

/-- Supply the exact inverse-action identities of a unimodular pair. The
two congruence directions then follow from integer linearity, not an
extra assumption specific to a chosen precision. -/
def inverseMatrixChange {a b : Nat} (p : Nat)
    (a₀ : Fin a → Fin a → Int) (a₁ : Fin a → Fin b → Int)
    (a₂ : Fin b → Fin a → Int) (a₃ : Fin b → Fin b → Int)
    (b₀ : Fin a → Fin a → Int) (b₁ : Fin a → Fin b → Int)
    (b₂ : Fin b → Fin a → Int) (b₃ : Fin b → Fin b → Int)
    (left : ∀ x, matrixAction b₀ b₁ b₂ b₃ (matrixAction a₀ a₁ a₂ a₃ x) = x)
    (right : ∀ x, matrixAction a₀ a₁ a₂ a₃ (matrixAction b₀ b₁ b₂ b₃ x) = x) :
    CongruenceChange p a b where
  forward := matrixAction a₀ a₁ a₂ a₃
  backward := matrixAction b₀ b₁ b₂ b₃
  left := left
  right := right
  congruence := by
    intro h x y
    constructor
    · intro H
      have hb := matrix_cong p h b₀ b₁ b₂ b₃ _ _ H
      rw [left,left] at hb
      exact hb
    · intro H
      exact matrix_cong p h a₀ a₁ a₂ a₃ x y H

structure Reduction (p a f z : Nat) (d : Fin a → Int) (M : Coordinates a f → Coordinates a z) where
  rows : CongruenceChange p a z
  columns : CongruenceChange p a f
  reduces : ∀ x, rows.forward (M (columns.forward x)) = diagonal d x

def Depths {p e a : Nat} (d : Fin a → Int) (v : Fin a → Nat) : Prop :=
  ∀ i, v i ≤ e ∧ (Int.gcd (modulus p e) (d i) : Int) = modulus p (v i)

theorem prime_depths {p e a : Nat} (hp : 1 < p)
    (primeDiv : ∀ n : Nat, n ∣ p → n = 1 ∨ n = p) (d : Fin a → Int) :
    ∃ v : Fin a → Nat, Depths (p := p) (e := e) d v := by
  have H (i : Fin a) := ExactMultiplicativeFibers.multiplier_depth p hp primeDiv e (d i)
  refine ⟨fun i => Classical.choose (H i),?_⟩
  intro i
  have hh := Classical.choose_spec (H i)
  exact ⟨hh.1,hh.2.2⟩

/-- The original observation is equivalent to the exact coordinatewise
kernel test. No single maximum has been substituted for the actual fiber. -/
theorem exact_observation {p e a f z : Nat} (hp : 0 < p) (d : Fin a → Int)
    (v : Fin a → Nat) (hv : Depths (p := p) (e := e) d v)
    {M : Coordinates a f → Coordinates a z} (C : Reduction p a f z d M)
    (x y : Coordinates a f) :
    Cong p e (M (C.columns.forward x)) (M (C.columns.forward y)) ↔
      ∀ i, modulus p (e-v i) ∣ x.1 i-y.1 i := by
  rw [← C.rows.congruence e, C.reduces, C.reduces]
  constructor
  · intro H i
    have hi := H.1 i
    change modulus p e ∣ d i * x.1 i - d i * y.1 i at hi
    rw [← Int.mul_sub] at hi
    exact (ExactMultiplicativeFibers.kernel_iff (p : Int) (by exact_mod_cast hp)
      e (v i) (hv i).1 (d i) _ (hv i).2).mp hi
  · intro H
    refine ⟨?_,fun _ => by simp [diagonal]⟩
    intro i
    change modulus p e ∣ d i * x.1 i - d i * y.1 i
    rw [← Int.mul_sub]
    exact (ExactMultiplicativeFibers.kernel_iff (p : Int) (by exact_mod_cast hp)
      e (v i) (hv i).1 (d i) _ (hv i).2).mpr (H i)

/-- Full column rank, written as zero free columns. The reversible column
action returns the uniform bound to the original coordinates. -/
theorem uniform_bound {p e a z : Nat} (hp : 0 < p) (d : Fin a → Int)
    (v : Fin a → Nat) (hv : Depths (p := p) (e := e) d v)
    (Δ : Nat) (hΔ : ∀ i, v i ≤ Δ)
    {M : Coordinates a 0 → Coordinates a z} (C : Reduction p a 0 z d M)
    (x y : Coordinates a 0) (H : Cong p e (M x) (M y)) :
    Cong p (e-Δ) x y := by
  let x' := C.columns.backward x
  let y' := C.columns.backward y
  have HO : Cong p e (M (C.columns.forward x')) (M (C.columns.forward y')) := by
    dsimp [x',y']
    simpa only [C.columns.right] using H
  have hd := (exact_observation hp d v hv C x' y').mp HO
  have hbound : Cong p (e-Δ) x' y' :=
    ⟨fun i => Int.dvd_trans (modulus_dvd (Nat.sub_le_sub_left (hΔ i) e)) (hd i),
     fun j => Fin.elim0 j⟩
  have h := (C.columns.congruence (e-Δ) x' y').mpr hbound
  dsimp [x',y'] at h
  simpa only [C.columns.right] using h

private theorem not_dvd_next {p k : Nat} (hp : 1 < p) :
    ¬ modulus p (k+1) ∣ modulus p k := by
  intro h
  have hpos : 0 < (p : Int)^k := Int.pow_pos (by exact_mod_cast (show 0 < p by omega))
  have hlt : p^k < p^(k+1) := by
    rw [Nat.pow_succ]
    have ht : p^k * 1 < p^k * p := Nat.mul_lt_mul_of_pos_left hp (Nat.pow_pos (show 0 < p by omega))
    simpa only [Nat.mul_one] using ht
  have hn : (modulus p k).natAbs < (modulus p (k+1)).natAbs := by
    simpa [modulus] using hlt
  have hz := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h hn
  exact (Int.ne_of_gt hpos) hz

/-- Sharpness at every anchored source: move exactly one maximal-loss Smith
coordinate by its kernel period, then transport back to the original input.
The claim is about integer representatives, so when the loss is zero the
finer collision is beyond the observed input precision. -/
theorem sharp_at_anchor {p e a f z : Nat} (hp : 1 < p) (d : Fin a → Int)
    (v : Fin a → Nat) (hv : Depths (p := p) (e := e) d v)
    (i : Fin a) {M : Coordinates a f → Coordinates a z} (C : Reduction p a f z d M)
    (x : Coordinates a f) :
    ∃ y, Cong p e (M x) (M y) ∧ ¬ Cong p (e-v i+1) x y := by
  let u := C.columns.backward x
  let s := modulus p (e-v i)
  let w : Coordinates a f := (fun j => if j = i then u.1 j-s else u.1 j,u.2)
  have hx : C.columns.forward u = x := C.columns.right x
  have hker : ∀ j, modulus p (e-v j) ∣ u.1 j-w.1 j := by
    intro j
    by_cases h : j = i
    · subst j
      change s ∣ u.1 i - (if i = i then u.1 i-s else u.1 i)
      rw [ite_eq_left rfl, show u.1 i-(u.1 i-s) = s by omega]
      exact Int.dvd_refl s
    · change modulus p (e-v j) ∣ u.1 j-(if j = i then u.1 j-s else u.1 j)
      simp [h]
  refine ⟨C.columns.forward w, ?_,?_⟩
  · rw [← hx]
    exact (exact_observation (show 0 < p by omega) d v hv C u w).mpr hker
  · intro H
    rw [← hx] at H
    have hb := ((C.columns.congruence (e-v i+1) u w).mp H).1 i
    change modulus p (e-v i+1) ∣ u.1 i-(if i = i then u.1 i-s else u.1 i) at hb
    rw [ite_eq_left rfl,show u.1 i-(u.1 i-s) = s by omega] at hb
    exact not_dvd_next hp hb

theorem free_column_invisible {p e a f z : Nat} (hp : 1 < p) (d : Fin a → Int)
    (v : Fin a → Nat) (hv : Depths (p := p) (e := e) d v)
    (j : Fin f) {M : Coordinates a f → Coordinates a z} (C : Reduction p a f z d M)
    (x : Coordinates a f) :
    ∃ y, Cong p e (M x) (M y) ∧ ¬ Cong p 1 x y := by
  let u := C.columns.backward x
  let w : Coordinates a f := (u.1, fun i => if i = j then u.2 i-1 else u.2 i)
  have hx : C.columns.forward u = x := C.columns.right x
  refine ⟨C.columns.forward w, ?_,?_⟩
  · rw [← hx]
    exact (exact_observation (show 0 < p by omega) d v hv C u w).mpr (by intro i; simp [w])
  · intro H
    rw [← hx] at H
    have hb := ((C.columns.congruence 1 u w).mp H).2 j
    change modulus p 1 ∣ u.2 j-(if j = j then u.2 j-1 else u.2 j) at hb
    rw [ite_eq_left rfl,show u.2 j-(u.2 j-1) = 1 by omega] at hb
    exact not_dvd_next (k := 0) hp (by simpa [modulus] using hb)

theorem optimal_uniform_iff {p e a z : Nat} (hp : 1 < p) (d : Fin a → Int)
    (v : Fin a → Nat) (hv : Depths (p := p) (e := e) d v)
    (Δ : Nat) (hΔ : ∀ i, v i ≤ Δ) (i : Fin a) (hi : v i = Δ)
    {M : Coordinates a 0 → Coordinates a z} (C : Reduction p a 0 z d M)
    (h : Nat) :
    (∀ x y, Cong p e (M x) (M y) → Cong p h x y) ↔ h ≤ e-Δ := by
  constructor
  · intro H
    by_cases hh : h ≤ e-Δ
    · exact hh
    · let x : Coordinates a 0 := (fun _ => 0,fun _ => 0)
      obtain ⟨y,hO,hNot⟩ := sharp_at_anchor hp d v hv i C x
      exact False.elim (hNot (weaken (show e-v i+1 ≤ h by omega) (H x y hO)))
  · intro hh x y H
    exact weaken hh (uniform_bound (show 0 < p by omega) d v hv Δ hΔ C x y H)

#print axioms matrix_cong
#print axioms inverseMatrixChange
#print axioms exact_observation
#print axioms uniform_bound
#print axioms sharp_at_anchor
#print axioms free_column_invisible
#print axioms optimal_uniform_iff
end SignalY.SmithPrecisionLoss

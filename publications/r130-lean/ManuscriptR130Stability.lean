import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.FieldTheory.Finiteness
import Mathlib.Data.Fintype.Pigeonhole

/-! R130 §3.5.2: perturbations of locked affine trajectories. -/
namespace SignalY.ManuscriptR130Stability

section Evolution
variable {K V : Type*} [Semiring K] [AddCommGroup V] [Module K V]

def orbit (M : V →ₗ[K] V) (t a : V) : ℕ → V
  | 0 => a
  | j+1 => M (orbit M t a j) + t

theorem separation (M : V →ₗ[K] V) (t a e : V) (j : ℕ) :
    orbit M t (a+e) j - orbit M t a j = (M^j) e := by
  induction j with
  | zero => simp [orbit]
  | succ j ih =>
    rw [orbit, orbit, add_sub_add_right_eq_sub, ← map_sub, ih, pow_succ']
    rfl

def lockPair (r a : V) : V × V := (a,a+r)
theorem both_remain_locked (M : V →ₗ[K] V) (t a e r : V) (j : ℕ) :
    (lockPair r (orbit M t a j)).2 - (lockPair r (orbit M t a j)).1 = r ∧
      (lockPair r (orbit M t (a+e) j)).2 - (lockPair r (orbit M t (a+e) j)).1 = r := by
  simp [lockPair]

end Evolution

section Fitting
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable [FiniteDimensional K V]
variable (M : V →ₗ[K] V)
abbrev kern (j : ℕ) := (M^j).ker
abbrev im (j : ℕ) := (M^j).range

omit [FiniteDimensional K V] in
theorem ker_step (j : ℕ) : kern M j ≤ kern M (j+1) := by
  intro x hx
  change (M^j) x = 0 at hx
  change (M^(j+1)) x = 0
  rw [pow_succ', mul_apply_eq_comp, hx, map_zero]

omit [FiniteDimensional K V] in
theorem range_step (j : ℕ) : im M (j+1) ≤ im M j := by
  rintro x ⟨y, hy⟩
  refine ⟨M y, ?_⟩
  rwa [pow_succ, mul_apply_eq_comp] at hy

omit [FiniteDimensional K V] in
theorem ker_mono : Monotone (kern M) := monotone_nat_of_le_succ (ker_step M)

theorem stabilized_kernel {j : ℕ} (hj : Module.finrank K V ≤ j) :
    kern M j = kern M (Module.finrank K V) :=
  Module.End.ker_pow_eq_ker_pow_finrank_of_le hj

theorem ker_plateau_at_dim :
    kern M (Module.finrank K V) = kern M (Module.finrank K V+1) :=
  (stabilized_kernel M (Nat.le_succ _)).symm

theorem stabilized_image {j : ℕ} (hj : Module.finrank K V ≤ j) :
    im M j = im M (Module.finrank K V) := by
  have anti : Antitone (im M) := antitone_nat_of_succ_le (range_step M)
  apply Submodule.eq_of_le_of_finrank_le (anti hj)
  have h1 := LinearMap.finrank_range_add_finrank_ker (M^j)
  have h2 := LinearMap.finrank_range_add_finrank_ker (M^(Module.finrank K V))
  change Module.finrank K (im M j) + Module.finrank K (kern M j) = Module.finrank K V at h1
  rw [stabilized_kernel M hj] at h1
  change Module.finrank K (im M (Module.finrank K V)) +
    Module.finrank K (kern M (Module.finrank K V)) = Module.finrank K V at h2
  omega

theorem fitting_disjoint : Disjoint (kern M (Module.finrank K V)) (im M (Module.finrank K V)) := by
  let n := Module.finrank K V
  rw [disjoint_iff_inf_le]
  rintro x ⟨hx, y, hy⟩
  change x = 0
  change (M^n) x = 0 at hx
  change (M^n) y = x at hy
  have h : y ∈ kern M (n+n) := by
    change (M^(n+n)) y = 0
    rw [pow_add, mul_apply_eq_comp, hy, hx]
  rw [stabilized_kernel M (show n ≤ n+n by omega)] at h
  exact hy.symm.trans h

theorem fitting_split : IsCompl (kern M (Module.finrank K V)) (im M (Module.finrank K V)) := by
  let n := Module.finrank K V
  have hd := fitting_disjoint M
  refine ⟨hd, codisjoint_iff.mpr ?_⟩
  apply Submodule.eq_top_of_finrank_eq
  have h := Submodule.finrank_sup_add_finrank_inf_eq (kern M n) (im M n)
  rw [hd.eq_bot, finrank_bot, add_zero, add_comm] at h
  exact h.trans (LinearMap.finrank_range_add_finrank_ker (M^n))

omit [FiniteDimensional K V] in
theorem nilpotent_on_kernel {e : V} (he : e ∈ kern M (Module.finrank K V)) :
    (M^(Module.finrank K V)) e = 0 := he

omit [FiniteDimensional K V] in
theorem kernel_invariant {j : ℕ} {e : V} (he : e ∈ kern M j) : M e ∈ kern M j := by
  change (M^j) (M e) = 0
  change (M^j) e = 0 at he
  calc
    (M^j) (M e) = (M^(j+1)) e := by rw [pow_succ, mul_apply_eq_comp]
    _ = 0 := by rw [pow_succ', mul_apply_eq_comp, he, map_zero]

omit [FiniteDimensional K V] in
theorem image_invariant {x : V} (hx : x ∈ im M (Module.finrank K V)) :
    M x ∈ im M (Module.finrank K V) := by
  let n := Module.finrank K V
  obtain ⟨y,hy⟩ := hx
  apply range_step M n
  exact ⟨y, by rw [pow_succ', mul_apply_eq_comp, hy]⟩

def imageStep : im M (Module.finrank K V) → im M (Module.finrank K V) :=
  fun x => ⟨M x.val, image_invariant M x.property⟩

theorem image_step_bijective : Function.Bijective (imageStep M) := by
  let n := Module.finrank K V
  constructor
  · intro x y h
    have hxy : M x.val = M y.val := congrArg Subtype.val h
    have hm : M (x.val-y.val) = 0 := by rw [map_sub, hxy, sub_self]
    have hk : x.val-y.val ∈ kern M (n+1) := by
      change (M^(n+1)) (x.val-y.val) = 0
      rw [pow_succ, mul_apply_eq_comp, hm, map_zero]
    rw [← ker_plateau_at_dim M] at hk
    have hi := (im M n).sub_mem x.property y.property
    have hz : x.val-y.val = 0 := by
      have hn := (disjoint_iff_inf_le.mp (fitting_disjoint M)) (show x.val-y.val ∈ kern M n ⊓ im M n from ⟨hk,hi⟩)
      exact hn
    exact Subtype.ext (sub_eq_zero.mp hz)
  · intro x
    have hx : x.val ∈ im M (n+1) := by
      rw [stabilized_image M (show n ≤ n+1 by omega)]
      exact x.property
    obtain ⟨y,hy⟩ := hx
    refine ⟨⟨(M^n) y,⟨y,rfl⟩⟩,Subtype.ext ?_⟩
    change M ((M^n) y) = x.val
    rwa [pow_succ', mul_apply_eq_comp] at hy

theorem disappears_iff {e : V} :
    (∃ j : ℕ, (M^j) e = 0) ↔ e ∈ kern M (Module.finrank K V) := by
  constructor
  · rintro ⟨j,hj⟩
    by_cases h : j ≤ Module.finrank K V
    · exact ker_mono M h hj
    · have h1 : e ∈ kern M j := hj
      rwa [stabilized_kernel M (by omega)] at h1
  · intro h
    exact ⟨Module.finrank K V,h⟩

theorem disappears_count [Fintype K] [Finite V] :
    Nat.card {e : V // ∃ j : ℕ, (M^j) e = 0} =
      Fintype.card K ^ (Module.finrank K V - Module.finrank K (im M (Module.finrank K V))) := by
  classical
  let n := Module.finrank K V
  let := Fintype.ofFinite (kern M n)
  let ee : {e : V // ∃ j : ℕ, (M^j) e = 0} ≃ kern M n :=
    Equiv.subtypeEquivRight (fun _ => disappears_iff M)
  have h := LinearMap.finrank_range_add_finrank_ker (M^n)
  change Module.finrank K (im M n) + Module.finrank K (kern M n) = n at h
  have hk : Module.finrank K (kern M n) = n - Module.finrank K (im M n) := by omega
  rw [Nat.card_congr ee, Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := K), hk]

theorem eventually_nonzero_periodic [Finite V] {e : V}
    (he : e ∉ kern M (Module.finrank K V)) :
    ∃ i p : ℕ, 0 < p ∧ ∀ j : ℕ, (M^(i+j+p)) e = (M^(i+j)) e ∧ (M^(i+j)) e ≠ 0 := by
  let f (j : ℕ) := (M^j) e
  obtain ⟨i,k,hne,heq⟩ := Finite.exists_ne_map_eq_of_infinite f
  have aux : ∀ i k, i < k → f i = f k →
      ∃ i p : ℕ, 0 < p ∧ ∀ j : ℕ, (M^(i+j+p)) e = (M^(i+j)) e ∧ (M^(i+j)) e ≠ 0 := by
    intro i k hik hk
    refine ⟨i,k-i,by omega,?_⟩
    intro j
    have hidx : i+j+(k-i) = j+k := by omega
    have hind : i+j = j+i := by omega
    refine ⟨?_,fun h => he ((disappears_iff M).mp ⟨i+j,h⟩)⟩
    rw [hidx,hind]
    simp only [pow_add,mul_apply_eq_comp]
    exact congrArg (fun v => (M^j) v) hk.symm
  rcases lt_or_gt_of_ne hne with hi | hk
  · exact aux i k hi heq
  · exact aux k i hk heq.symm

omit [FiniteDimensional K V] in
theorem reversible_no_loss (hinj : Function.Injective M) {e : V} (he : e ≠ 0) (j : ℕ) :
    (M^j) e ≠ 0 := by
  induction j with
  | zero => simpa using he
  | succ j ih =>
    rw [pow_succ', mul_apply_eq_comp]
    intro h
    apply ih
    apply hinj
    simpa using h

end Fitting

section Ternary

abbrev F3 := ZMod 3
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
abbrev V3 (n : ℕ) := Fin n → F3

theorem ternary_loss_count {n : ℕ} (M : V3 n →ₗ[F3] V3 n) :
    Nat.card {e : V3 n // ∃ j : ℕ, (M^j) e = 0} =
      3 ^ (n - Module.finrank F3 ((M^n).range)) := by
  have hdim : Module.finrank F3 (V3 n) = n := by
    change Module.finrank F3 (Fin n → F3) = n
    rw [Module.finrank_pi, Fintype.card_fin]
  have hpow := congrArg (fun j : ℕ => Module.finrank F3 ↥(im M j)) hdim
  have hc := disappears_count M
  rw [ZMod.card, hpow, hdim] at hc
  exact hc

def diag : (F3 × F3) →ₗ[F3] (F3 × F3) where
  toFun x := (x.1,0)
  map_add' a b := by
    apply Prod.ext <;> simp
  map_smul' c x := by
    apply Prod.ext <;> simp

def exampleUpdate (x : F3 × F3) : F3 × F3 := diag x + (1,1)

theorem example_formula (x y : F3) : exampleUpdate (x,y) = (x+1,1) := by
  rfl

theorem example_vertical_collision (x y z : F3) (h : y ≠ z) :
    (x,y) ≠ (x,z) ∧ exampleUpdate (x,y) = exampleUpdate (x,z) := by
  exact ⟨fun he => h (congrArg Prod.snd he),rfl⟩

theorem example_three_cycle (x y : F3) :
    ((exampleUpdate^[3]) (x,y)).1 = x ∧
      ((exampleUpdate^[1]) (x,y)).1 ≠ x ∧
      ((exampleUpdate^[2]) (x,y)).1 ≠ x := by
  change ((x+1)+1)+1 = x ∧ x+1 ≠ x ∧ (x+1)+1 ≠ x
  have h3 : (1 : F3)+1+1 = 0 := by decide
  have h2 : (1 : F3)+1 ≠ 0 := by decide
  have h1 : (1 : F3) ≠ 0 := by decide
  constructor
  · simpa [add_assoc] using congrArg (fun t : F3 => x+t) h3
  · exact ⟨fun h => h1 (add_left_cancel (h.trans (add_zero x).symm)), fun h =>
      h2 (add_left_cancel ((add_assoc x 1 1).symm.trans (h.trans (add_zero x).symm)))⟩

theorem recover_example_with_witness (x y : F3) :
    ((exampleUpdate (x,y)).1 - 1,y) = (x,y) := by
  change (x+1-1,y) = (x,y)
  simp

end Ternary

#print axioms separation
#print axioms both_remain_locked
#print axioms stabilized_kernel
#print axioms stabilized_image
#print axioms fitting_split
#print axioms nilpotent_on_kernel
#print axioms kernel_invariant
#print axioms image_step_bijective
#print axioms disappears_iff
#print axioms ternary_loss_count
#print axioms eventually_nonzero_periodic
#print axioms reversible_no_loss
#print axioms example_formula
#print axioms example_vertical_collision
#print axioms example_three_cycle
#print axioms recover_example_with_witness

end SignalY.ManuscriptR130Stability


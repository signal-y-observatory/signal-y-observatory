import Green50PeriodKernel
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.FieldTheory.Finiteness
import Mathlib.Tactic.Ring
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Measure the quotient rather than losing density information at
projection. The last comparison takes the numerical Kneser growth
inequality as an explicit input, not as a Lean axiom or a proved
instance of Kneser's theorem. -/
namespace Green50ResidualDensity
open scoped Pointwise Classical
open Finset Module
local notation "K" => ZMod 2
local instance : Fact (Nat.Prime 2) := ⟨by decide⟩
variable {n : ℕ}
local notation "X" => Fin n → K

/-- Each original fiber can inject into its direction subspace
using the exact difference to one original member of that fiber. -/
theorem image_card_bound (A : Finset X) (W : Submodule K X)
    [Fintype W] [DecidableEq (X ⧸ W)] :
    A.card≤Fintype.card W*(A.image W.mkQ).card := by
  apply Finset.card_le_mul_card_image A (Fintype.card W)
  intro y hy
  obtain ⟨a,ha,hqa⟩ := mem_image.mp hy
  let S := A.filter (fun x=>W.mkQ x=y)
  let f : S → W := fun x => ⟨(x:X)-a,
    (Submodule.Quotient.eq W).mp ((mem_filter.mp x.property).2.trans hqa.symm)⟩
  have hi : Function.Injective f := by
    intro x z h
    apply Subtype.ext
    have hh := congrArg Subtype.val h
    change (x:X)-a=(z:X)-a at hh
    have hh2 := congrArg (fun p : X=>p+a) hh
    simpa only [sub_add_cancel] using hh2
  have hc := Fintype.card_le_of_injective f hi
  simpa only [Fintype.card_coe,S] using hc

/-- Exact ambient cardinality from the quotient and fiber ranks. -/
theorem quotient_card_product (W : Submodule K X)
    [Fintype W] [Fintype (X ⧸ W)] :
    Fintype.card X=Fintype.card W*Fintype.card (X ⧸ W) := by
  calc
    _ = Fintype.card K ^ finrank K X := Module.card_eq_pow_finrank
    _ = Fintype.card K ^ (finrank K W + finrank K (X ⧸ W)) := by
      rw [add_comm,W.finrank_quotient_add_finrank]
    _ = _ := by
      have hw : Fintype.card W=Fintype.card K ^ finrank K W := Module.card_eq_pow_finrank
      have hq : Fintype.card (X ⧸ W)=Fintype.card K ^ finrank K (X ⧸ W) := Module.card_eq_pow_finrank
      rw [pow_add,← hw,← hq]

/-- The projection of the original set has density at least the
original density. This does not require complete input fibers. -/
theorem quotient_density (A : Finset X) (W : Submodule K X)
    [Fintype W] [Fintype (X ⧸ W)] [DecidableEq (X ⧸ W)] :
    (A.card:ℝ)/(Fintype.card X:ℝ)≤
      ((A.image W.mkQ).card:ℝ)/(Fintype.card (X ⧸ W):ℝ) := by
  have hX : 0<(Fintype.card X:ℝ) := by exact_mod_cast Fintype.card_pos
  have hQ : 0<(Fintype.card (X ⧸ W):ℝ) := by exact_mod_cast Fintype.card_pos
  have hprod : (Fintype.card X:ℝ)=(Fintype.card W:ℝ)*(Fintype.card (X ⧸ W):ℝ) := by
    exact_mod_cast quotient_card_product W
  have hcard : (A.card:ℝ)≤(Fintype.card W:ℝ)*((A.image W.mkQ).card:ℝ) := by
    exact_mod_cast image_card_bound A W
  apply (div_le_div_iff₀ hX hQ).mpr
  rw [hprod]
  calc
    _ ≤ ((Fintype.card W:ℝ)*((A.image W.mkQ).card:ℝ))*(Fintype.card (X ⧸ W):ℝ) :=
      mul_le_mul_of_nonneg_right hcard hQ.le
    _ = _ := by ring

/-- Iterate the exact nine one-step growth inequalities. The
inequalities are what the aperiodic form of Kneser supplies; the
finite induction itself is checked here. -/
theorem tenfold_growth_budget {Y : Type*} [AddCommGroup Y] [Fintype Y]
    [DecidableEq Y] (B : Finset Y)
    (hstep : ∀ k : ℕ, 1≤k → k<10 →
      (k • B).card+B.card≤((k+1) • B).card+1) :
    10*B.card≤Fintype.card Y+9 := by
  have h : ∀ k : ℕ, k<10 → (k+1)*B.card≤((k+1) • B).card+k := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have hi := ih (by omega)
      have hs := hstep (k+1) (by omega) (by omega)
      change (k+1+1)*B.card≤((k+1+1) • B).card+(k+1)
      rw [Nat.add_mul,one_mul]
      omega
  have ht := h 9 (by decide)
  have hu := card_le_univ (s:=10 • B)
  change 10*B.card≤(10 • B).card+9 at ht
  exact ht.trans (Nat.add_le_add_right hu 9)

#print axioms tenfold_growth_budget

/-- Numerical consequence of aperiodic sumset growth. At density
at most 1/10 this inequality alone supplies no positive upper bound
on the quotient size. -/
theorem growth_ceiling (A : Finset X) (W : Submodule K X)
    [Fintype W] [Fintype (X ⧸ W)] [DecidableEq (X ⧸ W)]
    (hK : 10*(A.image W.mkQ).card≤Fintype.card (X ⧸ W)+9) :
    (10*((A.card:ℝ)/(Fintype.card X:ℝ))-1)*(Fintype.card (X ⧸ W):ℝ)≤9 := by
  let Q : ℝ := Fintype.card (X ⧸ W)
  let B : ℝ := (A.image W.mkQ).card
  let α : ℝ := (A.card:ℝ)/(Fintype.card X:ℝ)
  have hQ : 0<Q := by dsimp [Q]; exact_mod_cast Fintype.card_pos
  have hd : α≤B/Q := quotient_density A W
  have hh := (le_div_iff₀ hQ).mp hd
  have hk : 10*B≤Q+9 := by dsimp [B,Q]; exact_mod_cast hK
  change (10*α-1)*Q≤9
  nlinarith only [hh,hk]

/-- For the original density at least 1/5, the Kneser numerical
inequality limits the quotient to at most nine points, hence at most
three binary coordinates. No statement is made for small density. -/
theorem dense_codim_three (A : Finset X) (W : Submodule K X)
    [Fintype W] [Fintype (X ⧸ W)] [DecidableEq (X ⧸ W)]
    (hd : Fintype.card X≤5*A.card)
    (hK : 10*(A.image W.mkQ).card≤Fintype.card (X ⧸ W)+9) :
    finrank K (X ⧸ W)≤3 := by
  have hX : 0<(Fintype.card X:ℝ) := by exact_mod_cast Fintype.card_pos
  have hd' : (Fintype.card X:ℝ)≤5*(A.card:ℝ) := by exact_mod_cast hd
  have hα : 1/5≤(A.card:ℝ)/(Fintype.card X:ℝ) :=
    (le_div_iff₀ hX).mpr (by linarith)
  have hc := growth_ceiling A W hK
  have hQ : 0≤(Fintype.card (X ⧸ W):ℝ) := by positivity
  have hQ9 : (Fintype.card (X ⧸ W):ℝ)≤9 := by
    have h : 1≤10*((A.card:ℝ)/(Fintype.card X:ℝ))-1 := by linarith
    have hm := mul_le_mul_of_nonneg_right h hQ
    linarith only [hm,hc]
  have hcard : Fintype.card (X ⧸ W)≤9 := by exact_mod_cast hQ9
  have hpow : Fintype.card (X ⧸ W)=2^finrank K (X ⧸ W) := by
    calc
      _ = Fintype.card K ^ finrank K (X ⧸ W) := Module.card_eq_pow_finrank
      _ = _ := by rw [ZMod.card]
  rw [hpow] at hcard
  by_contra! hh
  have h16 : 16≤2^finrank K (X ⧸ W) := by
    have h := Nat.pow_le_pow_right (by decide : 0<2) (show 4≤finrank K (X ⧸ W) by omega)
    simpa using h
  omega

/-- The full period kernel of the original tenfold sumset has
complete fibers, and its projected tenfold sumset is aperiodic.
This is the setting where the external Kneser inequality applies. -/
theorem actual_residual_aperiodic (A : Finset X)
    (W : Submodule K X)
    (hW : W=Green50PeriodKernel.periods (10 • (A:Set X)))
    (t : X ⧸ W)
    (h : ∀ y, y∈10 • (W.mkQ '' (A:Set X)) ↔
      y+t∈10 • (W.mkQ '' (A:Set X))) : t=0 := by
  subst W
  apply Green50PeriodKernel.quotient_aperiodic
    (10 • (A:Set X)) t
  rw [Green50PeriodKernel.image_multiple]
  exact h

/-- The quantitative branch above yields an actual original
subspace, rather than only a quotient count, when the kernel is
chosen from the original tenfold sumset. -/
theorem dense_actual_flat (A : Finset X) (hA : A.Nonempty)
    (W : Submodule K X) [Fintype W] [Fintype (X ⧸ W)]
    [DecidableEq (X ⧸ W)]
    (hW : W=Green50PeriodKernel.periods (10 • (A:Set X)))
    (hd : Fintype.card X≤5*A.card)
    (hK : 10*(A.image W.mkQ).card≤Fintype.card (X ⧸ W)+9) :
    (∀ w∈W,w∈10 • (A:Set X)) ∧ finrank K (X ⧸ W)≤3 := by
  have h0eight := Green50PeriodKernel.zero_in_eight (show (A:Set X).Nonempty from hA)
  obtain ⟨a,ha⟩ := hA
  have h02 : (0:X)∈2 • (A:Set X) := by
    rw [two_nsmul]
    exact Set.mem_add.mpr ⟨a,ha,a,ha,Green50PeriodKernel.add_self_zero a⟩
  have h0 := Set.add_mem_add h0eight h02
  rw [zero_add,← add_nsmul] at h0
  refine ⟨?_,dense_codim_three A W hd hK⟩
  rw [hW]
  exact Green50PeriodKernel.period_in_set h0

#print axioms actual_residual_aperiodic
#print axioms dense_actual_flat
#print axioms image_card_bound
#print axioms quotient_card_product
#print axioms quotient_density
#print axioms growth_ceiling
#print axioms dense_codim_three
end Green50ResidualDensity

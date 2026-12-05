import SignalY.SecondCenterCoefficients

namespace SignalY.ExactResidueLift

open SignalY.SecondCenterCoefficients

/-- Divisibility is an exact equality witness on integer representatives. -/
def Lift (p : Int) (e h : Nat) (m x₀ b x : Int) : Prop :=
  p^h ∣ x-x₀ ∧ p^e ∣ m*x-b

def Correction (q a Δ t : Int) : Prop := q ∣ a*t-Δ

/-- Integer Bézout coefficients, computed by Euclidean recursion.
The second coefficient belongs to the original multiplier, not to a re-chosen representative. -/
def bezout (q a : Int) : Int × Int :=
  if ha : a = 0 then (if 0 ≤ q then 1 else -1, 0)
  else
    let r := bezout a (q % a)
    (r.2, r.1-r.2*(q/a))
termination_by a.natAbs
decreasing_by
  have hn := Int.emod_nonneg q ha
  have ht := Int.emod_lt q ha
  omega

private theorem bezout_correct (q a : Int) :
    q*(bezout q a).1 + a*(bezout q a).2 = (Int.gcd q a : Int) := by
  by_cases ha : a = 0
  · subst a
    by_cases hn : 0 ≤ q
    · simpa [bezout,hn] using Int.eq_natAbs_of_nonneg hn
    · have hh : q ≤ 0 := by omega
      have hq := Int.eq_neg_natAbs_of_nonpos hh
      have hneg : -q = (q.natAbs : Int) := by omega
      simpa [bezout,hn] using hneg
  · have ih := bezout_correct a (q % a)
    have hrs := Int.emod_add_ediv_mul q a
    have hg : Int.gcd q a = Int.gcd a (q % a) := by
      have he : q % a = q - (q/a)*a := by omega
      rw [he, Int.gcd_sub_mul_right_right, Int.gcd_comm q a]
    rw [bezout,dite_eq_right ha,hg]
    calc
      q * (bezout a (q % a)).2 + a * ((bezout a (q % a)).1 - (bezout a (q % a)).2 * (q / a))
          = a*(bezout a (q % a)).1 + (q-(q/a)*a)*(bezout a (q % a)).2 := by grind
      _ = _ := by
        rw [show q-(q/a)*a = q%a by omega]
        exact ih
termination_by a.natAbs
decreasing_by
  have hn := Int.emod_nonneg q ha
  have ht := Int.emod_lt q ha
  omega

/-- The gcd does not merely accept a discrepancy; it gives a computable
correction when the exact divisibility check succeeds. -/
def recover (q a Δ : Int) : Int :=
  (bezout q a).2 * (Δ / (Int.gcd q a : Int))

theorem recover_solves (q a Δ : Int) (h : (Int.gcd q a : Int) ∣ Δ) :
    Correction q a Δ (recover q a Δ) := by
  have he := Int.ediv_mul_cancel h
  have hb := bezout_correct q a
  unfold Correction recover
  refine ⟨-(bezout q a).1*(Δ / (Int.gcd q a : Int)),?_⟩
  grind

theorem correction_exists_iff_gcd (q a Δ : Int) :
    (∃ t, Correction q a Δ t) ↔ (Int.gcd q a : Int) ∣ Δ := by
  constructor
  · rintro ⟨t,ht⟩
    have hg1 := Int.gcd_dvd_left q a
    have hg2 := Int.dvd_mul_of_dvd_left (Int.gcd_dvd_right q a) (c := t)
    have hs := Int.dvd_sub hg2 (Int.dvd_trans hg1 ht)
    rwa [show a*t-(a*t-Δ) = Δ by omega] at hs
  · intro h
    exact ⟨recover q a Δ, recover_solves q a Δ h⟩

/-- The whole correction fiber, expressed as a translate of one kernel class. -/
theorem correction_fiber (q a Δ t₀ t : Int) (hq : q ≠ 0)
    (h₀ : Correction q a Δ t₀) :
    Correction q a Δ t ↔ q / (Int.gcd q a : Int) ∣ t-t₀ := by
  have hg : (Int.gcd q a : Int) ≠ 0 := by
    exact_mod_cast (Int.gcd_ne_zero_left (b := a) hq)
  have he : q = (Int.gcd q a : Int)*(q / (Int.gcd q a : Int)) := by
    exact (Int.mul_ediv_cancel' (Int.gcd_dvd_left q a)).symm
  have hdiff : Correction q a Δ t ↔ q ∣ a*(t-t₀) := by
    unfold Correction at *
    have he' : a*(t-t₀) = (a*t-Δ)-(a*t₀-Δ) := by rw [Int.mul_sub]; omega
    rw [he',Int.sub_eq_add_neg]
    exact (Int.dvd_add_left (Int.dvd_neg.mpr h₀)).symm
  rw [hdiff, ← Int.dvd_gcd_mul_iff_dvd_mul]
  constructor
  · intro h
    have h' : (Int.gcd q a : Int)*(q / (Int.gcd q a : Int)) ∣
        (Int.gcd q a : Int)*(t-t₀) := by rwa [← he]
    exact cancel_common_factor _ _ _ hg h'
  · intro h
    have h' := Int.mul_dvd_mul (Int.dvd_refl (Int.gcd q a : Int)) h
    rwa [← he] at h'

theorem lift_ordered_correction (p : Int) (e h : Nat) (m x₀ b t : Int) :
    Lift p e h m x₀ b (x₀+p^h*t) ↔ Correction (p^e) (m*p^h) (b-m*x₀) t := by
  unfold Lift Correction
  have hl : p^h ∣ x₀+p^h*t-x₀ := ⟨t, by omega⟩
  rw [and_iff_right hl, Int.mul_add, ← Int.mul_assoc]
  rw [show m*x₀+(m*p^h)*t-b = (m*p^h)*t-(b-m*x₀) by omega]

/-- Both directions of the affine lift obstruction, with no hypothesis that
the base is prime. The lower representative is fixed throughout. -/
theorem lift_exists_iff_gcd (p : Int) (e h : Nat) (m x₀ b : Int) :
    (∃ x, Lift p e h m x₀ b x) ↔ (Int.gcd (p^e) (m*p^h) : Int) ∣ b-m*x₀ := by
  rw [← correction_exists_iff_gcd]
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨t,ht⟩ := hx.1
    have he : x = x₀+p^h*t := by omega
    exact ⟨t, (lift_ordered_correction p e h m x₀ b t).mp (he ▸ hx)⟩
  · rintro ⟨t,ht⟩
    exact ⟨_, (lift_ordered_correction p e h m x₀ b t).mpr ht⟩

/-- Two correction witnesses encode the same upper residue precisely when
their difference is zero modulo the original correction modulus. -/
theorem same_lift_iff_same_correction (p : Int) (hp : p ≠ 0) (e h : Nat) (_he : h ≤ e)
    (x₀ t t' : Int) :
    p^e ∣ (x₀+p^h*t)-(x₀+p^h*t') ↔ p^(e-h) ∣ t-t' := by
  have he' : (x₀+p^h*t)-(x₀+p^h*t') = (t-t')*p^h := by
    rw [Int.sub_mul,Int.mul_comm t,Int.mul_comm t']
    omega
  rw [he', power_factor_threshold p _ hp e h]

/-- A witness for any lifted representative, with a bounded correction
parameter and the retained upper-residue relation. -/
theorem lift_has_canonical_parameter (p : Int) (hp : 0 < p) (e h : Nat) (he : h ≤ e)
    (m x₀ b x : Int) (hx : Lift p e h m x₀ b x) :
    ∃ t, 0 ≤ t ∧ t < p^(e-h) ∧ p^e ∣ x-(x₀+p^h*t) ∧
      Correction (p^e) (m*p^h) (b-m*x₀) t := by
  obtain ⟨v,hv⟩ := hx.1
  let t := v % p^(e-h)
  have hpos : 0 < p^(e-h) := Int.pow_pos hp
  have hrem : p^(e-h) ∣ v-t := Int.dvd_self_sub_emod
  have hrep : x = x₀+p^h*v := by omega
  have hhigh : p^e ∣ x-(x₀+p^h*t) := by
    rw [hrep]
    exact (same_lift_iff_same_correction p (by omega) e h he x₀ v t).mpr hrem
  refine ⟨t,Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ hpos,hhigh,?_⟩
  apply (lift_ordered_correction p e h m x₀ b t).mp
  refine ⟨⟨t, by omega⟩,?_⟩
  have hmul : p^e ∣ m*(x-(x₀+p^h*t)) := Int.dvd_mul_of_dvd_right hhigh
  have hfinal := Int.dvd_sub hx.2 hmul
  rw [Int.mul_sub] at hfinal
  rwa [show m*x-b-(m*x-m*(x₀+p^h*t)) = m*(x₀+p^h*t)-b by omega] at hfinal

theorem canonical_parameter_unique (p : Int) (hp : 0 < p) (e h : Nat) (he : h ≤ e)
    (x₀ t t' : Int) (h₁ : 0 ≤ t) (h₂ : t < p^(e-h))
    (h₃ : 0 ≤ t') (h₄ : t' < p^(e-h))
    (hh : p^e ∣ (x₀+p^h*t)-(x₀+p^h*t')) : t = t' := by
  have hb := (same_lift_iff_same_correction p (by omega) e h he x₀ t t').mp hh
  have hpos : 0 < p^(e-h) := Int.pow_pos hp
  have he := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hb (by omega)
  omega

/-- Normalize the computed Bézout correction, rather than replacing the
originating lower representative with a residue class. -/
def recoverCanonical (p : Int) (e h : Nat) (m x₀ b : Int) : Int :=
  recover (p^e) (m*p^h) (b-m*x₀) % p^(e-h)

theorem recover_canonical_lift (p : Int) (hp : 0 < p) (e h : Nat) (he : h ≤ e)
    (m x₀ b : Int) (hobs : (Int.gcd (p^e) (m*p^h) : Int) ∣ b-m*x₀) :
    let t := recoverCanonical p e h m x₀ b
    0 ≤ t ∧ t < p^(e-h) ∧ Lift p e h m x₀ b (x₀+p^h*t) := by
  let v := recover (p^e) (m*p^h) (b-m*x₀)
  let t := recoverCanonical p e h m x₀ b
  have hpos : 0 < p^(e-h) := Int.pow_pos hp
  have hne : p ≠ 0 := by omega
  have hv := (lift_ordered_correction p e h m x₀ b v).mpr (recover_solves _ _ _ hobs)
  have hhigh := (same_lift_iff_same_correction p hne e h he x₀ v t).mpr
    (Int.dvd_self_sub_emod (x := v) (m := p^(e-h)))
  change 0 ≤ t ∧ t < p^(e-h) ∧ Lift p e h m x₀ b (x₀+p^h*t)
  refine ⟨Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ hpos,⟨t,by omega⟩,?_⟩
  have hmul : p^e ∣ m*((x₀+p^h*v)-(x₀+p^h*t)) := Int.dvd_mul_of_dvd_right hhigh
  have hfinal := Int.dvd_sub hv.2 hmul
  rw [Int.mul_sub] at hfinal
  rwa [show m*(x₀+p^h*v)-b-(m*(x₀+p^h*v)-m*(x₀+p^h*t)) = m*(x₀+p^h*t)-b by omega] at hfinal

/-- Moving the lower anchor within its retained residue changes the
correction contravariantly; the exact reconstructed integer is unchanged. -/
theorem change_anchor_retains_lift (p : Int) (e h : Nat) (m x₀ b t z : Int) :
    (x₀+p^h*z)+p^h*(t-z) = x₀+p^h*t ∧
    (Correction (p^e) (m*p^h) (b-m*x₀) t ↔
    Correction (p^e) (m*p^h) (b-m*(x₀+p^h*z)) (t-z)) := by
  have he : (x₀+p^h*z)+p^h*(t-z) = x₀+p^h*t := by rw [Int.mul_sub]; omega
  refine ⟨he,?_⟩
  have ho := lift_ordered_correction p e h m (x₀+p^h*z) b (t-z)
  unfold Lift at ho
  rw [he] at ho
  have hlo : p^h ∣ x₀+p^h*t-(x₀+p^h*z) := ⟨t-z,by rw [Int.mul_sub]; omega⟩
  rw [and_iff_right hlo] at ho
  have hb := lift_ordered_correction p e h m x₀ b t
  unfold Lift at hb
  have hl : p^h ∣ x₀+p^h*t-x₀ := ⟨t,by omega⟩
  rw [and_iff_right hl] at hb
  exact hb.symm.trans ho

/-- Cap the filtration depth at e; the zero residue is handled by
divisibility, with no attempt to assign it an uncapped valuation. -/
theorem capped_factor (p m : Int) (e : Nat) :
    p^e ∣ m ∨ ∃ v u, v < e ∧ m = p^v*u ∧ ¬ p ∣ u := by
  induction e generalizing m with
  | zero => exact Or.inl (by simp)
  | succ e ih =>
    by_cases hm : p ∣ m
    · obtain ⟨a,ha⟩ := hm
      rcases ih a with h | ⟨v,u,hv,hu,hp⟩
      · obtain ⟨b,hb⟩ := h
        refine Or.inl ⟨b,?_⟩
        rw [ha,hb,Int.pow_succ]
        ac_rfl
      · refine Or.inr ⟨v+1,u,by omega,?_,hp⟩
        rw [ha,hu,Int.pow_succ]
        ac_rfl
    · exact Or.inr ⟨0,m,by omega,by simp,hm⟩

/-- A stamped power threshold for a retained unit part. -/
theorem power_gcd (p u : Int) (hp : 0 < p) (e k : Nat)
    (hu : Int.gcd p u = 1) : (Int.gcd (p^e) (p^k*u) : Int) = p^(min e k) := by
  by_cases hk : e ≤ k
  · rw [Nat.min_eq_left hk]
    apply Int.gcd_eq_left (Int.le_of_lt (Int.pow_pos hp))
    have hd := (power_factor_threshold p (1 : Int) (by omega) e k).mpr
      (by simp [Nat.sub_eq_zero_of_le hk])
    exact Int.dvd_mul_of_dvd_left (by simpa using hd)
  · have he : e = k+(e-k) := by omega
    have hdiv : p^e = p^k*p^(e-k) := (congrArg (fun n : Nat => p^n) he).trans (Int.pow_add ..)
    rw [Nat.min_eq_right (by omega),hdiv,Int.gcd_mul_left,
      Int.gcd_pow_left_of_gcd_eq_one (k := e-k) hu, Nat.mul_one,
      ← Int.eq_natAbs_of_nonneg (Int.le_of_lt (Int.pow_pos hp))]

/-- If p has no positive divisors other than 1 and p, a retained nonmultiple
of p is coprime to it. This supplies the prime premise without Mathlib. -/
theorem coprime_nonmultiple (p : Nat)
    (primeDiv : ∀ d : Nat, d ∣ p → d = 1 ∨ d = p) (u : Int)
    (hu : ¬ (p : Int) ∣ u) : Int.gcd (p : Int) u = 1 := by
  have hpd : Int.gcd (p : Int) u ∣ p := Int.ofNat_dvd.mp (Int.gcd_dvd_left (p : Int) u)
  rcases primeDiv _ hpd with h | h
  · exact h
  · have ht := Int.gcd_dvd_right (p : Int) u
    rw [h] at ht
    exact False.elim (hu ht)

/-- Section 7.319.4, prime-power form, with the capped valuation supplied
constructively (zero mod p^e takes the saturated case). The same divisor
also describes the difference between any two correction witnesses. -/
theorem prime_power_lift_threshold (p : Nat) (hp : 0 < p)
    (primeDiv : ∀ d : Nat, d ∣ p → d = 1 ∨ d = p)
    (e h : Nat) (m x₀ b : Int) :
    ∃ v, v ≤ e ∧ ((v = e ∧ (p : Int)^e ∣ m) ∨
      (v < e ∧ ∃ u, m = (p : Int)^v*u ∧ ¬ (p : Int) ∣ u)) ∧
      (Int.gcd ((p : Int)^e) (m*(p : Int)^h) : Int) = (p : Int)^(min e (h+v)) ∧
      ((∃ x, Lift (p : Int) e h m x₀ b x) ↔ (p : Int)^(min e (h+v)) ∣ b-m*x₀) := by
  have hp' : 0 < (p : Int) := by omega
  have eg := lift_exists_iff_gcd (p : Int) e h m x₀ b
  by_cases hd : (p : Int)^e ∣ m
  · have hg := Int.gcd_eq_left (Int.le_of_lt (Int.pow_pos hp' (m := e)))
      (Int.dvd_mul_of_dvd_left hd (c := (p : Int)^h))
    rw [hg] at eg
    have he : min e (h+e) = e := by omega
    exact ⟨e,Nat.le_refl _,Or.inl ⟨rfl,hd⟩,by simpa [he] using hg,by simpa [he] using eg⟩
  · rcases capped_factor (p : Int) m e with h | ⟨v,u,hv,hm,hu⟩
    · exact False.elim (hd h)
    · have hk := power_gcd (p : Int) u hp' e (h+v) (coprime_nonmultiple p primeDiv u hu)
      have he : m*(p : Int)^h = (p : Int)^(h+v)*u := by
        rw [hm,Int.pow_add]; ac_rfl
      rw [← he] at hk
      rw [hk] at eg
      exact ⟨v,by omega,Or.inr ⟨hv,u,hm,hu⟩,hk,eg⟩

#print axioms lift_exists_iff_gcd
#print axioms correction_fiber
#print axioms lift_has_canonical_parameter
#print axioms canonical_parameter_unique
#print axioms prime_power_lift_threshold
#print axioms recover_canonical_lift
#print axioms change_anchor_retains_lift
end SignalY.ExactResidueLift

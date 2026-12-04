import SignalY.ExactResidueLift

/-! Manuscript §7.319.3: exact scalar fibers on bounded integer representatives
of `ℤ / p^e ℤ`. The image and every admitted fiber are enumerated without
identifying different witnesses. -/
namespace SignalY.ExactMultiplicativeFibers
open ExactResidueLift

private theorem factor_pow (p : Int) (e v : Nat) (hv : v ≤ e) :
    p^e = p^(e-v)*p^v := by
  conv => lhs; rw [show e = e-v+v by omega]
  rw [Int.pow_add]

private theorem bounded_progression (s d o x : Int)
    (hs : 0 < s) (ho : 0 ≤ o) (hos : o < s) :
    (0 ≤ x ∧ x < s*d ∧ s ∣ x-o) ↔
    (∃ k : Int, 0 ≤ k ∧ k < d ∧ x = o+s*k) := by
  constructor
  · rintro ⟨hx, hxd, k, hk⟩
    have he : x = o+s*k := by omega
    refine ⟨k, ?_, ?_, he⟩
    · by_cases h : 0 ≤ k
      · exact h
      have ht := Int.mul_le_mul_of_nonneg_left (show k ≤ -1 by omega)
        (show 0 ≤ s by omega)
      simp at ht
      omega
    · by_cases h : k < d
      · exact h
      have ht := Int.mul_le_mul_of_nonneg_left (show d ≤ k by omega)
        (show 0 ≤ s by omega)
      omega
  · rintro ⟨k,hk,hkd,rfl⟩
    refine ⟨by have := Int.mul_nonneg (show 0 ≤ s by omega) hk; omega, ?_, ⟨k,by omega⟩⟩
    have ht := Int.mul_le_mul_of_nonneg_left (show k+1 ≤ d by omega)
      (show 0 ≤ s by omega)
    rw [Int.mul_add, Int.mul_one] at ht
    omega

/-- An ordered, bounded index belongs to the retained coset, not just to
an arbitrary list of representatives. This states an exact bijection with
`Fin d` by coverage and injectivity. -/
theorem index_bijection (s o : Int) (d : Nat) (hs : 0 < s)
    (ho : 0 ≤ o) (hos : o < s) :
    (∀ x : Int, (0 ≤ x ∧ x < s*(d : Int) ∧ s ∣ x-o) ↔
      ∃ k : Fin d, x = o+s*(k.val : Int)) ∧
    (∀ k l : Fin d, o+s*(k.val : Int) = o+s*(l.val : Int) → k = l) := by
  refine ⟨?_,?_⟩
  · intro x
    rw [bounded_progression s (d : Int) o x hs ho hos]
    constructor
    · rintro ⟨k,hk,hkd,he⟩
      refine ⟨⟨k.toNat, (Int.toNat_lt hk).mpr hkd⟩,?_⟩
      simpa [Int.toNat_of_nonneg hk] using he
    · rintro ⟨k,he⟩
      exact ⟨(k.val : Int), by omega, by exact_mod_cast k.isLt, he⟩
  · intro k l he
    have he' : s*(k.val : Int) = s*(l.val : Int) := by omega
    have hh := Int.eq_of_mul_eq_mul_left (show s ≠ 0 by omega) he'
    apply Fin.ext
    exact_mod_cast hh

/-- The capped exponent of the multiplier is supplied by the previously
checked exact-lift obstruction at lower precision zero. -/
theorem multiplier_depth (p : Nat) (hp : 1 < p)
    (primeDiv : ∀ d : Nat, d ∣ p → d = 1 ∨ d = p)
    (e : Nat) (m : Int) :
    ∃ v, v ≤ e ∧ ((v = e ∧ (p : Int)^e ∣ m) ∨
      (v < e ∧ ∃ u, m = (p : Int)^v*u ∧ ¬ (p : Int) ∣ u)) ∧
      (Int.gcd ((p : Int)^e) m : Int) = (p : Int)^v := by
  obtain ⟨v,hv,hm,hg,_⟩ := prime_power_lift_threshold p (by omega) primeDiv e 0 m 0 0
  exact ⟨v,hv,hm,by simpa [Nat.min_eq_right hv] using hg⟩

private theorem period (p : Int) (hp : 0 < p) (e v : Nat) (hv : v ≤ e) :
    p^e / p^v = p^(e-v) := by
  rw [factor_pow p e v hv, Int.mul_comm, Int.mul_ediv_cancel_left]
  exact Int.ne_of_gt (Int.pow_pos hp)

theorem kernel_iff (p : Int) (hp : 0 < p) (e v : Nat) (hv : v ≤ e) (m x : Int)
    (hg : (Int.gcd (p^e) m : Int) = p^v) :
    p^e ∣ m*x ↔ p^(e-v) ∣ x := by
  have h := correction_fiber (p^e) m 0 0 x (Int.ne_of_gt (Int.pow_pos hp))
    (by simp [Correction])
  rw [hg, period p hp e v hv] at h
  simpa [Correction] using h

/-- An exact invertible normal form for any admitted bounded fiber.
`r₀` is the unique solution on the smaller period, not the unique upper witness. -/
theorem fiber_index (p : Nat) (hp : 0 < p) (e v : Nat) (hv : v ≤ e) (m b : Int)
    (hg : (Int.gcd ((p : Int)^e) m : Int) = (p : Int)^v)
    (hb : (p : Int)^v ∣ b) :
    let q := (p : Int)^e
    let s := (p : Int)^(e-v)
    let r₀ := recover q m b % s
    0 ≤ r₀ ∧ r₀ < s ∧
    (∀ x : Int, (0 ≤ x ∧ x < q ∧ Correction q m b x) ↔
      ∃ k : Fin (p^v), x = r₀+s*(k.val : Int)) ∧
    (∀ k l : Fin (p^v), r₀+s*(k.val : Int) = r₀+s*(l.val : Int) → k = l) := by
  let P : Int := p
  have hP : 0 < P := by omega
  let q := P^e
  let s := P^(e-v)
  let r := recover q m b
  let o := r % s
  have hq : q ≠ 0 := Int.ne_of_gt (Int.pow_pos hP)
  have hs : 0 < s := Int.pow_pos hP
  have hr : Correction q m b r := recover_solves _ _ _ (by rwa [hg])
  have hf (x : Int) : Correction q m b x ↔ s ∣ x-r := by
    have hh := correction_fiber q m b r x hq hr
    rw [show (Int.gcd q m : Int) = P^v from hg, period P hP e v hv] at hh
    exact hh
  have hor : s ∣ o-r := by
    rw [show o-r = -(r - r%s) by dsimp [o]; omega]
    exact Int.dvd_neg.mpr Int.dvd_self_sub_emod
  have ho : Correction q m b o := (hf o).mpr hor
  have hcos (x : Int) : Correction q m b x ↔ s ∣ x-o := by
    have hh := correction_fiber q m b o x hq ho
    rw [show (Int.gcd q m : Int) = P^v from hg, period P hP e v hv] at hh
    exact hh
  have hnn := Int.emod_nonneg r (Int.ne_of_gt hs)
  have hlt := Int.emod_lt_of_pos r hs
  have hfac : q = s*(↑(p^v) : Int) := by simpa [P,q,s] using factor_pow P e v hv
  obtain ⟨hc,hi⟩ := index_bijection s o (p^v) hs hnn hlt
  refine ⟨hnn,hlt,?_,hi⟩
  intro x
  change (0 ≤ x ∧ x < q ∧ Correction q m b x) ↔ ∃ k : Fin (p^v), x = o+s*(k.val : Int)
  rw [hcos x, hfac]
  exact hc x

/-- The image on bounded residues is exactly the multiples of the stamped divisor. -/
theorem image_iff (p : Nat) (hp : 0 < p) (e v : Nat) (hv : v ≤ e) (m b : Int)
    (hg : (Int.gcd ((p : Int)^e) m : Int) = (p : Int)^v) :
    (∃ x : Int, 0 ≤ x ∧ x < (p : Int)^e ∧ Correction ((p : Int)^e) m b x)
      ↔ (p : Int)^v ∣ b := by
  constructor
  · rintro ⟨x,_,_,hx⟩
    have h := (correction_exists_iff_gcd _ _ _).mp ⟨x,hx⟩
    rwa [hg] at h
  · intro hb
    have ⟨_,_,hs,_⟩ := fiber_index p hp e v hv m b hg hb
    exact ⟨recover ((p : Int)^e) m b % (p : Int)^(e-v),
      (hs _).mpr ⟨⟨0, Nat.pow_pos hp⟩, by simp⟩⟩

/-- The image itself is indexed without duplication by exactly `p^(e-v)`
indices; membership uses a bounded output as well as a bounded source. -/
theorem image_index (p : Nat) (hp : 0 < p) (e v : Nat) (hv : v ≤ e) (m : Int)
    (hg : (Int.gcd ((p : Int)^e) m : Int) = (p : Int)^v) :
    (∀ b : Int, (0 ≤ b ∧ b < (p : Int)^e ∧
      (∃ x : Int, 0 ≤ x ∧ x < (p : Int)^e ∧ Correction ((p : Int)^e) m b x)) ↔
      ∃ k : Fin (p^(e-v)), b = (p : Int)^v*(k.val : Int)) ∧
    (∀ k l : Fin (p^(e-v)), (p : Int)^v*(k.val : Int) =
      (p : Int)^v*(l.val : Int) → k = l) := by
  let P : Int := p
  have hP : 0 < P := by omega
  have hfac : P^e = P^v*(↑(p^(e-v)) : Int) := by
    rw [factor_pow P e v hv,Int.mul_comm]
    simp [P]
  obtain ⟨hc,hi⟩ := index_bijection (P^v) 0 (p^(e-v)) (Int.pow_pos hP)
    (by omega) (Int.pow_pos hP)
  constructor
  · intro b
    rw [image_iff p hp e v hv m b hg]
    change (0 ≤ b ∧ b < P^e ∧ P^v ∣ b) ↔ _
    rw [hfac]
    simpa using hc b
  · simpa using hi

/-- Equality of observed products is exactly congruence modulo the kernel
period, the equivalence relation underlying the additive quotient-image map. -/
theorem same_observation_iff (p : Int) (hp : 0 < p) (e v : Nat) (hv : v ≤ e)
    (m x y : Int) (hg : (Int.gcd (p^e) m : Int) = p^v) :
    (m*x) % p^e = (m*y) % p^e ↔ p^(e-v) ∣ x-y := by
  rw [Int.emod_eq_emod_iff_emod_sub_eq_zero, ← Int.dvd_iff_emod_eq_zero,
    ← Int.mul_sub, kernel_iff p hp e v hv m (x-y) hg]

/-- Reducing to the unique representative of the kernel class leaves the
observed product unchanged. -/
theorem reduce_source (p : Int) (hp : 0 < p) (e v : Nat) (hv : v ≤ e) (m x : Int)
    (hg : (Int.gcd (p^e) m : Int) = p^v) :
    (m*(x % p^(e-v))) % p^e = (m*x) % p^e := by
  symm
  exact (same_observation_iff p hp e v hv m x (x % p^(e-v)) hg).mpr
    Int.dvd_self_sub_emod

/-- The observation of the quotient representative preserves addition.
This is an additive map, not a claim that multiplication by `m` preserves
the ring multiplication or unit. -/
theorem quotient_add (p : Int) (hp : 0 < p) (e v : Nat) (hv : v ≤ e) (m x y : Int)
    (hg : (Int.gcd (p^e) m : Int) = p^v) :
    (m*((x+y) % p^(e-v))) % p^e =
      (((m*x) % p^e)+((m*y) % p^e)) % p^e := by
  rw [reduce_source p hp e v hv m (x+y) hg, Int.mul_add, Int.add_emod]

/-- The additive quotient-image isomorphism on canonical representatives:
the forward map preserves addition and each bounded image point has exactly
one bounded representative on the kernel period. -/
theorem quotient_image_unique (p : Nat) (hp : 0 < p) (e v : Nat) (hv : v ≤ e)
    (m b : Int) (hg : (Int.gcd ((p : Int)^e) m : Int) = (p : Int)^v)
    (hb₁ : 0 ≤ b) (hb₂ : b < (p : Int)^e) (hdiv : (p : Int)^v ∣ b) :
    ∃ o : Int, 0 ≤ o ∧ o < (p : Int)^(e-v) ∧ (m*o) % (p : Int)^e = b ∧
      (∀ z : Int, 0 ≤ z → z < (p : Int)^(e-v) → (m*z) % (p : Int)^e = b → z = o) := by
  let P : Int := p
  have hp' : 0 < P := by omega
  obtain ⟨x,hx₁,hx₂,hx⟩ := (image_iff p hp e v hv m b hg).mpr hdiv
  have heq : (m*x) % P^e = b := by
    rw [← Int.emod_eq_of_lt hb₁ hb₂,
      Int.emod_eq_emod_iff_emod_sub_eq_zero, ← Int.dvd_iff_emod_eq_zero]
    exact hx
  let o := x % P^(e-v)
  have hs : 0 < P^(e-v) := Int.pow_pos hp'
  have hobs : (m*o) % P^e = b := (reduce_source P hp' e v hv m x hg).trans heq
  refine ⟨o,Int.emod_nonneg _ (Int.ne_of_gt hs),Int.emod_lt_of_pos _ hs,hobs,?_⟩
  intro z hz hzt hzo
  change z < P^(e-v) at hzt
  have hd := (same_observation_iff P hp' e v hv m z o hg).mp (hzo.trans hobs.symm)
  have h₁ : 0 ≤ o := Int.emod_nonneg _ (Int.ne_of_gt hs)
  have h₂ : o < P^(e-v) := Int.emod_lt_of_pos _ hs
  have hzero := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by omega)
  omega

#print axioms multiplier_depth
#print axioms kernel_iff
#print axioms fiber_index
#print axioms image_index
#print axioms same_observation_iff
#print axioms quotient_add
#print axioms quotient_image_unique
end SignalY.ExactMultiplicativeFibers

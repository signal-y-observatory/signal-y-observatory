import SignalY.NestedResidueProjection

/-! Manuscript §7.319.5, concrete inverse-system and signed recovery
statements. No claim of identification with an external p-adic library. -/
namespace SignalY.CompatibleSignedResidues
open NestedResidueProjection

private theorem mod_pos (p e : Nat) (hp : 0 < p) : 0 < modulus p e :=
  Int.pow_pos (by exact_mod_cast hp)

theorem emod_eq_iff_dvd (q x y : Int) : x % q = y % q ↔ q ∣ x-y := by
  rw [Int.emod_eq_emod_iff_emod_sub_eq_zero, Int.dvd_iff_emod_eq_zero]

/-- Shift the lower endpoint, normalize, then shift back. -/
def decodeSigned (q M b : Int) : Int := (b+M) % q - M

theorem decode_recovers (q M b r : Int) (hq : 2*M < q) (lo : -M ≤ r) (hi : r ≤ M)
    (H : r % q = b % q) : decodeSigned q M b = r := by
  have h₁ : (b+M) % q = (r+M) % q := by
    simp only [Int.add_emod b M q, Int.add_emod r M q, H]
  have h₂ : (r+M) % q = r+M := Int.emod_eq_of_lt (by omega) (by omega)
  unfold decodeSigned
  omega

theorem bounded_signed_unique (q M x y : Int) (hq : 2*M < q)
    (hx : -M ≤ x ∧ x ≤ M) (hy : -M ≤ y ∧ y ≤ M)
    (H : x % q = y % q) : x = y :=
  (decode_recovers q M y x hq hx.1 hx.2 H).symm.trans
    (decode_recovers q M y y hq hy.1 hy.2 rfl)

theorem finite_alias (q x : Int) (hq : 0 < q) : x+q ≠ x ∧ (x+q) % q = x % q := by
  refine ⟨by omega, (emod_eq_iff_dvd q (x+q) x).mpr ?_⟩
  rw [show x+q-x=q by omega]
  exact Int.dvd_refl q

/-- Recover the signed displacement from the two observed endpoint
residues, not from either endpoint alone. -/
theorem recover_displacement (q M A B : Int) (hq : 2*M < q)
    (H : -M ≤ B-A ∧ B-A ≤ M) :
    decodeSigned q M (B % q - A % q) = B-A := by
  exact decode_recovers q M _ _ hq H.1 H.2 (Int.sub_emod B A q)

/-- Coherent points are concrete compatible residue families, not
arbitrary identifications of an observation with an ordinary integer. -/
structure Coherent (p : Nat) (hp : 0 < p) where
  atDepth : (e : Nat) → Residue p e
  compatible : ∀ h e (he : h ≤ e), project hp he (atDepth e) = atDepth h

theorem coherent_ext {p : Nat} {hp : 0 < p} (x y : Coherent p hp)
    (H : ∀ e, x.atDepth e = y.atDepth e) : x = y := by
  cases x with
  | mk x hx =>
    cases y with
    | mk y hy =>
      have he : x = y := funext H
      subst y
      rfl

def ofInteger (p : Nat) (hp : 0 < p) (x : Int) : Coherent p hp where
  atDepth := fun e => encode p e hp x
  compatible := fun _ _ h => project_encode hp h x

def addFamily {p : Nat} {hp : 0 < p} (x y : Coherent p hp) : Coherent p hp where
  atDepth := fun e => add hp (x.atDepth e) (y.atDepth e)
  compatible := fun h e he => by
    rw [project_add, x.compatible h e he, y.compatible h e he]

def mulFamily {p : Nat} {hp : 0 < p} (x y : Coherent p hp) : Coherent p hp where
  atDepth := fun e => mul hp (x.atDepth e) (y.atDepth e)
  compatible := fun h e he => by
    rw [project_mul, x.compatible h e he, y.compatible h e he]

theorem integer_add (p : Nat) (hp : 0 < p) (x y : Int) :
    addFamily (ofInteger p hp x) (ofInteger p hp y) = ofInteger p hp (x+y) := by
  apply coherent_ext
  intro e
  exact add_encode p e hp x y

theorem integer_mul (p : Nat) (hp : 0 < p) (x y : Int) :
    mulFamily (ofInteger p hp x) (ofInteger p hp y) = ofInteger p hp (x*y) := by
  apply coherent_ext
  intro e
  exact mul_encode p e hp x y

private theorem depth_bound (p : Nat) (hp : 1 < p) (e : Nat) : e < p^e := by
  induction e with
  | zero => simp
  | succ e ih =>
    have he := Nat.mul_le_mul_right (p^e) (show 2 ≤ p by omega)
    rw [Nat.pow_succ, Nat.mul_comm (p^e) p]
    omega

/-- An explicit separating precision depending only on the displacement. -/
theorem integer_separation (p : Nat) (hp : 1 < p) (x y : Int)
    (H : x % modulus p (x-y).natAbs = y % modulus p (x-y).natAbs) : x = y := by
  have hd := (emod_eq_iff_dvd _ x y).mp H
  have hq : (modulus p (x-y).natAbs).natAbs = p^(x-y).natAbs := by
    simp [modulus]
  have hlt : (x-y).natAbs < (modulus p (x-y).natAbs).natAbs := by
    simpa only [hq] using depth_bound p hp (x-y).natAbs
  have hz := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd hlt
  omega

theorem integer_embedding_injective (p : Nat) (hp : 1 < p) (x y : Int)
    (H : ofInteger p (by omega) x = ofInteger p (by omega) y) : x = y := by
  apply integer_separation p hp
  exact congrArg (fun z : Coherent p (by omega) => (z.atDepth (x-y).natAbs).val) H

def nextDigit {p : Nat} {hp : 0 < p} (x : Coherent p hp) (e : Nat) : Int :=
  (x.atDepth (e+1)).val / modulus p e

theorem digit_step {p : Nat} {hp : 0 < p} (x : Coherent p hp) (e : Nat) :
    0 ≤ nextDigit x e ∧ nextDigit x e < (p : Int) ∧
    (x.atDepth (e+1)).val = (x.atDepth e).val + nextDigit x e * modulus p e := by
  have hn := mod_pos p e hp
  have h := x.compatible e (e+1) (Nat.le_succ e)
  have hr : (x.atDepth (e+1)).val % modulus p e = (x.atDepth e).val := congrArg Subtype.val h
  have hf : (x.atDepth (e+1)).val < modulus p (e+1) := (x.atDepth (e+1)).property.2
  have hm : modulus p (e+1) = (p : Int)*modulus p e := by
    simp only [modulus,Int.pow_succ]
    exact Int.mul_comm _ _
  have hbound : (x.atDepth (e+1)).val < (p : Int)*modulus p e := by
    calc
      _ < modulus p (e+1) := hf
      _ = _ := hm
  refine ⟨Int.ediv_nonneg (x.atDepth (e+1)).property.1 (by omega),
    Int.ediv_lt_of_lt_mul hn hbound,?_⟩
  have hh := Int.emod_add_ediv_mul (x.atDepth (e+1)).val (modulus p e)
  rw [hr] at hh
  exact hh.symm

theorem digits_determine_family {p : Nat} {hp : 0 < p} (x y : Coherent p hp)
    (H : ∀ e, nextDigit x e = nextDigit y e) : x = y := by
  apply coherent_ext
  intro e
  induction e with
  | zero =>
    have hx := (x.atDepth 0).property
    have hy := (y.atDepth 0).property
    simp only [modulus,Int.pow_zero] at hx hy
    apply Subtype.ext
    omega
  | succ e ih =>
    apply Subtype.ext
    rw [(digit_step x e).2.2, (digit_step y e).2.2, ih, H e]

/-- The ternary coherent word of all ones, whose exact affine value in
the inverse system satisfies `2x+1=0` at every finite level. -/
def ternaryOnesValue : Nat → Int
  | 0 => 0
  | e+1 => ternaryOnesValue e + modulus 3 e

private theorem ternaryOnes_relation (e : Nat) :
    0 ≤ ternaryOnesValue e ∧ 2*ternaryOnesValue e+1 = modulus 3 e := by
  induction e with
  | zero => simp [ternaryOnesValue,modulus]
  | succ e ih =>
    have h := mod_pos 3 e (by decide)
    have he : modulus 3 (e+1) = 3 * modulus 3 e := by
      simp only [modulus,Int.pow_succ]
      exact Int.mul_comm _ _
    simp only [ternaryOnesValue, he]
    omega

private def ternaryAt (e : Nat) : Residue 3 e :=
  ⟨ternaryOnesValue e, (ternaryOnes_relation e).1, by
    have hh := ternaryOnes_relation e
    omega⟩

private theorem ternary_step (e : Nat) :
    project (by decide : 0 < 3) (Nat.le_succ e) (ternaryAt (e+1)) = ternaryAt e := by
  apply Subtype.ext
  change (ternaryOnesValue e + modulus 3 e) % modulus 3 e = ternaryOnesValue e
  exact (finite_alias _ _ (mod_pos 3 e (by decide))).2.trans
    (Int.emod_eq_of_lt (ternaryAt e).property.1 (ternaryAt e).property.2)

def ternaryOnes : Coherent 3 (by decide) where
  atDepth := ternaryAt
  compatible := by
    intro h e he
    induction e with
    | zero =>
      have : h = 0 := by omega
      subst h
      exact project_id _ _
    | succ e ih =>
      by_cases hh : h = e+1
      · subst h
        exact project_id _ _
      · have hh' : h ≤ e := by omega
        rw [← project_comp (by decide : 0 < 3) (Nat.le_succ e) hh' (ternaryAt (e+1)),
          ternary_step]
        exact ih hh'

/-- Concrete non-surjectivity: the coherent ternary half of -1 is not the
residue family of any ordinary integer. -/
theorem ternary_ones_not_integer (x : Int) :
    ofInteger 3 (by decide) x ≠ ternaryOnes := by
  intro H
  have levels (e : Nat) : (2*x+1) % modulus 3 e = 0 % modulus 3 e := by
    have hx : x % modulus 3 e = ternaryOnesValue e :=
      congrArg (fun z : Coherent 3 (by decide) => (z.atDepth e).val) H
    have hx' : x % modulus 3 e = ternaryOnesValue e % modulus 3 e :=
      hx.trans (Int.emod_eq_of_lt (ternaryAt e).property.1 (ternaryAt e).property.2).symm
    have hmul : (2*x+1) % modulus 3 e =
        (2*ternaryOnesValue e+1) % modulus 3 e := by
      rw [Int.add_emod (2*x) 1,Int.add_emod (2*ternaryOnesValue e) 1,
        Int.mul_emod 2 x,Int.mul_emod 2 (ternaryOnesValue e), hx']
    rw [hmul, (ternaryOnes_relation e).2, Int.emod_self, Int.zero_emod]
  have hn := integer_separation 3 (by decide) (2*x+1) 0 (levels _)
  omega

#print axioms decode_recovers
#print axioms bounded_signed_unique
#print axioms recover_displacement
#print axioms integer_embedding_injective
#print axioms integer_add
#print axioms integer_mul
#print axioms digit_step
#print axioms digits_determine_family
#print axioms ternary_ones_not_integer
end SignalY.CompatibleSignedResidues

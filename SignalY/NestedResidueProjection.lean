import SignalY.ExactMultiplicativeFibers
import SignalY.MultiplicationCarryPrefix

/-! Manuscript §7.319.2. Carry-aware positional residues are modeled by
canonical representatives of integer classes. Projection reduces a class,
not a digitwise product or sum. -/
namespace SignalY.NestedResidueProjection

def modulus (p e : Nat) : Int := (p : Int)^e
def Residue (p e : Nat) := {x : Int // 0 ≤ x ∧ x < modulus p e}

private theorem positive (p e : Nat) (hp : 0 < p) : 0 < modulus p e := by
  exact Int.pow_pos (by exact_mod_cast hp)

theorem modulus_dvd {p h e : Nat} (he : h ≤ e) : modulus p h ∣ modulus p e := by
  refine ⟨modulus p (e-h), ?_⟩
  simp only [modulus]
  rw [← Int.pow_add, show h+(e-h) = e by omega]

def encode (p e : Nat) (hp : 0 < p) (x : Int) : Residue p e :=
  ⟨x % modulus p e, Int.emod_nonneg _ (Int.ne_of_gt (positive p e hp)),
    Int.emod_lt_of_pos _ (positive p e hp)⟩

theorem encode_val {p e : Nat} (hp : 0 < p) (x : Residue p e) :
    encode p e hp x.val = x := by
  apply Subtype.ext
  exact Int.emod_eq_of_lt x.property.1 x.property.2

def project {p e h : Nat} (hp : 0 < p) (_he : h ≤ e) (x : Residue p e) : Residue p h :=
  encode p h hp x.val

theorem project_encode {p e h : Nat} (hp : 0 < p) (he : h ≤ e) (x : Int) :
    project hp he (encode p e hp x) = encode p h hp x := by
  apply Subtype.ext
  exact Int.emod_emod_of_dvd x (modulus_dvd he)

theorem project_id {p e : Nat} (hp : 0 < p) (x : Residue p e) :
    project hp (Nat.le_refl e) x = x := encode_val hp x

theorem project_comp {p e h k : Nat} (hp : 0 < p) (he : h ≤ e) (hk : k ≤ h)
    (x : Residue p e) :
    project hp hk (project hp he x) = project hp (Nat.le_trans hk he) x :=
  project_encode hp hk x.val

def add {p e : Nat} (hp : 0 < p) (a b : Residue p e) : Residue p e :=
  encode p e hp (a.val+b.val)
def sub {p e : Nat} (hp : 0 < p) (a b : Residue p e) : Residue p e :=
  encode p e hp (a.val-b.val)
def mul {p e : Nat} (hp : 0 < p) (a b : Residue p e) : Residue p e :=
  encode p e hp (a.val*b.val)

theorem add_encode (p e : Nat) (hp : 0 < p) (a b : Int) :
    add hp (encode p e hp a) (encode p e hp b) = encode p e hp (a+b) := by
  apply Subtype.ext
  exact (Int.add_emod a b (modulus p e)).symm

theorem sub_encode (p e : Nat) (hp : 0 < p) (a b : Int) :
    sub hp (encode p e hp a) (encode p e hp b) = encode p e hp (a-b) := by
  apply Subtype.ext
  exact (Int.sub_emod a b (modulus p e)).symm

theorem mul_encode (p e : Nat) (hp : 0 < p) (a b : Int) :
    mul hp (encode p e hp a) (encode p e hp b) = encode p e hp (a*b) := by
  apply Subtype.ext
  exact (Int.mul_emod a b (modulus p e)).symm

theorem project_add {p e h : Nat} (hp : 0 < p) (he : h ≤ e) (a b : Residue p e) :
    project hp he (add hp a b) = add hp (project hp he a) (project hp he b) := by
  exact (project_encode hp he _).trans (add_encode p h hp a.val b.val).symm

theorem project_sub {p e h : Nat} (hp : 0 < p) (he : h ≤ e) (a b : Residue p e) :
    project hp he (sub hp a b) = sub hp (project hp he a) (project hp he b) := by
  exact (project_encode hp he _).trans (sub_encode p h hp a.val b.val).symm

theorem project_mul {p e h : Nat} (hp : 0 < p) (he : h ≤ e) (a b : Residue p e) :
    project hp he (mul hp a b) = mul hp (project hp he a) (project hp he b) := by
  exact (project_encode hp he _).trans (mul_encode p h hp a.val b.val).symm

theorem project_zero_one {p e h : Nat} (hp : 0 < p) (he : h ≤ e) :
    project hp he (encode p e hp 0) = encode p h hp 0 ∧
      project hp he (encode p e hp 1) = encode p h hp 1 :=
  ⟨project_encode hp he 0, project_encode hp he 1⟩

/-- Projecting the locked relation retains both the forward update and the
oriented difference. It makes no claim of recovering the original witness. -/
theorem affine_projection {p e h : Nat} (hp : 0 < p) (he : h ≤ e)
    (A B r : Residue p e) (H : B = add hp A r) :
    project hp he B = add hp (project hp he A) (project hp he r) ∧
      sub hp (project hp he B) (project hp he A) = project hp he r := by
  have hB := (congrArg (project hp he) H).trans (project_add hp he A r)
  refine ⟨hB,?_⟩
  change sub hp (project hp he B) (encode p h hp A.val) = encode p h hp r.val
  rw [hB]
  change sub hp (add hp (encode p h hp A.val) (encode p h hp r.val))
    (encode p h hp A.val) = encode p h hp r.val
  rw [add_encode, sub_encode, show A.val+r.val-A.val = r.val by omega]

theorem scalar_affine {p e : Nat} (hp : 0 < p) (A B r m : Residue p e)
    (H : B = add hp A r) :
    mul hp m B = add hp (mul hp m A) (mul hp m r) := by
  rw [H]
  have hm : encode p e hp m.val = m := encode_val hp m
  change mul hp m (encode p e hp (A.val+r.val)) =
    add hp (encode p e hp (m.val*A.val)) (encode p e hp (m.val*r.val))
  conv => lhs; rw [← hm, mul_encode]
  rw [add_encode,Int.mul_add]

theorem scalar_comp {p e : Nat} (hp : 0 < p) (m n r : Residue p e) :
    mul hp m (mul hp n r) = mul hp (mul hp m n) r := by
  change mul hp m (encode p e hp (n.val*r.val)) =
    mul hp (encode p e hp (m.val*n.val)) r
  conv => lhs; rw [← encode_val hp m, mul_encode]
  conv => rhs; rw [← encode_val hp r, mul_encode]
  rw [Int.mul_assoc]

/-- The exact subset of original residues compatible with one observed
product. This is inverse image, not a choice of an original. -/
def preimage {p e : Nat} (hp : 0 < p) (m b : Residue p e) (x : Residue p e) : Prop :=
  mul hp m x = b

theorem scalar_same_observation {p e v : Nat} (hp : 0 < p) (hv : v ≤ e)
    (m x y : Residue p e)
    (hg : (Int.gcd (modulus p e) m.val : Int) = modulus p v) :
    mul hp m x = mul hp m y ↔ modulus p (e-v) ∣ x.val-y.val := by
  have H := ExactMultiplicativeFibers.same_observation_iff (p : Int)
    (by exact_mod_cast hp) e v hv m.val x.val y.val hg
  constructor
  · intro h
    exact H.mp (congrArg Subtype.val h)
  · intro h
    exact Subtype.ext (H.mpr h)

theorem scalar_preimage_iff {p e v : Nat} (hp : 0 < p) (hv : v ≤ e)
    (m b x₀ x : Residue p e) (h₀ : preimage hp m b x₀)
    (hg : (Int.gcd (modulus p e) m.val : Int) = modulus p v) :
    preimage hp m b x ↔ modulus p (e-v) ∣ x.val-x₀.val := by
  unfold preimage at *
  rw [← h₀]
  exact scalar_same_observation hp hv m x x₀ hg

open MultiplicationCarryPrefix in
private theorem take_add_coeffs (h : Nat) (xs ys : List Nat) :
    (addCoeffs xs ys).take h = addCoeffs (xs.take h) (ys.take h) := by
  induction h generalizing xs ys with
  | zero => simp [addCoeffs]
  | succ h ih =>
    cases xs <;> cases ys <;> simp [addCoeffs, ih]

open MultiplicationCarryPrefix in
/-- Even the unnormalized recursive convolution prefix, before carrying,
requires no digits at or above the requested output precision. -/
theorem raw_convolution_prefix (h : Nat) (xs ys : List Nat) :
    (convolution xs ys).take h =
      (convolution (xs.take h) (ys.take h)).take h := by
  induction h generalizing xs ys with
  | zero => simp
  | succ h ih =>
    cases xs with
    | nil => simp [convolution]
    | cons a xs =>
      simp only [List.take_succ_cons, convolution, take_add_coeffs, List.map_take,
        List.take_take, Nat.min_self]
      rw [ih xs ys, ih (xs.take h) (ys.take (h+1))]
      simp [List.take_take, Nat.min_eq_left (Nat.le_succ h)]

open MultiplicationCarryPrefix in
/-- The normalized product's low prefix depends only on the retained
little-endian input prefixes. The right side does not multiply raw digits
coordinatewise. -/
theorem product_from_low_words (p h : Nat) (hp : 0 < p) (xs ys : List Nat) :
    weightedPrefix p (digit p (fun i => (convolution xs ys)[i]?.getD 0)) h =
      (eval p (xs.take h) * eval p (ys.take h)) % p^h := by
  rw [← convolution_low_digits p hp xs ys h]
  calc
    _ = (eval p xs % p^h * (eval p ys % p^h)) % p^h := Nat.mul_mod ..
    _ = (eval p (xs.take h) % p^h * (eval p (ys.take h) % p^h)) % p^h := by
      rw [eval_low_congruence p xs h, eval_low_congruence p ys h]
    _ = _ := (Nat.mul_mod ..).symm

#print axioms project_comp
#print axioms project_add
#print axioms project_mul
#print axioms project_zero_one
#print axioms affine_projection
#print axioms scalar_affine
#print axioms scalar_comp
#print axioms scalar_preimage_iff
#print axioms raw_convolution_prefix
#print axioms product_from_low_words
end SignalY.NestedResidueProjection

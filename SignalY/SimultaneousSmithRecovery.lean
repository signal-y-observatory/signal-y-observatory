import SignalY.CompatibleSignedResidues

/-! §7.320.1, recovery after a supplied Smith reduction. Active diagonal
coordinates, free columns, and zero rows are distinct. The theorem does
not construct a Smith normal form for an arbitrary integer matrix. -/
namespace SignalY.SimultaneousSmithRecovery
open NestedResidueProjection ExactMultiplicativeFibers ExactResidueLift

abbrev Vector (p e n : Nat) := Fin n → Residue p e
abbrev Coordinates (p e t tail : Nat) := Vector p e t × Vector p e tail

def diagonal {p e t f z : Nat} (hp : 0 < p) (d : Vector p e t)
    (x : Coordinates p e t f) : Coordinates p e t z :=
  (fun i => mul hp (d i) (x.1 i), fun _ => encode p e hp 0)

def Admitted {p e t z : Nat} (v : Fin t → Nat) (b : Coordinates p e t z) : Prop :=
  (∀ i, modulus p (v i) ∣ (b.1 i).val) ∧ (∀ j, (b.2 j).val = 0)

def Stamped {p e t : Nat} (d : Vector p e t) (v : Fin t → Nat) : Prop :=
  ∀ i, v i ≤ e ∧ (Int.gcd (modulus p e) (d i).val : Int) = modulus p (v i)

private theorem observed_eq_iff {p e : Nat} (hp : 0 < p) (m x b : Residue p e) :
    mul hp m x = b ↔ Correction (modulus p e) m.val b.val x.val := by
  have hb : b.val % modulus p e = b.val := Int.emod_eq_of_lt b.property.1 b.property.2
  constructor
  · intro H
    exact (CompatibleSignedResidues.emod_eq_iff_dvd _ _ _).mp
      ((congrArg Subtype.val H).trans hb.symm)
  · intro H
    exact Subtype.ext (((CompatibleSignedResidues.emod_eq_iff_dvd _ _ _).mpr H).trans hb)

private theorem observed_zero {p e : Nat} (hp : 0 < p) (b : Residue p e) :
    encode p e hp 0 = b ↔ b.val = 0 := by
  constructor
  · intro H
    have h := congrArg Subtype.val H
    exact h.symm.trans (Int.zero_emod _)
  · intro H
    apply Subtype.ext
    exact (Int.zero_emod _).trans H.symm

/-- The simultaneous test uses every active row and every extra, zero row. -/
theorem diagonal_admission {p e t f z : Nat} (hp : 0 < p) (d : Vector p e t)
    (v : Fin t → Nat) (hs : Stamped d v) (b : Coordinates p e t z) :
    (∃ x : Coordinates p e t f, diagonal hp d x = b) ↔ Admitted v b := by
  constructor
  · rintro ⟨x,H⟩
    refine ⟨?_,?_⟩
    · intro i
      have hi := congrArg (fun r : Coordinates p e t z => r.1 i) H
      exact (image_iff p hp e (v i) (hs i).1 _ _ (hs i).2).mp
        ⟨(x.1 i).val,(x.1 i).property.1,(x.1 i).property.2,
          (observed_eq_iff hp (d i) (x.1 i) (b.1 i)).mp hi⟩
    · intro j
      exact (observed_zero hp (b.2 j)).mp (congrArg (fun r : Coordinates p e t z => r.2 j) H)
  · intro hb
    let x : Vector p e t := fun i => encode p e hp
      (recover (modulus p e) (d i).val (b.1 i).val)
    refine ⟨(x,fun _ => encode p e hp 0),Prod.ext ?_ ?_⟩
    · funext i
      have hr : (Int.gcd (modulus p e) (d i).val : Int) ∣ (b.1 i).val :=
        (hs i).2.symm ▸ hb.1 i
      have H := recover_solves _ _ _ hr
      change mul hp (d i) (encode p e hp (recover (modulus p e) (d i).val (b.1 i).val)) = b.1 i
      rw [← encode_val hp (d i), mul_encode, encode_val hp (d i)]
      apply Subtype.ext
      exact ((CompatibleSignedResidues.emod_eq_iff_dvd _ _ _).mpr H).trans
        (Int.emod_eq_of_lt (b.1 i).property.1 (b.1 i).property.2)
    · funext j
      exact (observed_zero hp (b.2 j)).mpr (hb.2 j)

/-- Active indices navigate each scalar coset; free indices still range over
all residues. These are witnesses, not a single chosen output. -/
abbrev WitnessIndex (p e t f : Nat) (v : Fin t → Nat) :=
  ((i : Fin t) → Fin (p^(v i))) × (Fin f → Fin (p^e))

private def freeResidue (p e : Nat) (k : Fin (p^e)) : Residue p e :=
  ⟨k.val,by omega,by simpa [modulus] using (show (k.val : Int) < ((p^e : Nat) : Int) by exact_mod_cast k.isLt)⟩

private theorem free_index (p e : Nat) (x : Residue p e) :
    ∃ k : Fin (p^e), freeResidue p e k = x := by
  have hx : x.val < ((p^e : Nat) : Int) := by simpa [modulus] using x.property.2
  refine ⟨⟨x.val.toNat,(Int.toNat_lt x.property.1).mpr hx⟩,Subtype.ext ?_⟩
  exact Int.toNat_of_nonneg x.property.1

private theorem free_injective {p e : Nat} {k l : Fin (p^e)}
    (h : freeResidue p e k = freeResidue p e l) : k = l := by
  apply Fin.ext
  have h' : (k.val : Int) = (l.val : Int) := congrArg Subtype.val h
  exact_mod_cast h'

private def scalarOrigin (p e v : Nat) (m b : Int) : Int :=
  recover (modulus p e) m b % modulus p (e-v)

def readIndex {p e t f z : Nat} (hp : 0 < p) (d : Vector p e t)
    (v : Fin t → Nat) (hs : Stamped d v) (b : Coordinates p e t z)
    (hb : Admitted v b) (k : WitnessIndex p e t f v) : Coordinates p e t f := by
  refine (fun i => ?_, fun j => freeResidue p e (k.2 j))
  let r := scalarOrigin p e (v i) (d i).val (b.1 i).val + modulus p (e-v i)*(k.1 i).val
  have hf := (fiber_index p hp e (v i) (hs i).1 _ _ (hs i).2 (hb.1 i)).2.2.1
  have H := (hf r).mpr ⟨k.1 i,rfl⟩
  exact ⟨r,H.1,H.2.1⟩

theorem diagonal_index_solves {p e t f z : Nat} (hp : 0 < p) (d : Vector p e t)
    (v : Fin t → Nat) (hs : Stamped d v) (b : Coordinates p e t z)
    (hb : Admitted v b) (k : WitnessIndex p e t f v) :
    diagonal hp d (readIndex hp d v hs b hb k) = b := by
  apply Prod.ext
  · funext i
    apply (observed_eq_iff hp (d i) _ (b.1 i)).mpr
    exact ((fiber_index p hp e (v i) (hs i).1 _ _ (hs i).2 (hb.1 i)).2.2.1 _).mpr
      ⟨k.1 i,rfl⟩ |>.2.2
  · funext j
    exact (observed_zero hp (b.2 j)).mpr (hb.2 j)

theorem diagonal_index_covers {p e t f z : Nat} (hp : 0 < p) (d : Vector p e t)
    (v : Fin t → Nat) (hs : Stamped d v) (b : Coordinates p e t z)
    (hb : Admitted v b) (x : Coordinates p e t f) (H : diagonal hp d x = b) :
    ∃ k, readIndex hp d v hs b hb k = x := by
  have ha (i : Fin t) : ∃ k : Fin (p^(v i)),
      (x.1 i).val = scalarOrigin p e (v i) (d i).val (b.1 i).val + modulus p (e-v i)* k.val := by
    have hi := congrArg (fun r : Coordinates p e t z => r.1 i) H
    exact ((fiber_index p hp e (v i) (hs i).1 _ _ (hs i).2 (hb.1 i)).2.2.1 _).mp
      ⟨(x.1 i).property.1,(x.1 i).property.2,(observed_eq_iff hp (d i) (x.1 i) (b.1 i)).mp hi⟩
  let k₁ := fun i => Classical.choose (ha i)
  let k₂ := fun j => Classical.choose (free_index p e (x.2 j))
  refine ⟨(k₁,k₂),Prod.ext ?_ ?_⟩
  · funext i
    exact Subtype.ext (Classical.choose_spec (ha i)).symm
  · funext j
    exact Classical.choose_spec (free_index p e (x.2 j))

theorem diagonal_index_injective {p e t f z : Nat} (hp : 0 < p) (d : Vector p e t)
    (v : Fin t → Nat) (hs : Stamped d v) (b : Coordinates p e t z)
    (hb : Admitted v b) (k l : WitnessIndex p e t f v)
    (H : readIndex hp d v hs b hb k = readIndex hp d v hs b hb l) : k = l := by
  apply Prod.ext
  · funext i
    exact (fiber_index p hp e (v i) (hs i).1 _ _ (hs i).2 (hb.1 i)).2.2.2 _ _
      (congrArg (fun w : Coordinates p e t f => (w.1 i).val) H)
  · funext j
    exact free_injective (congrArg (fun w : Coordinates p e t f => w.2 j) H)

/-- An inverse pair is evidence that a coordinate change loses no witness. -/
structure Change (X Y : Type) where
  forward : X → Y
  backward : Y → X
  left : ∀ x, backward (forward x) = x
  right : ∀ y, forward (backward y) = y

theorem Change.injective {X Y : Type} (C : Change X Y) (x x' : X)
    (H : C.forward x = C.forward x') : x = x' := by
  simpa only [C.left] using congrArg C.backward H

/-- A verified action-level certificate at the chosen residue precision.
It retains the supplied row and column maps and their inverses. -/
structure Certificate {p e t f z : Nat} (hp : 0 < p) (d : Vector p e t)
    {X Y : Type} (M : X → Y) where
  row : Change Y (Coordinates p e t z)
  column : Change (Coordinates p e t f) X
  reduces : ∀ x, row.forward (M (column.forward x)) = diagonal hp d x

theorem original_admission {p e t f z : Nat} (hp : 0 < p) (d : Vector p e t)
    {X Y : Type} {M : X → Y} (C : Certificate (f := f) (z := z) hp d M)
    (v : Fin t → Nat) (hs : Stamped d v) (b : Y) :
    (∃ x, M x = b) ↔ Admitted v (C.row.forward b) := by
  rw [← diagonal_admission (f := f) hp d v hs (C.row.forward b)]
  constructor
  · rintro ⟨x,H⟩
    refine ⟨C.column.backward x,?_⟩
    rw [← C.reduces, C.column.right, H]
  · rintro ⟨x,H⟩
    exact ⟨C.column.forward x,C.row.injective _ _ ((C.reduces x).trans H)⟩

theorem original_index {p e t f z : Nat} (hp : 0 < p) (d : Vector p e t)
    {X Y : Type} {M : X → Y} (C : Certificate (f := f) (z := z) hp d M)
    (v : Fin t → Nat) (hs : Stamped d v) (b : Y)
    (hb : Admitted v (C.row.forward b)) :
    let rebuild := fun k : WitnessIndex p e t f v =>
      C.column.forward (readIndex hp d v hs (C.row.forward b) hb k)
    (∀ x, M x = b ↔ ∃ k, rebuild k = x) ∧
    (∀ k l, rebuild k = rebuild l → k = l) := by
  dsimp
  constructor
  · intro x
    constructor
    · intro H
      have h : diagonal hp d (C.column.backward x) = C.row.forward b := by
        rw [← C.reduces, C.column.right, H]
      obtain ⟨k,hk⟩ := diagonal_index_covers hp d v hs _ hb _ h
      exact ⟨k,(congrArg C.column.forward hk).trans (C.column.right x)⟩
    · rintro ⟨k,rfl⟩
      exact C.row.injective _ _
        ((C.reduces _).trans (diagonal_index_solves hp d v hs _ hb k))
  · intro k l H
    exact diagonal_index_injective hp d v hs _ hb k l (C.column.injective _ _ H)

private def productIndex (a b : Nat) (ha : 0 < a) :
    Change (Fin a × Fin b) (Fin (a*b)) where
  forward k := ⟨k.1.val + a*k.2.val, by
    have h := Nat.mul_le_mul_left a (show k.2.val+1 ≤ b by omega)
    rw [Nat.mul_add,Nat.mul_one] at h
    have hk := k.1.isLt
    omega⟩
  backward k := (⟨k.val % a,Nat.mod_lt _ ha⟩,⟨k.val / a,
    (Nat.div_lt_iff_lt_mul ha).mpr (by simpa only [Nat.mul_comm a b] using k.isLt)⟩)
  left k := by
    apply Prod.ext <;> apply Fin.ext
    · change (k.1.val+a*k.2.val)%a = k.1.val
      rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt k.1.isLt]
    · change (k.1.val+a*k.2.val)/a = k.2.val
      rw [Nat.add_mul_div_left _ _ ha,Nat.div_eq_of_lt k.1.isLt,Nat.zero_add]
  right k := Fin.ext (Nat.mod_add_div k.val a)

private def Change.thenDo {X Y Z : Type} (C : Change X Y) (D : Change Y Z) : Change X Z where
  forward x := D.forward (C.forward x)
  backward z := C.backward (D.backward z)
  left _ := by rw [D.left,C.left]
  right _ := by rw [C.right,D.right]

private def changePair {X Y U V : Type} (C : Change X Y) (D : Change U V) :
    Change (X × U) (Y × V) where
  forward x := (C.forward x.1,D.forward x.2)
  backward y := (C.backward y.1,D.backward y.2)
  left _ := Prod.ext (C.left _) (D.left _)
  right _ := Prod.ext (C.right _) (D.right _)

private def exponentCast (a b : Nat) (h : a = b) : Change (Fin a) (Fin b) where
  forward := Fin.cast h
  backward := Fin.cast h.symm
  left _ := rfl
  right _ := rfl

/-- Sum the active exponents in their retained order. -/
def depthSum : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n+1, v => v 0 + depthSum n (fun i => v i.succ)

private def splitIndex (p n : Nat) (v : Fin (n+1) → Nat) :
    Change ((i : Fin (n+1)) → Fin (p^v i))
      (Fin (p^v 0) × ((i : Fin n) → Fin (p^v i.succ))) where
  forward f := (f 0,fun i => f i.succ)
  backward k := Fin.cases k.1 k.2
  left f := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp
  right k := by
    apply Prod.ext
    · simp
    · funext i; simp

private def tupleIndex (p : Nat) (hp : 0 < p) :
    (n : Nat) → (v : Fin n → Nat) →
      Change ((i : Fin n) → Fin (p^v i)) (Fin (p^depthSum n v))
  | 0, _ =>
    { forward := fun _ => ⟨0,by simp [depthSum]⟩
      backward := fun _ i => Fin.elim0 i
      left := fun _ => funext (fun i => Fin.elim0 i)
      right := fun k => Fin.ext (by
        change 0 = k.val
        have h := k.isLt
        simp [depthSum] at h
        omega) }
  | n+1,v =>
    (splitIndex p n v).thenDo
      ((changePair
        ⟨id,id,fun _ => rfl,fun _ => rfl⟩
        (tupleIndex p hp n (fun i => v i.succ))).thenDo
        ((productIndex (p^v 0) (p^depthSum n (fun i => v i.succ)) (Nat.pow_pos hp)).thenDo
          (exponentCast _ _ (by rw [depthSum,Nat.pow_add]))))

private theorem constant_sum (e f : Nat) : depthSum f (fun _ => e) = e*f := by
  induction f with
  | zero => simp [depthSum]
  | succ f ih => rw [depthSum, ih, Nat.mul_succ, Nat.add_comm]

/-- The whole Cartesian parameter space has one exact ordinal index.
This gives the manuscript's product count without relying on an enumeration
of tuples or counting duplicate representatives. -/
def countedIndex (p e t f : Nat) (hp : 0 < p) (v : Fin t → Nat) :
    Change (WitnessIndex p e t f v) (Fin (p^(depthSum t v+e*f))) :=
  (changePair (tupleIndex p hp t v) (tupleIndex p hp f (fun _ => e))).thenDo
    ((productIndex _ _ (Nat.pow_pos hp)).thenDo
      (exponentCast _ _ (by rw [constant_sum,Nat.pow_add])))

theorem original_finite_count {p e t f z : Nat} (hp : 0 < p) (d : Vector p e t)
    {X Y : Type} {M : X → Y} (C : Certificate (f := f) (z := z) hp d M)
    (v : Fin t → Nat) (hs : Stamped d v) (b : Y) (hb : Admitted v (C.row.forward b)) :
    let rebuild := fun j : Fin (p^(depthSum t v+e*f)) =>
      C.column.forward (readIndex hp d v hs _ hb ((countedIndex p e t f hp v).backward j))
    (∀ x, M x = b ↔ ∃ j, rebuild j = x) ∧
      (∀ j l, rebuild j = rebuild l → j = l) := by
  let E := countedIndex p e t f hp v
  obtain ⟨cover,inject⟩ := original_index hp d C v hs b hb
  constructor
  · intro x
    constructor
    · intro H
      obtain ⟨k,hk⟩ := (cover x).mp H
      refine ⟨E.forward k,?_⟩
      change C.column.forward (readIndex hp d v hs _ hb (E.backward (E.forward k))) = x
      rw [E.left]
      exact hk
    · rintro ⟨j,hj⟩
      exact (cover x).mpr ⟨E.backward j,hj⟩
  · intro j l H
    have hh := inject (E.backward j) (E.backward l) H
    simpa only [E.right] using congrArg E.forward hh

/-- Obtain all the capped valuation stamps independently on the same prime-power
carrier. The certificate itself is not asked to supply separate choices of precision. -/
theorem prime_stamps {p e t : Nat} (hp : 1 < p)
    (primeDiv : ∀ a : Nat, a ∣ p → a = 1 ∨ a = p) (d : Vector p e t) :
    ∃ v : Fin t → Nat, Stamped d v := by
  have H (i : Fin t) := multiplier_depth p hp primeDiv e (d i).val
  refine ⟨fun i => Classical.choose (H i),?_⟩
  intro i
  have hh := Classical.choose_spec (H i)
  exact ⟨hh.1,hh.2.2⟩

/-- For a subtraction-preserving action, differences from a recovered
witness are exactly the kernel. The two finite counts then agree for
every nonempty translate. -/
theorem anchored_kernel {X Y : Type} (M : X → Y) (subX : X → X → X)
    (subY : Y → Y → Y) (zero : Y)
    (preserves : ∀ x y, M (subX x y) = subY (M x) (M y))
    (separates : ∀ u v, subY u v = zero ↔ u = v)
    (x x₀ : X) (b : Y) (h₀ : M x₀ = b) :
    M x = b ↔ M (subX x x₀) = zero := by
  rw [preserves,h₀,separates]

#print axioms original_admission
#print axioms original_index
#print axioms original_finite_count
#print axioms prime_stamps
#print axioms anchored_kernel
end SignalY.SimultaneousSmithRecovery

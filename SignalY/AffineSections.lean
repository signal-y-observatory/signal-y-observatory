import Std

/-! §7.320.3: a section locks one witness in each fiber; its defect is invisible
to the observation, but measures whether the witness choice preserves addition. -/
namespace SignalY.AffineSections

class Carrier (G : Type u) where
  z : G
  add : G → G → G
  neg : G → G
  assoc : ∀ a b c, add (add a b) c = add a (add b c)
  comm : ∀ a b, add a b = add b a
  rightZero : ∀ a, add a z = a
  rightInv : ∀ a, add a (neg a) = z

scoped infixl:65 " ⋆ₐ " => Carrier.add
scoped prefix:75 "∼" => Carrier.neg
open scoped SignalY.AffineSections

variable {C : Type u} {D : Type v} [Carrier C] [Carrier D]

local instance {G : Type u} [Carrier G] : Std.Associative (Carrier.add : G → G → G) :=
  ⟨Carrier.assoc⟩
local instance {G : Type u} [Carrier G] : Std.Commutative (Carrier.add : G → G → G) :=
  ⟨Carrier.comm⟩

private theorem recover {G : Type u} [Carrier G] (a b : G) :
    (a ⋆ₐ ∼b) ⋆ₐ b = a := by
  rw [Carrier.assoc, Carrier.comm (∼b) b, Carrier.rightInv, Carrier.rightZero]

private theorem append_cancel {G : Type u} [Carrier G] (a b : G) :
    (a ⋆ₐ b) ⋆ₐ ∼b = a := by
  rw [Carrier.assoc, Carrier.rightInv, Carrier.rightZero]

private theorem neg_unique {G : Type u} [Carrier G] {a b : G}
    (h : b ⋆ₐ a = Carrier.z) : b = ∼a := by
  rw [← append_cancel b a, h, Carrier.comm, Carrier.rightZero]

structure Observation (C : Type u) (D : Type v) [Carrier C] [Carrier D] where
  map : C → D
  mapZero : map Carrier.z = Carrier.z
  mapAdd : ∀ a b, map (a ⋆ₐ b) = map a ⋆ₐ map b

variable (f : Observation C D)

theorem map_neg (x : C) : f.map (∼x) = ∼(f.map x) := by
  apply neg_unique
  rw [← f.mapAdd, Carrier.comm (∼x) x, Carrier.rightInv, f.mapZero]

def Kernel := { x : C // f.map x = Carrier.z }
def Fiber (b : D) := { x : C // f.map x = b }

structure Section where
  lift : D → C
  lock : ∀ b, f.map (lift b) = b

theorem section_exists (h : ∀ b, ∃ x, f.map x = b) : Nonempty (Section f) :=
  ⟨⟨fun b => Classical.choose (h b), fun b => Classical.choose_spec (h b)⟩⟩

/-- Observations are restricted to values with an actual preimage. -/
def Image := { b : D // ∃ x, f.map x = b }

instance imageCarrier : Carrier (Image f) where
  z := ⟨Carrier.z, ⟨Carrier.z, f.mapZero⟩⟩
  add b c := ⟨b.val ⋆ₐ c.val, by
    obtain ⟨x, hx⟩ := b.property
    obtain ⟨y, hy⟩ := c.property
    exact ⟨x ⋆ₐ y, by rw [f.mapAdd, hx, hy]⟩⟩
  neg b := ⟨∼b.val, by
    obtain ⟨x, hx⟩ := b.property
    exact ⟨∼x, by rw [map_neg, hx]⟩⟩
  assoc b c d := Subtype.ext (Carrier.assoc b.val c.val d.val)
  comm b c := Subtype.ext (Carrier.comm b.val c.val)
  rightZero b := Subtype.ext (Carrier.rightZero b.val)
  rightInv b := Subtype.ext (Carrier.rightInv b.val)

def restrictToImage : Observation C (Image f) where
  map x := ⟨f.map x, ⟨x, rfl⟩⟩
  mapZero := Subtype.ext f.mapZero
  mapAdd x y := Subtype.ext (f.mapAdd x y)

theorem restrict_kernel_iff (x : C) :
    (restrictToImage f).map x = Carrier.z ↔ f.map x = Carrier.z :=
  ⟨congrArg Subtype.val, fun h => Subtype.ext h⟩

theorem image_section_exists : Nonempty (Section (restrictToImage f)) := by
  apply section_exists
  intro b
  obtain ⟨x, hx⟩ := b.property
  exact ⟨x, Subtype.ext hx⟩

variable (s : Section f)

def displacement {b : D} (x : Fiber f b) : Kernel f :=
  ⟨x.val ⋆ₐ ∼(s.lift b), by rw [f.mapAdd, map_neg, s.lock, x.property, Carrier.rightInv]⟩

def translate (b : D) (k : Kernel f) : Fiber f b :=
  ⟨k.val ⋆ₐ s.lift b, by rw [f.mapAdd, k.property, s.lock, Carrier.comm, Carrier.rightZero]⟩

theorem translate_displacement {b : D} (x : Fiber f b) :
    translate f s b (displacement f s x) = x :=
  Subtype.ext (recover x.val (s.lift b))

theorem displacement_translate (b : D) (k : Kernel f) :
    displacement f s (translate f s b k) = k :=
  Subtype.ext (append_cancel k.val (s.lift b))

def defect (b c : D) : Kernel f :=
  displacement f s (⟨s.lift b ⋆ₐ s.lift c, by rw [f.mapAdd, s.lock, s.lock]⟩ : Fiber f (b ⋆ₐ c))

theorem cocycle (b c d : D) :
    (defect f s b c).val ⋆ₐ (defect f s (b ⋆ₐ c) d).val =
    (defect f s c d).val ⋆ₐ (defect f s b (c ⋆ₐ d)).val := by
  change ((s.lift b ⋆ₐ s.lift c) ⋆ₐ ∼(s.lift (b ⋆ₐ c))) ⋆ₐ
      ((s.lift (b ⋆ₐ c) ⋆ₐ s.lift d) ⋆ₐ ∼(s.lift ((b ⋆ₐ c) ⋆ₐ d))) =
    ((s.lift c ⋆ₐ s.lift d) ⋆ₐ ∼(s.lift (c ⋆ₐ d))) ⋆ₐ
      ((s.lift b ⋆ₐ s.lift (c ⋆ₐ d)) ⋆ₐ ∼(s.lift (b ⋆ₐ (c ⋆ₐ d))))
  rw [Carrier.assoc b c d]
  calc
    _ = ((s.lift b ⋆ₐ s.lift c) ⋆ₐ s.lift d ⋆ₐ ∼(s.lift (b ⋆ₐ (c ⋆ₐ d)))) ⋆ₐ
        (s.lift (b ⋆ₐ c) ⋆ₐ ∼(s.lift (b ⋆ₐ c))) := by ac_rfl
    _ = ((s.lift b ⋆ₐ s.lift c) ⋆ₐ s.lift d ⋆ₐ ∼(s.lift (b ⋆ₐ (c ⋆ₐ d)))) ⋆ₐ
        (s.lift (c ⋆ₐ d) ⋆ₐ ∼(s.lift (c ⋆ₐ d))) := by
          rw [Carrier.rightInv, Carrier.rightInv]
    _ = _ := by ac_rfl

def correct (h : D → Kernel f) : Section f :=
  ⟨fun b => (translate f s b (h b)).val, fun b => (translate f s b (h b)).property⟩

def correctionFrom (t : Section f) (b : D) : Kernel f :=
  displacement f s (⟨t.lift b, t.lock b⟩ : Fiber f b)

theorem correctionFrom_recovers (t : Section f) (b : D) :
    (correct f s (correctionFrom f s t)).lift b = t.lift b :=
  recover (t.lift b) (s.lift b)

private theorem neg_add (x y : C) : ∼(x ⋆ₐ y) = ∼x ⋆ₐ ∼y := by
  symm
  apply neg_unique
  calc
    _ = (x ⋆ₐ ∼x) ⋆ₐ (y ⋆ₐ ∼y) := by ac_rfl
    _ = _ := by rw [Carrier.rightInv, Carrier.rightInv, Carrier.rightZero]

theorem change_defect (h : D → Kernel f) (b c : D) :
    (defect f (correct f s h) b c).val =
      (defect f s b c).val ⋆ₐ (h b).val ⋆ₐ (h c).val ⋆ₐ ∼((h (b ⋆ₐ c)).val) := by
  change ((h b).val ⋆ₐ s.lift b) ⋆ₐ ((h c).val ⋆ₐ s.lift c) ⋆ₐ
      ∼((h (b ⋆ₐ c)).val ⋆ₐ s.lift (b ⋆ₐ c)) =
    (s.lift b ⋆ₐ s.lift c ⋆ₐ ∼(s.lift (b ⋆ₐ c))) ⋆ₐ (h b).val ⋆ₐ (h c).val ⋆ₐ
      ∼((h (b ⋆ₐ c)).val)
  rw [neg_add]
  ac_rfl

def Additive : Prop := ∀ b c, s.lift (b ⋆ₐ c) = s.lift b ⋆ₐ s.lift c

theorem additive_iff_zero_defect :
    Additive f s ↔ ∀ b c, (defect f s b c).val = Carrier.z := by
  constructor
  · intro h b c
    change (s.lift b ⋆ₐ s.lift c) ⋆ₐ ∼(s.lift (b ⋆ₐ c)) = Carrier.z
    rw [h b c, Carrier.rightInv]
  · intro h b c
    have hh := congrArg (fun x => x ⋆ₐ s.lift (b ⋆ₐ c)) (h b c)
    change ((s.lift b ⋆ₐ s.lift c) ⋆ₐ ∼(s.lift (b ⋆ₐ c))) ⋆ₐ s.lift (b ⋆ₐ c) =
      Carrier.z ⋆ₐ s.lift (b ⋆ₐ c) at hh
    rw [recover, Carrier.comm Carrier.z, Carrier.rightZero] at hh
    exact hh.symm

theorem admits_additive_iff_can_cancel :
    (∃ t : Section f, Additive f t) ↔
      ∃ h : D → Kernel f, ∀ b c,
        (defect f s b c).val ⋆ₐ (h b).val ⋆ₐ (h c).val ⋆ₐ ∼((h (b ⋆ₐ c)).val) = Carrier.z := by
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨correctionFrom f s t, ?_⟩
    intro b c
    rw [← change_defect]
    change ((correct f s (correctionFrom f s t)).lift b ⋆ₐ
      (correct f s (correctionFrom f s t)).lift c) ⋆ₐ
      ∼((correct f s (correctionFrom f s t)).lift (b ⋆ₐ c)) = Carrier.z
    simp only [correctionFrom_recovers, ← ht b c, Carrier.rightInv]
  · rintro ⟨h, hh⟩
    exact ⟨correct f s h, (additive_iff_zero_defect f _).2
      (fun b c => (change_defect f s h b c).trans (hh b c))⟩

/-- No additive lift of reduction mod p from the p² carrier.
    The function u reads a representative, and repeats on its mod-p class. -/
theorem square_reduction_nonsplit (p : Nat) (hp : 1 < p) (u : Nat → Nat)
    (period : u p = u 0) (one : u 1 % p = 1)
    (add : ∀ x y, u (x + y) % (p*p) = (u x + u y) % (p*p)) : False := by
  have mpos : 0 < p*p := Nat.mul_pos (by omega) (by omega)
  have zero : u 0 % (p*p) = 0 := by
    have h := add 0 0
    simp only [Nat.zero_add] at h
    rw [Nat.add_mod] at h
    let a := u 0 % (p*p)
    change a = (a+a) % (p*p) at h
    have hb : a < p*p := Nat.mod_lt (u 0) mpos
    change a = 0
    by_cases hh : a+a < p*p
    · rw [Nat.mod_eq_of_lt hh] at h
      omega
    · rw [Nat.mod_eq_sub_mod (by omega : p*p ≤ a+a),
          Nat.mod_eq_of_lt (by omega : a+a-p*p < p*p)] at h
      omega
  have mul (n : Nat) : u n % (p*p) = (n * u 1) % (p*p) := by
    induction n with
    | zero => simpa using zero
    | succ n ih =>
      rw [add, Nat.add_mul, Nat.one_mul,
        Nat.add_mod (u n), ih, ← Nat.add_mod]
  have h := mul p
  rw [period, zero, Nat.mul_mod_mul_left, one, Nat.mul_one] at h
  omega

/-- Concrete quotient formulation: addition on a carrier of canonical residues. -/
theorem canonical_square_reduction_nonsplit (p : Nat) (hp : 1 < p)
    (s : Fin p → Fin (p*p))
    (lock : ∀ x, (s x).val % p = x.val)
    (add : ∀ x y, (s ⟨(x.val+y.val)%p, Nat.mod_lt _ (by omega)⟩).val =
      ((s x).val + (s y).val) % (p*p)) : False := by
  let u (x : Nat) := (s ⟨x%p, Nat.mod_lt _ (by omega)⟩).val
  apply square_reduction_nonsplit p hp u
  · simp [u, Nat.mod_self]
  · exact (lock _).trans (Nat.mod_eq_of_lt hp)
  · intro x y
    have ha := add ⟨x%p, Nat.mod_lt _ (by omega)⟩ ⟨y%p, Nat.mod_lt _ (by omega)⟩
    simp only at ha
    have hxy : (⟨(x%p + y%p)%p, Nat.mod_lt _ (by omega)⟩ : Fin p) =
        ⟨(x+y)%p, Nat.mod_lt _ (by omega)⟩ := Fin.ext (Nat.add_mod x y p).symm
    have he := congrArg (fun t => (s t).val) hxy
    exact (congrArg (fun n => n % (p*p)) (he.symm.trans ha)).trans (Nat.mod_mod _ _)

#print axioms image_section_exists
#print axioms translate_displacement
#print axioms cocycle
#print axioms admits_additive_iff_can_cancel
#print axioms canonical_square_reduction_nonsplit

end SignalY.AffineSections

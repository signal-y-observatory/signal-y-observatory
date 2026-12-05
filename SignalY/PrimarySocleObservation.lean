import SignalY.GlobalAffineFiber
import SignalY.NestedAffineFibers

/-! §7.322.1: faithful detection on elements killed by one step. -/
namespace SignalY.PrimarySocleObservation
open SignalY.AffineSections SignalY.GlobalAffineFiber
open scoped SignalY.AffineSections

variable {G : Type u} {D : Type v} [Carrier G] [Carrier D]

def multiple : Nat → G → G
  | 0, _ => Carrier.z
  | n+1, x => multiple n x ⋆ₐ x

theorem map_multiple (f : Observation G D) (n : Nat) (x : G) :
    f.map (multiple n x) = multiple n (f.map x) := by
  induction n with
  | zero => exact f.mapZero
  | succ n ih => rw [multiple, f.mapAdd, ih, multiple]

theorem multiple_zero (n : Nat) : multiple n (Carrier.z : G) = Carrier.z := by
  induction n with
  | zero => rfl
  | succ n ih => rw [multiple, ih, Carrier.rightZero]

def steps (p : Nat) : Nat → G → G
  | 0, x => x
  | k+1, x => steps p k (multiple p x)

def Primary (p : Nat) (G : Type u) [Carrier G] : Prop :=
  ∀ x : G, ∃ k, steps p k x = Carrier.z

def Socle (p : Nat) (x : G) := multiple p x = Carrier.z

/-- Keep the actual iterate in the subgroup, not just existence of an
unrelated element killed by p. -/
theorem terminal_witness (p k : Nat) (H : G → Prop)
    (closed : ∀ x, H x → H (multiple p x)) (x : G)
    (hx : H x) (nonzero : x ≠ Carrier.z) (killed : steps p k x = Carrier.z) :
    ∃ t, t < k ∧ H (steps p t x) ∧ steps p t x ≠ Carrier.z ∧ Socle p (steps p t x) := by
  induction k generalizing x with
  | zero => exact (nonzero killed).elim
  | succ k ih =>
    by_cases h : multiple p x = Carrier.z
    · exact ⟨0,Nat.zero_lt_succ _,hx,nonzero,h⟩
    · obtain ⟨t,hlt,hh,hn,hs⟩ := ih (multiple p x) (closed x hx) h killed
      exact ⟨t+1,Nat.succ_lt_succ hlt,hh,hn,hs⟩

theorem kernel_zero_iff_socle_zero (p : Nat) (hp : Primary p G) (f : Observation G D) :
    (∀ x, f.map x = Carrier.z → x = Carrier.z) ↔
    (∀ x, Socle p x → f.map x = Carrier.z → x = Carrier.z) := by
  refine ⟨fun h x _ => h x, fun h x hx => ?_⟩
  apply Classical.byContradiction
  intro hne
  obtain ⟨k,hk⟩ := hp x
  obtain ⟨t,_,ht,htne,hs⟩ := terminal_witness p k (fun x => f.map x = Carrier.z)
    (fun x h => by rw [map_multiple, h, multiple_zero]) x hx hne hk
  exact htne (h _ hs ht)

theorem injection_iff_trivial_kernel (f : Observation G D) :
    Function.Injective f.map ↔ ∀ x, f.map x = Carrier.z → x = Carrier.z := by
  refine ⟨fun h x hx => h (hx.trans f.mapZero.symm),?_⟩
  intro h a b hab
  have hh : f.map (a ⋆ₐ ∼b) = Carrier.z := by
    rw [f.mapAdd, map_neg, hab, Carrier.rightInv]
  have rebuild := NestedAffineFibers.diff_recovers a b
  change (a ⋆ₐ ∼b) ⋆ₐ b = a at rebuild
  rw [h _ hh, Carrier.comm Carrier.z b, Carrier.rightZero] at rebuild
  exact rebuild.symm

theorem injective_iff_socle_restriction (p : Nat) (hp : Primary p G) (f : Observation G D) :
    Function.Injective f.map ↔ Function.Injective (fun x : {x : G // Socle p x} => f.map x.val) := by
  constructor
  · intro h a b eq
    exact Subtype.ext (h eq)
  · intro h
    apply (injection_iff_trivial_kernel f).2
    apply (kernel_zero_iff_socle_zero p hp f).2
    intro x hs hx
    have hz : Socle p (Carrier.z : G) := multiple_zero p
    have he := h (a₁ := ⟨x,hs⟩) (a₂ := ⟨Carrier.z,hz⟩) (hx.trans f.mapZero.symm)
    exact congrArg Subtype.val he

theorem common_kernel_iff_socle {I : Type w} {T : I → Type v} [∀ i, Carrier (T i)]
    (p : Nat) (hp : Primary p G) (f : ∀ i, Observation G (T i)) :
    (∀ x, (∀ i, (f i).map x = Carrier.z) → x = Carrier.z) ↔
    (∀ x, Socle p x → (∀ i, (f i).map x = Carrier.z) → x = Carrier.z) := by
  simpa only [joint_kernel_iff] using kernel_zero_iff_socle_zero p hp (joint f)

@[instance_reducible] def cyclicCarrier (m : Nat) (hm : 0 < m) : Carrier (Fin m) where
  z := ⟨0,hm⟩
  add := (· + ·)
  neg x := ⟨(m-x.val)%m, Nat.mod_lt _ hm⟩
  assoc a b c := by
    apply Fin.ext
    simp only [Fin.val_add, Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
  comm a b := Fin.ext (by simp only [Fin.val_add, Nat.add_comm])
  rightZero x := Fin.ext (by simp [Fin.val_add, Nat.mod_eq_of_lt x.isLt])
  rightInv x := by
    apply Fin.ext
    change (x.val + (m-x.val)%m)%m = 0
    rw [Nat.add_mod_mod, Nat.add_sub_of_le (Nat.le_of_lt x.isLt), Nat.mod_self]

theorem cyclic_multiple (m : Nat) (hm : 0 < m) (n : Nat) (x : Fin m) :
    letI := cyclicCarrier m hm
    (multiple n x).val = n * x.val % m := by
  letI := cyclicCarrier m hm
  induction n with
  | zero => change 0 = 0 * x.val % m; simp
  | succ n ih =>
    change ((multiple n x).val + x.val) % m = (n+1)*x.val % m
    rw [ih, Nat.mod_add_mod, Nat.add_mul, Nat.one_mul]

theorem cyclic_steps (m : Nat) (hm : 0 < m) (p k : Nat) (x : Fin m) :
    letI := cyclicCarrier m hm
    (steps p k x).val = p^k * x.val % m := by
  letI := cyclicCarrier m hm
  induction k generalizing x with
  | zero => simp [steps, Nat.mod_eq_of_lt x.isLt]
  | succ k ih =>
    rw [steps, ih, cyclic_multiple, Nat.mul_mod_mod, ← Nat.mul_assoc, ← Nat.pow_succ]

def CoordinateSocle (p e : Nat) : Type :=
  {x : Fin (p^(e+1)) // (p * x.val) % (p^(e+1)) = 0}

/-- One terminal digit per cyclic coordinate, with a proved inverse. -/
def digitToSocle (p e : Nat) (hp : 0 < p) (d : Fin p) : CoordinateSocle p e := by
  have hbound : p^e * d.val < p^(e+1) := by
    rw [Nat.pow_succ]
    exact Nat.mul_lt_mul_of_pos_left d.isLt (Nat.pow_pos hp)
  refine ⟨⟨p^e*d.val,hbound⟩,?_⟩
  apply Nat.mod_eq_zero_of_dvd
  refine ⟨d.val,?_⟩
  change p * (p^e * d.val) = p^(e+1) * d.val
  rw [Nat.pow_succ']
  exact (Nat.mul_assoc _ _ _).symm

theorem digit_unique (p e : Nat) (hp : 0 < p) (x : CoordinateSocle p e) :
    ∃ d : Fin p, digitToSocle p e hp d = x ∧ ∀ d', digitToSocle p e hp d' = x → d' = d := by
  have cancel (z : Nat) (h : p^(e+1) ∣ p*z) : p^e ∣ z := by
    rwa [Nat.pow_succ', Nat.mul_dvd_mul_iff_left hp] at h
  obtain ⟨d,h⟩ := cancel _ (Nat.dvd_of_mod_eq_zero x.property)
  have hlt : d < p := by
    apply Nat.lt_of_mul_lt_mul_left (a := p^e)
    exact h ▸ (by simpa only [← Nat.pow_succ] using x.val.isLt)
  refine ⟨⟨d,hlt⟩,Subtype.ext (Fin.ext h.symm),?_⟩
  intro d' he
  apply Fin.ext
  have he' := congrArg (fun y : CoordinateSocle p e => y.val.val) he
  change p^e * d'.val = x.val.val at he'
  rw [h] at he'
  exact Nat.eq_of_mul_eq_mul_left (Nat.pow_pos hp) he'

theorem digit_add (p e : Nat) (hp : 0 < p) (a b : Fin p) :
    (digitToSocle p e hp (a+b)).val =
      (digitToSocle p e hp a).val + (digitToSocle p e hp b).val := by
  apply Fin.ext
  change p^e * ((a.val+b.val)%p) = (p^e*a.val+p^e*b.val) % p^(e+1)
  rw [← Nat.mul_add, Nat.pow_succ, Nat.mul_mod_mul_left]

abbrev PrimaryProduct (p q : Nat) (e : Fin q → Nat) := (i : Fin q) → Fin (p^(e i+1))

@[instance_reducible] def productCarrier (p q : Nat) (e : Fin q → Nat) (hp : 0 < p) :
    Carrier (PrimaryProduct p q e) :=
  @bundleCarrier (Fin q) _ (fun i => cyclicCarrier (p^(e i+1)) (Nat.pow_pos hp))

theorem product_multiple (p q : Nat) (e : Fin q → Nat) (hp : 0 < p)
    (n : Nat) (x : PrimaryProduct p q e) (i : Fin q) :
    letI := productCarrier p q e hp
    (multiple n x i).val = n*(x i).val % p^(e i+1) := by
  letI := productCarrier p q e hp
  induction n with
  | zero => change 0 = 0 * (x i).val % _; simp
  | succ n ih =>
    change ((multiple n x i).val + (x i).val) % _ = (n+1)*(x i).val % _
    rw [ih, Nat.mod_add_mod, Nat.add_mul, Nat.one_mul]

theorem product_steps (p q : Nat) (e : Fin q → Nat) (hp : 0 < p)
    (k : Nat) (x : PrimaryProduct p q e) (i : Fin q) :
    letI := productCarrier p q e hp
    (steps p k x i).val = p^k * (x i).val % p^(e i+1) := by
  letI := productCarrier p q e hp
  induction k generalizing x with
  | zero => simp [steps, Nat.mod_eq_of_lt (x i).isLt]
  | succ k ih =>
    rw [steps, ih, product_multiple, Nat.mul_mod_mod, ← Nat.mul_assoc, ← Nat.pow_succ]

private theorem le_sum_mem (a : Nat) (xs : List Nat) (h : a ∈ xs) : a ≤ xs.sum := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl | ht
    · simp
    · have le := ih ht
      simp only [List.sum_cons]
      omega

theorem mixed_product_is_primary (p q : Nat) (e : Fin q → Nat) (hp : 0 < p) :
    letI := productCarrier p q e hp
    Primary p (PrimaryProduct p q e) := by
  letI := productCarrier p q e hp
  intro x
  let powers := List.ofFn (fun i => e i+1)
  refine ⟨powers.sum, ?_⟩
  funext i
  apply Fin.ext
  change (steps p powers.sum x i).val = 0
  rw [product_steps]
  apply Nat.mod_eq_zero_of_dvd
  have h := le_sum_mem (e i+1) powers (List.mem_ofFn.mpr ⟨i,rfl⟩)
  exact Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow p h) _

def mixedDigits (p q : Nat) (e : Fin q → Nat) (hp : 0 < p) (d : Fin q → Fin p) :
    PrimaryProduct p q e := fun i => (digitToSocle p (e i) hp (d i)).val

theorem mixed_socle_digits (p q : Nat) (e : Fin q → Nat) (hp : 0 < p)
    (x : PrimaryProduct p q e) :
    letI := productCarrier p q e hp
    Socle p x ↔ ∃ d, mixedDigits p q e hp d = x ∧
      ∀ d', mixedDigits p q e hp d' = x → d' = d := by
  letI := productCarrier p q e hp
  constructor
  · intro hx
    have term (i : Fin q) : (p * (x i).val) % p^(e i+1) = 0 := by
      rw [← product_multiple p q e hp]
      exact congrArg (fun y : PrimaryProduct p q e => (y i).val) hx
    let d (i : Fin q) := Classical.choose (digit_unique p (e i) hp ⟨x i,term i⟩)
    have spec (i : Fin q) := Classical.choose_spec (digit_unique p (e i) hp ⟨x i,term i⟩)
    refine ⟨d,funext (fun i => congrArg Subtype.val (spec i).1),?_⟩
    intro d' h
    funext i
    exact (spec i).2 _ (Subtype.ext (congrFun h i))
  · rintro ⟨d,rfl,_⟩
    funext i
    apply Fin.ext
    change (multiple p (mixedDigits p q e hp d) i).val = 0
    rw [product_multiple]
    exact (digitToSocle p (e i) hp (d i)).property

theorem mixed_observation_is_faithful_iff
    (p q : Nat) (e : Fin q → Nat) (hp : 0 < p)
    (f : @Observation (PrimaryProduct p q e) D (productCarrier p q e hp) _) :
    letI := productCarrier p q e hp
    Function.Injective f.map ↔ Function.Injective (fun d => f.map (mixedDigits p q e hp d)) := by
  letI := productCarrier p q e hp
  constructor
  · intro h d d' he
    have hx := h he
    have hs : Socle p (mixedDigits p q e hp d) := by
      funext i
      apply Fin.ext
      change (multiple p (mixedDigits p q e hp d) i).val = 0
      rw [product_multiple]
      exact (digitToSocle p (e i) hp (d i)).property
    obtain ⟨d₀,_,huniq⟩ := (mixed_socle_digits p q e hp _).1 hs
    exact (huniq d rfl).trans (huniq d' hx.symm).symm
  · intro h
    apply (injective_iff_socle_restriction p (mixed_product_is_primary p q e hp) f).2
    intro a b he
    obtain ⟨d,ha,_⟩ := (mixed_socle_digits p q e hp a.val).1 a.property
    obtain ⟨d',hb,_⟩ := (mixed_socle_digits p q e hp b.val).1 b.property
    have hd : d = d' := h ((congrArg f.map ha).trans (he.trans (congrArg f.map hb).symm))
    exact Subtype.ext (ha.symm.trans ((congrArg (mixedDigits p q e hp) hd).trans hb))

#print axioms terminal_witness
#print axioms injective_iff_socle_restriction
#print axioms common_kernel_iff_socle
#print axioms cyclic_steps
#print axioms digit_add
#print axioms mixed_product_is_primary
#print axioms mixed_socle_digits
#print axioms mixed_observation_is_faithful_iff

end SignalY.PrimarySocleObservation

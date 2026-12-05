import SignalY.SocleAutomorphismLift

/-! §7.323.2: exact coefficient carriers and the additive fibre of a socle action. -/
namespace SignalY.InvisibleEndomorphisms
open SignalY.AffineSections SignalY.NestedAffineFibers
open SignalY.PrimarySocleObservation SignalY.PrimaryHeightFiltration
open SignalY.SocleAutomorphismLift SignalY.PrivateTerminalDirections
open scoped SignalY.AffineSections

def threshold (a b : Nat) := a-b
def freeDigits (a b : Nat) := min a b

theorem exponent_split (a b : Nat) : threshold a b + freeDigits a b = a := by
  unfold threshold freeDigits
  omega

theorem power_annihilation_iff (p a b x : Nat) (hp : 0 < p) :
    p^a ∣ x * p^b ↔ p^(threshold a b) ∣ x := by
  by_cases h : a ≤ b
  · have h₁ := Nat.dvd_trans (Nat.pow_dvd_pow p h) (Nat.dvd_mul_left (p^b) x)
    simp [h₁,threshold,Nat.sub_eq_zero_of_le h]
  · have eq : p^a = p^b*p^(a-b) := by rw [← Nat.pow_add,show b+(a-b)=a by omega]
    rw [eq,Nat.mul_comm x, Nat.mul_dvd_mul_iff_left (Nat.pow_pos hp)]
    rfl

def encodeEntry (p a b : Nat) (hp : 0 < p) (r : Fin (p^(freeDigits a b))) :
    Fin (p^a) := ⟨p^(threshold a b)*r.val,by
  have lt := Nat.mul_lt_mul_of_pos_left r.isLt (Nat.pow_pos (n := threshold a b) hp)
  rwa [← Nat.pow_add,exponent_split] at lt⟩

theorem invisible_entry_unique (p a b : Nat) (hp : 0 < p) (x : Fin (p^a)) :
    p^a ∣ x.val*p^b ↔
      ∃ r, encodeEntry p a b hp r = x ∧ ∀ s, encodeEntry p a b hp s = x → s = r := by
  rw [power_annihilation_iff p a b x.val hp]
  constructor
  · rintro ⟨k,hk⟩
    have lt : k < p^(freeDigits a b) := by
      apply Nat.lt_of_mul_lt_mul_left (a := p^(threshold a b))
      rw [← hk,← Nat.pow_add,exponent_split]
      exact x.isLt
    refine ⟨⟨k,lt⟩,Fin.ext hk.symm,?_⟩
    intro r he
    apply Fin.ext
    have eq := congrArg Fin.val he
    change p^(threshold a b)*r.val = x.val at eq
    rw [hk] at eq
    exact Nat.eq_of_mul_eq_mul_left (Nat.pow_pos hp) eq
  · rintro ⟨r,rfl,_⟩
    exact Nat.dvd_mul_right _ _

abbrev Entries (p q : Nat) (e : Fin q → Nat) := (i : Fin q) → Fin q → Fin (p^(e i+1))
def Valid {p q : Nat} {e : Fin q → Nat} (c : Entries p q e) :=
    ∀ i j, p^(e i+1) ∣ (c i j).val*p^(e j+1)
def VanishEntries {p q : Nat} {e : Fin q → Nat} (c : Entries p q e) :=
    ∀ i j, p^(e i+1) ∣ (c i j).val*p^(e j)
abbrev Parameters (p q : Nat) (e : Fin q → Nat) :=
    (i j : Fin q) → Fin (p^(freeDigits (e i+1) (e j)))

def packEntries (p q : Nat) (e : Fin q → Nat) (hp : 0 < p) (k : Parameters p q e) :
    Entries p q e := fun i j => encodeEntry p (e i+1) (e j) hp (k i j)

theorem independent_entry_parameters (p q : Nat) (e : Fin q → Nat) (hp : 0 < p)
    (c : Entries p q e) :
    VanishEntries c ↔ ∃ k, packEntries p q e hp k = c ∧
      ∀ l, packEntries p q e hp l = c → l = k := by
  constructor
  · intro h
    have hh (i j : Fin q) := (invisible_entry_unique p (e i+1) (e j) hp (c i j)).1 (h i j)
    let k (i j : Fin q) := Classical.choose (hh i j)
    have spec (i j : Fin q) := Classical.choose_spec (hh i j)
    refine ⟨k,funext (fun i => funext (fun j => (spec i j).1)),?_⟩
    intro l he
    funext i j
    exact (spec i j).2 _ (congrFun (congrFun he i) j)
  · rintro ⟨k,rfl,_⟩ i j
    apply (power_annihilation_iff p (e i+1) (e j) _ hp).2
    exact Nat.dvd_mul_right _ _

theorem invisible_entries_valid {p q : Nat} {e : Fin q → Nat} (c : Entries p q e)
    (h : VanishEntries c) : Valid c := by
  intro i j
  rw [show p^(e j+1) = p^(e j)*p from Nat.pow_succ p (e j),← Nat.mul_assoc]
  exact Nat.dvd_mul_right_of_dvd (h i j) _

def matrixAction (p q : Nat) (e : Fin q → Nat) (hp : 0 < p) (c : Entries p q e)
    (x : PrimaryProduct p q e) : PrimaryProduct p q e :=
  fun i => ⟨rowSum (List.finRange q) (fun j => (c i j).val*(x j).val) % p^(e i+1),
    Nat.mod_lt _ (Nat.pow_pos hp)⟩

def matrixObservation (p q : Nat) (e : Fin q → Nat) (hp : 0 < p)
    (c : Entries p q e) (valid : Valid c) :
    letI := productCarrier p q e hp
    Observation (PrimaryProduct p q e) (PrimaryProduct p q e) := by
  letI := productCarrier p q e hp
  refine ⟨matrixAction p q e hp c,?_,?_⟩
  · funext i
    apply Fin.ext
    change rowSum (List.finRange q) (fun j => (c i j).val*0) % p^(e i+1) = 0
    rw [rowSum_zero]
    · exact Nat.zero_mod _
    · simp
  · intro a b
    funext i
    apply Fin.ext
    let n := p^(e i+1)
    let s (x : PrimaryProduct p q e) := rowSum (List.finRange q) (fun j => (c i j).val*(x j).val)
    change rowSum (List.finRange q) (fun j => (c i j).val*(((a j).val+(b j).val)%p^(e j+1)))%n =
      (s a % n + s b % n) % n
    rw [Nat.mod_add_mod,Nat.add_mod_mod]
    have h := rowSum_mod (List.finRange q) n
      (fun j => (c i j).val*(((a j).val+(b j).val)%p^(e j+1)))
      (fun j => (c i j).val*(a j).val+(c i j).val*(b j).val)
      (fun j _ => by rw [mul_wrapped (valid i j),Nat.mul_add])
    rwa [rowSum_add] at h

variable {G : Type u} [Carrier G]

def Invisible (p : Nat) (f : Observation G G) := ∀ x, Socle p x → f.map x = Carrier.z

theorem invisible_iff_matrix_entries (p q : Nat) (hp : 1 < p) (e : Fin q → Nat)
    (c : Entries p q e) (valid : Valid c) :
    letI := productCarrier p q e (Nat.zero_lt_of_lt hp)
    Invisible p (matrixObservation p q e (Nat.zero_lt_of_lt hp) c valid) ↔ VanishEntries c := by
  have hpos := Nat.zero_lt_of_lt hp
  letI := productCarrier p q e hpos
  constructor
  · intro h i j
    let d := coordUnit p q hp j
    have hs := ((mixed_digits_height p q e hpos 0 d).2 (fun k hn => (Nat.not_lt_zero (e k) hn).elim)).1
    have he := congrArg (fun x : PrimaryProduct p q e => (x i).val)
      (h (mixedDigits p q e hpos d) hs)
    change rowSum (List.finRange q) (fun k => (c i k).val*(p^(e k)*(d k).val)) % p^(e i+1) = 0 at he
    have ee : (fun k => (c i k).val*(p^(e k)*(d k).val)) =
      fun k => if k=j then (c i k).val*p^(e k) else 0 := by
      funext k
      by_cases eq : k=j <;> simp [d,coordUnit,eq]
    rw [ee,rowSum_unit] at he
    exact Nat.dvd_of_mod_eq_zero he
  · intro h x hs
    obtain ⟨d,rfl,_⟩ := (mixed_socle_digits p q e hpos x).1 hs
    funext i
    apply Fin.ext
    change rowSum (List.finRange q) (fun j => (c i j).val*(p^(e j)*(d j).val)) % p^(e i+1) = 0
    rw [rowSum_mod _ _ _ (fun _ => 0), rowSum_zero]
    · exact Nat.zero_mod _
    · simp
    · intro j _
      rw [← Nat.mul_assoc,Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_right_of_dvd (h i j) _),Nat.zero_mod]

def ambientUnit (p q : Nat) (hp : 1 < p) (e : Fin q → Nat) (j : Fin q) :
    PrimaryProduct p q e := fun i => if i=j then
  ⟨1,by
    have h := Nat.pow_lt_pow_right hp (show 0 < e i+1 by omega)
    simpa using h⟩ else ⟨0,Nat.pow_pos (Nat.zero_lt_of_lt hp)⟩

theorem value_ambientUnit (p q : Nat) (hp : 1 < p) (e : Fin q → Nat) (i j : Fin q) :
    (ambientUnit p q hp e j i).val = if i=j then 1 else 0 := by
  by_cases h : i=j <;> simp [ambientUnit,h]

theorem entry_from_unit (p q : Nat) (hp : 1 < p) (e : Fin q → Nat)
    (c : Entries p q e) (i j : Fin q) :
    matrixAction p q e (Nat.zero_lt_of_lt hp) c (ambientUnit p q hp e j) i = c i j := by
  apply Fin.ext
  change rowSum (List.finRange q) (fun k => (c i k).val*(ambientUnit p q hp e j k).val)%p^(e i+1) = _
  have ee : (fun k => (c i k).val*(ambientUnit p q hp e j k).val) =
      fun k => if k=j then (c i k).val else 0 := by
    funext k
    rw [value_ambientUnit]
    by_cases h : k=j <;> simp [h]
  rw [ee,rowSum_unit,Nat.mod_eq_of_lt (c i j).isLt]

theorem every_endomorphism_has_unique_entries (p q : Nat) (hp : 1 < p) (e : Fin q → Nat) :
    letI := productCarrier p q e (Nat.zero_lt_of_lt hp)
    ∀ f : Observation (PrimaryProduct p q e) (PrimaryProduct p q e),
      ∃ c : Entries p q e, Valid c ∧
      (∀ x, matrixAction p q e (Nat.zero_lt_of_lt hp) c x = f.map x) ∧
      ∀ d : Entries p q e, (∀ x, matrixAction p q e (Nat.zero_lt_of_lt hp) d x = f.map x) → d = c := by
  have hpos := Nat.zero_lt_of_lt hp
  letI := productCarrier p q e hpos
  intro f
  let v := ambientUnit p q hp e
  let c : Entries p q e := fun i j => f.map (v j) i
  refine ⟨c,?_,?_,?_⟩
  · intro i j
    have killed : multiple (p^(e j+1)) (v j) = Carrier.z := by
      funext k
      apply Fin.ext
      change (multiple _ (v j) k).val = 0
      rw [product_multiple,value_ambientUnit]
      by_cases eq : k=j
      · subst k
        simp
      · simp [eq]
    have eq : multiple (p^(e j+1)) (f.map (v j)) = Carrier.z := by
      rw [← map_multiple,killed,f.mapZero]
    have ex := congrArg (fun x : PrimaryProduct p q e => (x i).val) eq
    change (multiple _ (f.map (v j)) i).val = 0 at ex
    rw [product_multiple,Nat.mul_comm] at ex
    exact Nat.dvd_of_mod_eq_zero ex
  · intro x
    let xs := List.finRange q
    have reconstruct : addBundle (fun j => multiple (x j).val (v j)) xs = x := by
      funext i
      apply Fin.ext
      rw [bundle_value,← Nat.mod_eq_of_lt (x i).isLt]
      calc
        _ = rowSum xs (fun j => (x j).val*(v j i).val)%p^(e i+1) :=
          rowSum_mod _ _ _ _ (fun j _ => by rw [product_multiple,Nat.mod_mod])
        _ = _ := by
          have tt : (fun j => (x j).val*(v j i).val) = fun j => if j=i then (x j).val else 0 := by
            funext j
            change (x j).val*(ambientUnit p q hp e j i).val = _
            rw [value_ambientUnit]
            by_cases eq : j=i
            · subst j; simp
            · simp [eq,Ne.symm eq]
          rw [tt]
          unfold xs
          rw [rowSum_unit]
    conv => rhs; rw [← reconstruct,map_bundle]
    funext i
    apply Fin.ext
    rw [bundle_value]
    change rowSum xs (fun j => (c i j).val*(x j).val)%p^(e i+1) =
      rowSum xs (fun j => (f.map (multiple (x j).val (v j)) i).val)%p^(e i+1)
    apply rowSum_mod
    intro j _
    rw [map_multiple,product_multiple,Nat.mod_mod,Nat.mul_comm]
  · intro d hd
    funext i j
    have he := congrFun (hd (v j)) i
    rw [entry_from_unit] at he
    exact he


local instance : Std.Associative (Carrier.add : G → G → G) := ⟨Carrier.assoc⟩
local instance : Std.Commutative (Carrier.add : G → G → G) := ⟨Carrier.comm⟩

def addEnd (f g : Observation G G) : Observation G G where
  map x := f.map x ⋆ₐ g.map x
  mapZero := by rw [f.mapZero,g.mapZero,Carrier.rightZero]
  mapAdd a b := by rw [f.mapAdd,g.mapAdd]; ac_rfl

def diffEnd (f g : Observation G G) : Observation G G where
  map x := diff (f.map x) (g.map x)
  mapZero := by rw [f.mapZero,g.mapZero,diff_refl]
  mapAdd a b := by rw [f.mapAdd,g.mapAdd,diff_add]

def compEnd (f g : Observation G G) : Observation G G where
  map x := f.map (g.map x)
  mapZero := by rw [g.mapZero,f.mapZero]
  mapAdd a b := by rw [g.mapAdd,f.mapAdd]

theorem invisible_add (p : Nat) (f g : Observation G G)
    (hf : Invisible p f) (hg : Invisible p g) : Invisible p (addEnd f g) := by
  intro x hs
  change f.map x ⋆ₐ g.map x = Carrier.z
  rw [hf x hs,hg x hs,Carrier.rightZero]

theorem invisible_diff (p : Nat) (f g : Observation G G)
    (hf : Invisible p f) (hg : Invisible p g) : Invisible p (diffEnd f g) := by
  intro x hs
  change diff (f.map x) (g.map x) = Carrier.z
  rw [hf x hs,hg x hs,diff_refl]

theorem invisible_comp_both (p : Nat) (f n : Observation G G)
    (hn : Invisible p n) : Invisible p (compEnd f n) ∧ Invisible p (compEnd n f) := by
  constructor
  · intro x hs
    change f.map (n.map x) = Carrier.z
    rw [hn x hs,f.mapZero]
  · intro x hs
    have hy : Socle p (f.map x) := by
      change multiple p (f.map x) = Carrier.z
      rw [← map_multiple,show multiple p x = Carrier.z from hs,f.mapZero]
    exact hn _ hy

theorem same_socle_iff_additive_fibre (p : Nat) (f g : Observation G G) :
    (∀ x, Socle p x → f.map x = g.map x) ↔
      ∃ n : Observation G G, Invisible p n ∧
        (∀ x, g.map x = f.map x ⋆ₐ n.map x) ∧
        ∀ n' : Observation G G, (∀ x, g.map x = f.map x ⋆ₐ n'.map x) →
          ∀ x, n'.map x = n.map x := by
  constructor
  · intro eq
    let n := diffEnd g f
    refine ⟨n,?_,?_,?_⟩
    · intro x hx
      change diff (g.map x) (f.map x) = Carrier.z
      rw [eq x hx,diff_refl]
    · intro x
      change g.map x = f.map x ⋆ₐ diff (g.map x) (f.map x)
      rw [Carrier.comm,diff_recovers]
    · intro n' hn' x
      change n'.map x = diff (g.map x) (f.map x)
      rw [hn',Carrier.comm (f.map x) (n'.map x)]
      unfold diff
      rw [Carrier.assoc,Carrier.rightInv,Carrier.rightZero]
  · rintro ⟨n,hn,he,_⟩ x hx
    rw [he,hn x hx,Carrier.rightZero]

theorem same_socle_lift_is_faithful (p : Nat) (hp : Primary p G) (f g : Observation G G)
    (hf : Function.Injective f.map) (same : ∀ x, Socle p x → f.map x = g.map x) :
    Function.Injective g.map := by
  apply (injective_iff_socle_restriction p hp g).2
  intro x y he
  apply Subtype.ext
  apply hf
  exact (same x.val x.property).trans (he.trans (same y.val y.property).symm)

/-- An explicit finite enumeration, with no quotient by repeated matrices. -/
structure FiniteCodec (A : Type u) (n : Nat) where
  encode : A → Fin n
  decode : Fin n → A
  left : ∀ x, decode (encode x) = x
  right : ∀ x, encode (decode x) = x

def joinRadix {a b : Nat} (x : Fin a) (y : Fin b) : Fin (a*b) :=
  ⟨x.val+a*y.val, by
    have h := Nat.mul_le_mul_left a (Nat.succ_le_of_lt y.isLt)
    rw [Nat.mul_succ] at h
    omega⟩

def lowRadix {a b : Nat} (ha : 0 < a) (x : Fin (a*b)) : Fin a :=
  ⟨x.val%a,Nat.mod_lt _ ha⟩

def highRadix {a b : Nat} (ha : 0 < a) (x : Fin (a*b)) : Fin b :=
  ⟨x.val/a,(Nat.div_lt_iff_lt_mul ha).2 (Nat.lt_of_lt_of_le x.isLt (Nat.le_of_eq (Nat.mul_comm a b)))⟩

theorem low_join {a b : Nat} (ha : 0 < a) (x : Fin a) (y : Fin b) :
    lowRadix ha (joinRadix x y) = x := by
  apply Fin.ext
  change (x.val+a*y.val)%a = x.val
  rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt x.isLt]

theorem high_join {a b : Nat} (ha : 0 < a) (x : Fin a) (y : Fin b) :
    highRadix ha (joinRadix x y) = y := by
  apply Fin.ext
  change (x.val+a*y.val)/a = y.val
  rw [Nat.add_mul_div_left _ _ ha,Nat.div_eq_of_lt x.isLt,Nat.zero_add]

theorem join_low_high {a b : Nat} (ha : 0 < a) (x : Fin (a*b)) :
    joinRadix (lowRadix ha x) (highRadix ha x) = x :=
  Fin.ext (Nat.mod_add_div x.val a)

def sumDepth : {q : Nat} → (Fin q → Nat) → Nat
  | 0, _ => 0
  | q+1, d => d 0 + sumDepth (fun i : Fin q => d i.succ)

def powerCodec (p : Nat) (hp : 0 < p) (q : Nat) (e : Fin q → Nat) :
    FiniteCodec ((i : Fin q) → Fin (p^(e i))) (p^(sumDepth e)) := by
  induction q with
  | zero =>
    refine ⟨fun _ => ⟨0,Nat.pow_pos hp⟩,fun _ i => Fin.elim0 i,?_,?_⟩
    · intro x; funext i; exact Fin.elim0 i
    · intro x; apply Fin.ext; change 0 = x.val; have hx := x.isLt; change x.val < 1 at hx; omega
  | succ q ih =>
    let rest := ih (fun i => e i.succ)
    change FiniteCodec _ (p^(e 0 + sumDepth (fun i : Fin q => e i.succ)))
    rw [Nat.pow_add]
    have hp0 : 0 < p^(e 0) := Nat.pow_pos hp
    refine ⟨fun x => joinRadix (x 0) (rest.encode (fun i => x i.succ)),
      fun r => Fin.cases (lowRadix hp0 r) (rest.decode (highRadix hp0 r)),?_,?_⟩
    · intro x
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact low_join hp0 _ _
      · change rest.decode (highRadix hp0 (joinRadix (x 0) (rest.encode (fun i => x i.succ)))) j = x j.succ
        rw [high_join,rest.left]
    · intro x
      change joinRadix (lowRadix hp0 x) (rest.encode (rest.decode (highRadix hp0 x))) = x
      rw [rest.right,join_low_high]

def coefficientBudget {q : Nat} (e : Fin q → Nat) :=
  sumDepth (fun i => sumDepth (fun j => freeDigits (e i+1) (e j)))

def invisibleCountCodec (p q : Nat) (e : Fin q → Nat) (hp : 0 < p) :
    FiniteCodec (Parameters p q e) (p^(coefficientBudget e)) := by
  let inn (i : Fin q) := powerCodec p hp q (fun j => freeDigits (e i+1) (e j))
  let out := powerCodec p hp q (fun i => sumDepth (fun j => freeDigits (e i+1) (e j)))
  refine ⟨fun x => out.encode (fun i => (inn i).encode (x i)),
    fun r i => (inn i).decode (out.decode r i),?_,?_⟩
  · intro x
    funext i
    rw [out.left,(inn i).left]
  · intro r
    have h : (fun i => (inn i).encode ((inn i).decode (out.decode r i))) = out.decode r := by
      funext i
      exact (inn i).right _
    exact (congrArg out.encode h).trans (out.right r)

#print axioms invisibleCountCodec
#print axioms independent_entry_parameters
#print axioms invisible_iff_matrix_entries
#print axioms every_endomorphism_has_unique_entries
#print axioms same_socle_iff_additive_fibre
#print axioms same_socle_lift_is_faithful

end SignalY.InvisibleEndomorphisms

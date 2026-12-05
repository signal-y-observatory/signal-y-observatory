import SignalY.TerminalUpperCenter

/-! §7.327.5: the connecting map and exact sequence for additive
p-torsion of a quotient by an arbitrary subgroup. -/
namespace SignalY.OrderPLiftingObstruction
open SignalY.AffineSections SignalY.NestedAffineFibers SignalY.PrivateTerminalDirections
open SignalY.PrimarySocleObservation SignalY.InvisibleAutomorphismFiltration
open SignalY.UniqueMaximalExponent SignalY.ExactGroupCommutator
open scoped SignalY.AffineSections

variable {G : Type u} [Carrier G]

theorem multiple_diff (p : Nat) (a b : G) :
    multiple p (diff a b) = diff (multiple p a) (multiple p b) :=
  map_diff (timesP p) a b

theorem subgroup_multiple (p : Nat) (L : Subgroup G) {x : G} (hx : L.mem x) :
    L.mem (multiple p x) := by
  induction p with
  | zero => exact L.zero
  | succ p ih => exact L.add ih hx

def scaleImage (p : Nat) (L : Subgroup G) : Subgroup G where
  mem y := ∃ d, L.mem d ∧ multiple p d = y
  zero := ⟨Carrier.z,L.zero,multiple_zero p⟩
  add := by
    rintro a b ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
    exact ⟨x ⋆ₐ y,L.add hx hy,multiple_add p x y⟩
  neg := by
    rintro a ⟨x,hx,rfl⟩
    refine ⟨∼x,L.neg hx,?_⟩
    have eq := multiple_diff p Carrier.z x
    change multiple p (Carrier.z ⋆ₐ ∼x) = multiple p Carrier.z ⋆ₐ ∼(multiple p x) at eq
    simpa only [multiple_zero,Carrier.comm Carrier.z _,Carrier.rightZero] using eq

def restricted (P : G → Prop) (L : Subgroup G) : Setoid {x : G // P x} where
  r x y := L.mem (diff x.val y.val)
  iseqv := ⟨fun x => (cosetSetoid L).iseqv.refl x.val,
    fun h => (cosetSetoid L).iseqv.symm h, fun a b => (cosetSetoid L).iseqv.trans a b⟩

def Restricted (P : G → Prop) (L : Subgroup G) := Quotient (restricted P L)

def mk {P : G → Prop} (L : Subgroup G) (x : G) (h : P x) : Restricted P L :=
  Quotient.mk (restricted P L) ⟨x,h⟩

theorem mk_eq_iff {P : G → Prop} (L : Subgroup G) {x y : G} {hx : P x} {hy : P y} :
    mk L x hx = mk L y hy ↔ L.mem (diff x y) :=
  ⟨Quotient.exact,fun h => @Quotient.sound _ (restricted P L) ⟨x,hx⟩ ⟨y,hy⟩ h⟩

abbrev Torsion (p : Nat) (x : G) := multiple p x = Carrier.z
abbrev QuotTorsion (p : Nat) (L : Subgroup G) (x : G) := L.mem (multiple p x)
abbrev DivisibleIn (p : Nat) (L : Subgroup G) (y : G) :=
  L.mem y ∧ ∃ x, multiple p x = y

abbrev Left (p : Nat) (L : Subgroup G) := Restricted (Torsion p) L
abbrev Middle (p : Nat) (L : Subgroup G) := Restricted (QuotTorsion p L) L
abbrev Right (p : Nat) (L : Subgroup G) := Restricted (DivisibleIn p L) (scaleImage p L)

theorem torsion_mem (p : Nat) (L : Subgroup G) {x : G} (h : Torsion p x) :
    QuotTorsion p L x := by change L.mem (multiple p x); rw [h]; exact L.zero

theorem divisible_mem (p : Nat) (L : Subgroup G) {x : G} (h : QuotTorsion p L x) :
    DivisibleIn p L (multiple p x) := ⟨h,x,rfl⟩

/-- The equivalence is restriction of congruence modulo L to V, i.e. modulo V ∩ L. -/
def injectTorsion (p : Nat) (L : Subgroup G) : Left p L → Middle p L :=
  Quotient.lift (fun x : {x : G // Torsion p x} => mk L x.val (torsion_mem p L x.property))
    (fun _ _ h => Quotient.sound h)

def connecting (p : Nat) (L : Subgroup G) : Middle p L → Right p L :=
  Quotient.lift
    (fun x : {x : G // QuotTorsion p L x} =>
      mk (scaleImage p L) (multiple p x.val) (divisible_mem p L x.property))
    (fun x y h => Quotient.sound ⟨diff x.val y.val,h,multiple_diff p x.val y.val⟩)

def middleZero (p : Nat) (L : Subgroup G) : Middle p L :=
  mk L Carrier.z (torsion_mem p L (multiple_zero p))

def rightZero (p : Nat) (L : Subgroup G) : Right p L :=
  mk (scaleImage p L) Carrier.z ⟨L.zero,Carrier.z,multiple_zero p⟩

theorem include_injective (p : Nat) (L : Subgroup G) : Function.Injective (injectTorsion p L) := by
  intro a b
  induction a using Quotient.inductionOn with
  | h x =>
    induction b using Quotient.inductionOn with
    | h y =>
      intro h
      have e : L.mem (diff x.val y.val) := Quotient.exact h
      exact Quotient.sound e

theorem connecting_surjective (p : Nat) (L : Subgroup G) : Function.Surjective (connecting p L) := by
  intro y
  induction y using Quotient.inductionOn with
  | h y =>
    obtain ⟨hy,x,hx⟩ := y.property
    have hm : QuotTorsion p L x := by change L.mem (multiple p x); rwa [hx]
    refine ⟨mk L x hm,?_⟩
    apply Quotient.sound
    change (scaleImage p L).mem (diff (multiple p x) y.val)
    rw [hx,diff_refl]
    exact (scaleImage p L).zero

theorem connecting_zero_iff (p : Nat) (L : Subgroup G) (x : G) (hx : QuotTorsion p L x) :
    connecting p L (mk L x hx) = rightZero p L ↔ ∃ d, L.mem d ∧ multiple p d = multiple p x := by
  change mk (scaleImage p L) (multiple p x) _ = mk (scaleImage p L) Carrier.z _ ↔ _
  rw [mk_eq_iff,diff_zero]
  rfl

theorem terminal_representative_iff (p : Nat) (L : Subgroup G) (x : G) :
    (∃ v, Torsion p v ∧ L.mem (diff x v)) ↔
    ∃ d, L.mem d ∧ multiple p d = multiple p x := by
  constructor
  · rintro ⟨v,hv,h⟩
    refine ⟨diff x v,h,?_⟩
    rw [multiple_diff,hv,diff_zero]
  · rintro ⟨d,hd,hm⟩
    let v := diff x d
    have hv : Torsion p v := by
      change multiple p (diff x d) = Carrier.z
      rw [multiple_diff,hm,diff_refl]
    have eq : diff x v = d := by
      change diff x (diff x d) = d
      have h : diff x d ⋆ₐ d = x := diff_recovers x d
      conv => lhs; arg 1; rw [← h]
      simpa only [Carrier.comm (diff x d) d,Carrier.rightZero,diff_zero] using
        diff_common_add d Carrier.z (diff x d)
    exact ⟨v,hv,eq.symm ▸ hd⟩

theorem exact_at_middle (p : Nat) (L : Subgroup G) (q : Middle p L) :
    connecting p L q = rightZero p L ↔ ∃ v : Left p L, injectTorsion p L v = q := by
  induction q using Quotient.inductionOn with
  | h x =>
    change connecting p L (mk L x.val x.property) = rightZero p L ↔ _
    rw [connecting_zero_iff,← terminal_representative_iff]
    constructor
    · rintro ⟨v,hv,h⟩
      exact ⟨mk L v hv,Quotient.sound ((cosetSetoid L).iseqv.symm (x := x.val) (y := v) h)⟩
    · rintro ⟨v,h⟩
      induction v using Quotient.inductionOn with
      | h v =>
        have e : L.mem (diff v.val x.val) := Quotient.exact h
        exact ⟨v.val,v.property,(cosetSetoid L).iseqv.symm (x := v.val) (y := x.val) e⟩

def ambientScale (p : Nat) (L : Subgroup G) : Quotient (cosetSetoid L) → Quotient (cosetSetoid L) :=
  Quotient.lift (fun x => residue L (multiple p x)) (fun x y h => Quotient.sound (by
    change L.mem (diff (multiple p x) (multiple p y))
    rw [← multiple_diff]
    exact subgroup_multiple p L h))

def forgetMiddle (p : Nat) (L : Subgroup G) :
    Middle p L → {q : Quotient (cosetSetoid L) // ambientScale p L q = residue L Carrier.z} :=
  Quotient.lift (fun x : {x : G // QuotTorsion p L x} =>
    ⟨residue L x.val,(residue_zero_iff L _).2 x.property⟩)
    (fun _ _ h => Subtype.ext (Quotient.sound h))

theorem forget_middle_exact (p : Nat) (L : Subgroup G) :
    Function.Injective (forgetMiddle p L) ∧ Function.Surjective (forgetMiddle p L) := by
  constructor
  · intro a b
    induction a using Quotient.inductionOn with
    | h x =>
      induction b using Quotient.inductionOn with
      | h y =>
        intro h
        have e : residue L x.val = residue L y.val := congrArg Subtype.val h
        exact Quotient.sound ((Quotient.exact e) : L.mem (diff x.val y.val))
  · rintro ⟨q,hq⟩
    induction q using Quotient.inductionOn with
    | h x =>
      exact ⟨mk L x ((residue_zero_iff L _).1 hq),Subtype.ext rfl⟩

def restrictedAdd {P : G → Prop} (L : Subgroup G)
    (closed : ∀ {x y}, P x → P y → P (x ⋆ₐ y)) :
    Restricted P L → Restricted P L → Restricted P L :=
  fun a b => Quotient.liftOn₂ a b
    (fun x y => mk L (x.val ⋆ₐ y.val) (closed x.property y.property))
    (fun x y u v h k => Quotient.sound (by
      change L.mem (diff (x.val ⋆ₐ y.val) (u.val ⋆ₐ v.val))
      rw [diff_add]
      exact L.add h k))

theorem torsion_add (p : Nat) {x y : G} (h : Torsion p x) (k : Torsion p y) :
    Torsion p (x ⋆ₐ y) := by
  change multiple p (x ⋆ₐ y) = _
  rw [multiple_add,h,k,Carrier.rightZero]

theorem middle_add (p : Nat) (L : Subgroup G) {x y : G}
    (h : QuotTorsion p L x) (k : QuotTorsion p L y) : QuotTorsion p L (x ⋆ₐ y) := by
  change L.mem (multiple p (x ⋆ₐ y))
  rw [multiple_add]
  exact L.add h k

theorem divisible_add (p : Nat) (L : Subgroup G) {x y : G}
    (h : DivisibleIn p L x) (k : DivisibleIn p L y) : DivisibleIn p L (x ⋆ₐ y) := by
  obtain ⟨hx,a,ha⟩ := h
  obtain ⟨hy,b,hb⟩ := k
  exact ⟨L.add hx hy,a ⋆ₐ b,by rw [multiple_add,ha,hb]⟩

theorem inject_add (p : Nat) (L : Subgroup G) (a b : Left p L) :
    injectTorsion p L (restrictedAdd L (torsion_add p) a b) =
    restrictedAdd L (middle_add p L) (injectTorsion p L a) (injectTorsion p L b) := by
  induction a using Quotient.inductionOn with
  | h x =>
    induction b using Quotient.inductionOn with
    | h y => rfl

theorem connecting_add (p : Nat) (L : Subgroup G) (a b : Middle p L) :
    connecting p L (restrictedAdd L (middle_add p L) a b) =
    restrictedAdd (scaleImage p L) (divisible_add p L) (connecting p L a) (connecting p L b) := by
  induction a using Quotient.inductionOn with
  | h x =>
    induction b using Quotient.inductionOn with
    | h y =>
      apply Quotient.sound
      change (scaleImage p L).mem (diff (multiple p (x.val ⋆ₐ y.val))
        (multiple p x.val ⋆ₐ multiple p y.val))
      rw [multiple_add,diff_refl]
      exact (scaleImage p L).zero

theorem connecting_preserves_zero (p : Nat) (L : Subgroup G) :
    connecting p L (middleZero p L) = rightZero p L :=
  (connecting_zero_iff p L _ _).2 ⟨Carrier.z,L.zero,rfl⟩

#print axioms include_injective
#print axioms connecting_surjective
#print axioms exact_at_middle
#print axioms terminal_representative_iff
#print axioms forget_middle_exact
#print axioms inject_add
#print axioms connecting_add
end SignalY.OrderPLiftingObstruction

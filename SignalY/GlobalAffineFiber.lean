import SignalY.AffineSections

/-! §7.321.1: an observation bundle is one map into a dependent product.
A fixed in-fiber witness turns every other witness into a common-kernel
correction. The quotient by the image detects infeasible observations. -/
namespace SignalY.GlobalAffineFiber

open SignalY.AffineSections
open scoped SignalY.AffineSections

variable {I : Type u} {C : Type v} {D : I → Type w}
  [Carrier C] [∀ i, Carrier (D i)]

instance bundleCarrier : Carrier ((i : I) → D i) where
  z := fun _ => Carrier.z
  add x y := fun i => x i ⋆ₐ y i
  neg x := fun i => ∼(x i)
  assoc x y z := funext (fun i => Carrier.assoc (x i) (y i) (z i))
  comm x y := funext (fun i => Carrier.comm (x i) (y i))
  rightZero x := funext (fun i => Carrier.rightZero (x i))
  rightInv x := funext (fun i => Carrier.rightInv (x i))

variable (f : (i : I) → Observation C (D i))

def joint : Observation C ((i : I) → D i) where
  map x i := (f i).map x
  mapZero := funext (fun i => (f i).mapZero)
  mapAdd x y := funext (fun i => (f i).mapAdd x y)

def CommonKernel := { r : C // ∀ i, (f i).map r = Carrier.z }

def CommonFiber (b : (i : I) → D i) := { x : C // ∀ i, (f i).map x = b i }

theorem joint_kernel_iff (r : C) :
    (joint f).map r = Carrier.z ↔ ∀ i, (f i).map r = Carrier.z :=
  ⟨fun h i => congrFun h i, funext⟩

theorem joint_fiber_iff (b : (i : I) → D i) (x : C) :
    (joint f).map x = b ↔ ∀ i, (f i).map x = b i :=
  ⟨fun h i => congrFun h i, funext⟩

private theorem cancel_right {G : Type u} [Carrier G] (a b : G) :
    (a ⋆ₐ b) ⋆ₐ ∼b = a := by
  rw [Carrier.assoc, Carrier.rightInv, Carrier.rightZero]

private theorem recover_right {G : Type u} [Carrier G] (a b : G) :
    (a ⋆ₐ ∼b) ⋆ₐ b = a := by
  rw [Carrier.assoc, Carrier.comm (∼b) b, Carrier.rightInv, Carrier.rightZero]

variable {b : (i : I) → D i}

def correction (anchor x : CommonFiber f b) : CommonKernel f :=
  ⟨x.val ⋆ₐ ∼anchor.val, fun i => by
    rw [(f i).mapAdd, map_neg, x.property i, anchor.property i, Carrier.rightInv]⟩

def lift (anchor : CommonFiber f b) (k : CommonKernel f) : CommonFiber f b :=
  ⟨k.val ⋆ₐ anchor.val, fun i => by
    rw [(f i).mapAdd, k.property i, anchor.property i, Carrier.comm, Carrier.rightZero]⟩

theorem lift_correction (anchor x : CommonFiber f b) :
    lift f anchor (correction f anchor x) = x :=
  Subtype.ext (recover_right x.val anchor.val)

theorem correction_lift (anchor : CommonFiber f b) (k : CommonKernel f) :
    correction f anchor (lift f anchor k) = k :=
  Subtype.ext (cancel_right k.val anchor.val)

theorem fiber_is_translate (anchor : CommonFiber f b) (x : C) :
    (∀ i, (f i).map x = b i) ↔
    ∃ k : CommonKernel f, x = k.val ⋆ₐ anchor.val := by
  constructor
  · intro h
    refine ⟨correction f anchor ⟨x,h⟩, ?_⟩
    exact (congrArg Subtype.val (lift_correction f anchor ⟨x,h⟩)).symm
  · rintro ⟨k,rfl⟩
    exact (lift f anchor k).property

theorem unique_iff_trivial_common_kernel (anchor : CommonFiber f b) :
    (∀ x : CommonFiber f b, x = anchor) ↔
    ∀ k : CommonKernel f, k.val = Carrier.z := by
  constructor
  · intro hu k
    have h := (congrArg (correction f anchor) (hu (lift f anchor k)))
    rw [correction_lift] at h
    have hx := congrArg Subtype.val h
    exact hx.trans (Carrier.rightInv anchor.val)
  · intro hk x
    have h := congrArg Subtype.val (lift_correction f anchor x)
    change (correction f anchor x).val ⋆ₐ anchor.val = x.val at h
    rw [hk _, Carrier.comm Carrier.z, Carrier.rightZero] at h
    exact Subtype.ext h.symm

theorem nonzero_correction_changes_referent (anchor : CommonFiber f b)
    (k : CommonKernel f) (nonzero : k.val ≠ Carrier.z) :
    lift f anchor k ≠ anchor := by
  intro h
  have hh := congrArg (correction f anchor) h
  rw [correction_lift] at hh
  exact nonzero ((congrArg Subtype.val hh).trans (Carrier.rightInv anchor.val))

section Quotient
variable {O : Type u} [Carrier O] (F : Observation C O)

/-- Same coset modulo the attainable observation image. -/
def ImageRel (b c : O) : Prop := ∃ x, b = c ⋆ₐ F.map x

def imageSetoid : Setoid O where
  r := ImageRel F
  iseqv :=
    ⟨fun b => ⟨Carrier.z, by rw [F.mapZero, Carrier.rightZero]⟩,
     fun {_ c} ⟨x,hx⟩ => ⟨∼x, by rw [map_neg, hx, cancel_right]⟩,
     fun {_ _ _} ⟨x,hx⟩ ⟨y,hy⟩ => ⟨y ⋆ₐ x, by rw [hx,hy,F.mapAdd,Carrier.assoc]⟩⟩

def obstruction (b : O) : Quotient (imageSetoid F) := Quotient.mk _ b

theorem same_obstruction_iff (b c : O) :
    obstruction F b = obstruction F c ↔ ImageRel F b c :=
  ⟨fun h => Quotient.exact (s := imageSetoid F) h,
    fun h => Quotient.sound (s := imageSetoid F) h⟩

theorem same_obstruction_iff_difference (b c : O) :
    obstruction F b = obstruction F c ↔ ∃ x, F.map x = b ⋆ₐ ∼c := by
  rw [same_obstruction_iff]
  constructor
  · rintro ⟨x,h⟩
    exact ⟨x, by rw [h, Carrier.comm c (F.map x), cancel_right]⟩
  · rintro ⟨x,h⟩
    exact ⟨x, by rw [h, Carrier.comm c, recover_right]⟩

theorem zero_obstruction_iff (b : O) :
    obstruction F b = obstruction F Carrier.z ↔ ∃ x, F.map x = b := by
  rw [same_obstruction_iff]
  constructor
  · rintro ⟨x,h⟩
    exact ⟨x, by rw [h, Carrier.comm Carrier.z, Carrier.rightZero]⟩
  · rintro ⟨x,h⟩
    exact ⟨x, by rw [h, Carrier.comm Carrier.z, Carrier.rightZero]⟩
end Quotient

theorem bundle_consistent_iff_zero_obstruction (b : (i : I) → D i) :
    Nonempty (CommonFiber f b) ↔
    obstruction (joint f) b = obstruction (joint f) Carrier.z := by
  rw [zero_obstruction_iff]
  exact ⟨fun ⟨x⟩ => ⟨x.val, (joint_fiber_iff f b x.val).mpr x.property⟩,
    fun ⟨x,h⟩ => ⟨⟨x, (joint_fiber_iff f b x).mp h⟩⟩⟩

#print axioms fiber_is_translate
#print axioms unique_iff_trivial_common_kernel
#print axioms same_obstruction_iff
#print axioms bundle_consistent_iff_zero_obstruction
end SignalY.GlobalAffineFiber

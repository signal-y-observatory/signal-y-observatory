import SignalY
set_option autoImplicit false
namespace SignalY.Audit
universe u v w x y z
def Lift {A : Type u} {B : Type v} {X : Type x} {Y : Type y} (f : A -> X) (g : B -> Y) (r : A -> B -> Prop) (a : X) (b : Y) : Prop :=
  SignalY.RelationalTransport.Lift f g r a b
 theorem recovery {A : Type u} {B : Type v} {X : Type x} {Y : Type y} (f : A -> X) (g : B -> Y) (hf : forall a b, f a = f b -> a = b) (hg : forall a b, g a = g b -> a = b) (r : A -> B -> Prop) (a : A) (b : B) : Lift f g r (f a) (g b) <-> r a b := by
  constructor
  . rintro ⟨i,j,h,hi,hj⟩
    have ei := hf i a hi
    have ej := hg j b hj
    subst i; subst j; exact h
  . intro h; exact ⟨a,b,h,rfl,rfl⟩
 theorem composition {A : Type u} {B : Type v} {C : Type w} {X : Type x} {Y : Type y} {Z : Type z} (f : A -> X) (g : B -> Y) (h : C -> Z) (hg : forall a b, g a = g b -> a = b) (r : A -> B -> Prop) (s : B -> C -> Prop) (a : X) (c : Z) : Lift f h (fun i k => Exists fun j => r i j /\ s j k) a c <-> Exists fun b => Lift f g r a b /\ Lift g h s b c := by
  constructor
  . rintro ⟨i,k,⟨j,hr,hs⟩,hi,hk⟩
    exact ⟨g j,⟨i,j,hr,hi,rfl⟩,⟨j,k,hs,rfl,hk⟩⟩
  . rintro ⟨b,⟨i,j,hr,hi,hj⟩,⟨j2,k,hs,hj2,hk⟩⟩
    have e := hg j j2 (hj.trans hj2.symm)
    subst j2
    exact ⟨i,k,⟨j,hr,hs⟩,hi,hk⟩
 theorem audit {A : Type u} {B : Type v} {C : Type w} {X : Type x} {Y : Type y} {Z : Type z} (f : A -> X) (g : B -> Y) (h : C -> Z) (hf : forall a b, f a = f b -> a = b) (hg : forall a b, g a = g b -> a = b) (hh : forall a b, h a = h b -> a = b) (r : A -> B -> Prop) (s : B -> C -> Prop) (a : A) (c : C) : (Exists fun b => Lift f g r (f a) b /\ Lift g h s b (h c)) <-> Exists fun j => r a j /\ s j c :=
  (composition f g h hg r s (f a) (h c)).symm.trans (recovery f h hf hh _ a c)
#print axioms recovery
#print axioms composition
#print axioms audit
end SignalY.Audit
namespace SignalY.Audit
universe u v
 theorem universal {A : Type u} {X : Type v} (f : A -> X) : (forall a b, f a = f b -> a = b) <-> (forall (r s : A -> A -> Prop) (a c : A), (Exists fun b => Lift f f r (f a) b /\ Lift f f s b (f c)) <-> Exists fun j => r a j /\ s j c) := by
  constructor
  . intro hf r s a c
    exact audit f f f hf hf hf r s a c
  . intro H a b hab
    have h : Exists fun p => Lift f f (fun i j => i = a /\ j = a) (f a) p /\ Lift f f (fun i j => i = b /\ j = b) p (f b) := by
      exact ⟨f a,⟨a,a,⟨rfl,rfl⟩,rfl,rfl⟩,⟨b,b,⟨rfl,rfl⟩,hab.symm,rfl⟩⟩
    obtain ⟨j,h1,h2⟩ := (H _ _ a b).mp h
    exact h1.2.symm.trans h2.1
#print axioms universal
end SignalY.Audit
open SignalY.CompressedTransport
open SignalY.CompressedComposition

theorem bundle (r s : Nat -> Nat -> Prop) (a c : Nat) : (Exists fun p : Packed => transport r (pack a) p /\ transport s p (pack c)) <-> (Exists fun b : Nat => r a b /\ s b c) :=
  (composition r s a c).symm.trans (relation_recovery _ a c)

theorem positive : Exists fun p : Packed => transport (fun a b => b = a + 1) (pack 118) p /\ transport (fun a b => b = a + 1) p (pack 120) := by
  apply (bundle _ _ _ _).mpr
  exact ⟨119, rfl, rfl⟩

theorem negative : Not (Exists fun p : Packed => transport (fun _ b => b = 118) (pack 0) p /\ transport (fun a _ => a = 119) p (pack 0)) := by
  intro h
  obtain ⟨b,h1,h2⟩ := (bundle _ _ _ _).mp h
  omega
open SignalY.Recovery SignalY.RecursiveAffine SignalY.AffineProjection SignalY.CylinderConnection SignalY.MovementBridge SignalY.MovementComposition

theorem cross (n k : Nat) (s : Word (k+n) -> Prop) (p : Word n) : Tracework.forward (Parent n k) (Hull s) p <-> Hull (Image n k s) p :=
  (SignalY.MovementBridge.forward_parent n k (Hull s) p).trans ((image_residue n k (Hull s) p).trans (hull_residue n k s p))

theorem nested (n k j : Nat) (w : Word (j+(k+n))) (p : Word n) : Tracework.comp (Parent (k+n) j) (Parent n k) w p <-> SignalY.CompressedTransport.transport (fun a b => a % 3^n = b) (SignalY.CompressedTransport.pack (encode (j+(k+n)) w)) (SignalY.CompressedTransport.pack (encode n p)) :=
  (nested_relation n k j w p).trans (SignalY.CompressedTransport.relation_recovery (fun a b : Nat => a % 3^n = b) (encode (j+(k+n)) w) (encode n p)).symm

theorem boundary : Exists fun p : Word 1 => (Image 1 1 (fun w => w = decode 2 0) p /\ Image 1 1 (fun w => w = decode 2 3) p) /\ Not (Image 1 1 (fun w => w = decode 2 0 /\ w = decode 2 3) p) := SignalY.ProjectionBoundary.projection_not_meet
open DomainStructure SignalY.Recovery SignalY.ElementCarrier SignalY.AtomicRelations SignalY.CarrierRelation SignalY.RelationalContinuity

theorem atomic_bundle (a b : Element) : Tracework.comp (Transport elementWord elementWord SamePeriod) (Transport elementWord elementWord SamePeriod) (restore 5 (elementWord a)) (restore 5 (elementWord b)) <-> SamePeriod a b :=
  (SignalY.CompositionReplay.replay_composition elementWord elementWord elementWord element_injective element_injective element_injective SamePeriod SamePeriod a b).trans (period_comp a b)

theorem compressed_identity (a b : Element) : SignalY.CompressedTransport.pack (encode 5 (elementWord a)) = SignalY.CompressedTransport.pack (encode 5 (elementWord b)) <-> a = b := by
  constructor
  . intro h
    have e := SignalY.CompressedTransport.injective _ _ h
    exact element_injective a b (by simpa only [recover] using congrArg (decode 5) e)
  . intro h; cases h; rfl

theorem atomic_movement (a : SignalY.AtomicConstitution.Atom) (n e : Nat) : SignalY.AtomicMovement.ion (SignalY.AtomicMovement.isotope (SignalY.AtomicMovement.ion (SignalY.AtomicMovement.isotope a n) e) a.neutrons) a.electrons = a := SignalY.AtomicMovement.movement_recovery a n e
open SignalY.AtomicConstitution SignalY.AtomicMovement SignalY.CompressedTransport SignalY.Recovery SignalY.ElementCarrier SignalY.AtomicConfiguration SignalY.PeriodicFilling SignalY.GeneratedSequence

def atomPack (a : Atom) : Packed × Packed × Packed := (pack (encode 5 (elementWord a.element)), pack a.neutrons, pack a.electrons)
theorem atom_identity (a b : Atom) : atomPack a = atomPack b <-> a = b := by
  constructor
  . intro h
    have he := SignalY.CompressedTransport.injective _ _ (congrArg Prod.fst h)
    have hn := SignalY.CompressedTransport.injective _ _ (congrArg (fun x => x.2.1) h)
    have hl := SignalY.CompressedTransport.injective _ _ (congrArg (fun x => x.2.2) h)
    have hi := element_injective a.element b.element (by simpa only [recover] using congrArg (decode 5) he)
    cases a; cases b; simp_all
  . intro h; cases h; rfl

theorem movement_bundle (a : Atom) (n e : Nat) : atomPack (ion (isotope (ion (isotope a n) e) a.neutrons) a.electrons) = atomPack a := congrArg atomPack (movement_recovery a n e)

theorem population_bundle (z : Nat) : (configuration (unpack (pack z)) (generate (2*z+1))).sum = z := by
  rw [roundtrip]
  exact SignalY.UnboundedCapacity.arbitrary_population z

theorem bundled_atomic_relation (a b : SignalY.AtomicConstitution.Atom) : (Exists fun c : SignalY.AtomicConstitution.Atom => atomPack c = atomPack a /\ SignalY.AtomicRelations.SamePeriod c.element b.element) <-> SignalY.AtomicRelations.SamePeriod a.element b.element := by
  constructor
  . rintro ⟨c,h,hr⟩
    have e := (atom_identity c a).mp h
    simpa only [e] using hr
  . intro h; exact ⟨a,rfl,h⟩

theorem bundled_period_replay (a b : SignalY.AtomicConstitution.Atom) : (Exists fun c : SignalY.AtomicConstitution.Atom => atomPack c = atomPack a /\ SignalY.AtomicRelations.SamePeriod c.element b.element) <-> Tracework.comp (SignalY.CarrierRelation.Transport elementWord elementWord SamePeriod) (SignalY.CarrierRelation.Transport elementWord elementWord SamePeriod) (restore 5 (elementWord a.element)) (restore 5 (elementWord b.element)) :=
  (bundled_atomic_relation a b).trans (atomic_bundle a.element b.element).symm
#print axioms bundled_atomic_relation
#print axioms bundled_period_replay
namespace SignalY.Audit
 theorem compressed_instance (r s : Nat -> Nat -> Prop) (a c : Nat) : (Exists fun p : SignalY.CompressedTransport.Packed => SignalY.CompressedTransport.transport r (SignalY.CompressedTransport.pack a) p /\ SignalY.CompressedTransport.transport s p (SignalY.CompressedTransport.pack c)) <-> Exists fun b => r a b /\ s b c :=
  (universal SignalY.CompressedTransport.pack).mp SignalY.CompressedTransport.injective r s a c
 theorem atomic_instance (r s : SignalY.AtomicConstitution.Atom -> SignalY.AtomicConstitution.Atom -> Prop) (a c : SignalY.AtomicConstitution.Atom) : (Exists fun p => Lift atomPack atomPack r (atomPack a) p /\ Lift atomPack atomPack s p (atomPack c)) <-> Exists fun b => r a b /\ s b c :=
  (universal atomPack).mp (fun a b h => (atom_identity a b).mp h) r s a c
 theorem element_instance (r s : DomainStructure.Element -> DomainStructure.Element -> Prop) (a c : DomainStructure.Element) : (Exists fun p => Lift elementWord elementWord r (elementWord a) p /\ Lift elementWord elementWord s p (elementWord c)) <-> Exists fun b => r a b /\ s b c :=
  (universal elementWord).mp element_injective r s a c
 theorem projection_rejection : Not (forall a b : Word 2, truncate 1 1 a = truncate 1 1 b -> a = b) := by
  intro h
  exact SignalY.ProjectionBoundary.distinct_children (h _ _ SignalY.ProjectionBoundary.shared_parent)
#print axioms compressed_instance
#print axioms atomic_instance
#print axioms element_instance
#print axioms projection_rejection
end SignalY.Audit
namespace IndependentTest
open SignalY.Audit
 theorem infinite_domain (r s : (Nat -> Bool) -> (Nat -> Bool) -> Prop) (a c : Nat -> Bool) : (Exists fun p => Lift (fun x : Nat -> Bool => some x) (fun x : Nat -> Bool => some x) r (some a) p /\ Lift (fun x : Nat -> Bool => some x) (fun x : Nat -> Bool => some x) s p (some c)) <-> Exists fun b => r a b /\ s b c :=
  (universal (fun x : Nat -> Bool => some x)).mp (fun _ _ h => Option.some.inj h) r s a c
 theorem collision_rejected : Not (forall (r s : Bool -> Bool -> Prop) (a c : Bool), (Exists fun p => Lift (fun _ : Bool => ()) (fun _ : Bool => ()) r () p /\ Lift (fun _ : Bool => ()) (fun _ : Bool => ()) s p ()) <-> Exists fun b => r a b /\ s b c) := by
  intro h
  have e := (universal (fun _ : Bool => ())).mpr h false true rfl
  cases e
#print axioms infinite_domain
#print axioms collision_rejected
end IndependentTest
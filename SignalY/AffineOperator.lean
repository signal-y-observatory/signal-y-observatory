import SignalY.AffineHermitianDisplacement
namespace SignalY.AffineOperator
open SignalY.AffineHermitianFixed

def Preserves {n m : Nat} (f : Fixed n → Fixed m) : Prop :=
  ∀ a b c, f (moveFixed a b c) = moveFixed (f a) (f b) (f c)

def Locked {n : Nat} (r : Fixed n) := {p : Fixed n × Fixed n // p.2 = addFixed p.1 r}
def encode {n : Nat} (r a : Fixed n) : Locked r := ⟨(a,addFixed a r),rfl⟩
def decode {n : Nat} {r : Fixed n} (p : Locked r) : Fixed n := p.val.1
theorem decode_encode {n : Nat} (r a : Fixed n) : decode (encode r a) = a := rfl
theorem encode_decode {n : Nat} {r : Fixed n} (p : Locked r) : encode r (decode p) = p := by
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · exact p.property.symm
def lift {n : Nat} {r : Fixed n} (f : Fixed n → Fixed n) (p : Locked r) : Locked r :=
  encode r (f (decode p))
theorem lift_identity {n : Nat} {r : Fixed n} (p : Locked r) : lift id p = p :=
  encode_decode p
theorem lift_composition {n : Nat} {r : Fixed n} (f g : Fixed n → Fixed n) (p : Locked r) :
    lift f (lift g p) = lift (fun x => f (g x)) p := rfl
theorem lift_locked {n : Nat} {r : Fixed n} (f : Fixed n → Fixed n) (p : Locked r) :
    (lift f p).val.2 = addFixed (lift f p).val.1 r := (lift f p).property
def Adjoint {n m : Nat} (f : Fixed n → Fixed m) (g : Fixed m → Fixed n) : Prop :=
  ∀ a b, innerFixed (f a) b = innerFixed a (g b)
theorem adjoint_composition {n m k : Nat}
    (f : Fixed n → Fixed m) (fa : Fixed m → Fixed n)
    (g : Fixed m → Fixed k) (ga : Fixed k → Fixed m)
    (hf : Adjoint f fa) (hg : Adjoint g ga) :
    Adjoint (fun a => g (f a)) (fun b => fa (ga b)) := by
  intro a b
  exact (hg (f a) b).trans (hf a (ga b))
#print axioms encode_decode
#print axioms lift_identity
#print axioms lift_composition
#print axioms lift_locked
#print axioms adjoint_composition
end SignalY.AffineOperator

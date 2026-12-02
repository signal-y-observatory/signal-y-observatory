import SignalY.AffineEuclideanRecovery
namespace SignalY.Construction
def productMap {A B C D : Type} (f : A → C) (g : B → D) (p : A × B) : C × D := (f p.1,g p.2)
theorem product_recovery {A B C D : Type} (s : A → C) (r : C → A)
    (t : B → D) (q : D → B) (h : ∀ a, r (s a)=a) (k : ∀ b, q (t b)=b)
    (p : A × B) : productMap r q (productMap s t p)=p := by
  cases p with
  | mk a b => simp [productMap,h,k]
theorem product_span {A B C D : Type} (s : A → C) (r : C → A)
    (t : B → D) (q : D → B) (P : C → Prop) (Q : D → Prop)
    (h : ∀ x, P x → s (r x)=x) (k : ∀ y, Q y → t (q y)=y)
    (p : C × D) (hp : P p.1 ∧ Q p.2) :
    productMap s t (productMap r q p)=p := by
  cases p with
  | mk x y => exact Prod.ext (h x hp.1) (k y hp.2)
#print axioms product_recovery
#print axioms product_span
end SignalY.Construction

namespace SignalY.Construction
def productNorm {A B : Type} (n : A → Int) (m : B → Int) (p : A × B) : Int := n p.1+m p.2
theorem product_norm_nonnegative {A B : Type} (n : A → Int) (m : B → Int)
    (hn : ∀ a, 0 ≤ n a) (hm : ∀ b, 0 ≤ m b) (p : A × B) :
    0 ≤ productNorm n m p := Int.add_nonneg (hn p.1) (hm p.2)
theorem product_norm_zero {A B : Type} (n : A → Int) (m : B → Int)
    (hn : ∀ a, 0 ≤ n a) (hm : ∀ b, 0 ≤ m b) (p : A × B) :
    productNorm n m p = 0 ↔ n p.1=0 ∧ m p.2=0 := by
  have h := hn p.1
  have k := hm p.2
  unfold productNorm
  omega
#print axioms product_norm_nonnegative
#print axioms product_norm_zero
end SignalY.Construction

namespace SignalY.Construction
open SignalY.AffineEuclideanRecovery SignalY.Recovery SignalY.RecursiveAffine SignalY.AffineProjection SignalY.ThreeLatticeSequence SignalY.AffineLockedLattice
theorem product_locked_cycle {A B C D : Type} (s : A → C) (r : C → A)
    (t : B → D) (q : D → B) (P : C → Prop) (Q : D → Prop)
    (hs : ∀ x, P x → s (r x)=x) (ht : ∀ y, Q y → t (q y)=y)
    (pack : A × B → List Int) (v : C × D) (hv : P v.1 ∧ Q v.2)
    {n k : Nat} (l : LockedState Nat Int (coefficientRoot (pack (productMap r q v))) (k+n))
    (p : Word n) (i : Nat) (a b : Int)
    (h : (advance l).relation i a)
    (hc : encode (SignalY.FastWidth.width (signedCode a))
      (SignalY.ExtendedCarrier.carrier (SignalY.FastWidth.width (signedCode a)) (signedCode a)) = signedCode b) :
    productMap s t (productMap r q v) = v ∧
    (advance l).relation = coefficientRoot (pack (productMap r q v)) ∧
    (exactStage n k l.carrier p ↔ (advance l).carrier p) ∧
    ((advance l).carrier p ↔ Hull (Image n k l.carrier) p) ∧
    (pack (productMap r q v))[i]? = some b :=
  recovered_family_cycle (productMap s t) (productMap r q) pack v
    (product_span s r t q P Q hs ht v hv) l p i a b h hc
#print axioms product_locked_cycle
end SignalY.Construction

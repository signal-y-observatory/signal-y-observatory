import SignalY.AffineSignedResidue
namespace SignalY.AffineResidueRelation
open SignalY.AffineSignedResidue
abbrev Bounded (h : Int) := {a : Int // -h ≤ a ∧ a ≤ h}
def observe {h : Int} (m : Int) (a : Bounded h) : Int := a.val % m
theorem observe_injective {h m : Int} (hm : 2*h < m) :
    Function.Injective (observe (h:=h) m) := by
  intro a b e
  apply Subtype.ext
  exact bounded_unique m h a.val b.val hm a.property b.property e

def transport {h k : Int} (m : Int) (R : Tracework.Rel (Bounded h) (Bounded k)) :
    Tracework.Rel Int Int :=
  fun x y => ∃ a b, R a b ∧ observe m a=x ∧ observe m b=y

theorem composition {h j k m : Int} (hm : 2*j < m)
    (R : Tracework.Rel (Bounded h) (Bounded j))
    (S : Tracework.Rel (Bounded j) (Bounded k)) (x z : Int) :
    Tracework.comp (transport m R) (transport m S) x z ↔
      transport m (Tracework.comp R S) x z := by
  constructor
  · rintro ⟨y,⟨a,b,hr,ha,hb⟩,⟨c,d,hs,hc,hd⟩⟩
    have e := observe_injective hm (hb.trans hc.symm)
    subst c
    exact ⟨a,d,⟨b,hr,hs⟩,ha,hd⟩
  · rintro ⟨a,d,⟨b,hr,hs⟩,ha,hd⟩
    exact ⟨observe m b,⟨a,b,hr,ha,rfl⟩,⟨b,d,hs,rfl,hd⟩⟩

theorem exact_relation {h k m : Int} (hh : 2*h < m) (hk : 2*k < m)
    (R : Tracework.Rel (Bounded h) (Bounded k)) (a : Bounded h) (b : Bounded k) :
    transport m R (observe m a) (observe m b) ↔ R a b := by
  constructor
  · rintro ⟨c,d,hr,hc,hd⟩
    have e := observe_injective hh hc
    have f := observe_injective hk hd
    subst c
    subst d
    exact hr
  · intro hr
    exact ⟨a,b,hr,rfl,rfl⟩
#print axioms composition
#print axioms exact_relation
end SignalY.AffineResidueRelation

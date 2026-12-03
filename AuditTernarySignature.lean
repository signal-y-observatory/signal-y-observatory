import AuditTernaryTransient
namespace SignalY.Audit.TernaryRule
open Tracework.RecursiveGrowth
def returnsAt {n : Nat} (p : Rule n) (a : Space n) (k l : Nat) : Prop :=
  0<l ∧ iterateEval p (k+l) a=iterateEval p k a
def periodicAt {n : Nat} (p : Rule n) (a : Space n) (k : Nat) : Prop :=
  ∃ l, returnsAt p a k l
theorem least_bounded (P : Nat → Prop) (b : Nat) (h : ∃ j, j≤b ∧ P j) :
    ∃ m, P m ∧ m≤b ∧ ∀ j, P j → m≤j := by
  induction b with
  | zero =>
    obtain ⟨j,hj,hp⟩ := h
    have e : j=0 := by omega
    subst j
    exact ⟨0,hp,by omega,fun j _ => Nat.zero_le j⟩
  | succ b ih =>
    by_cases he : ∃ j, j≤b ∧ P j
    · obtain ⟨m,hm,hmb,hmin⟩ := ih he
      exact ⟨m,hm,by omega,hmin⟩
    · obtain ⟨j,hj,hp⟩ := h
      have e : j=b+1 := by
        apply Classical.byContradiction
        intro hn
        exact he ⟨j,by omega,hp⟩
      exact ⟨j,hp,hj,by intro z hz; apply Classical.byContradiction; intro hn; exact he ⟨z,by omega,hz⟩⟩

def canonicalSignature {n : Nat} (p : Rule n) (a : Space n) (mu lam : Nat) : Prop :=
  returnsAt p a mu lam ∧
  (∀ k, periodicAt p a k → mu≤k) ∧
  (∀ l, returnsAt p a mu l → lam≤l)

theorem canonical_exists {n : Nat} (p : Rule n) (a : Space n) :
    ∃ mu lam, canonicalSignature p a mu lam ∧ mu≤n := by
  obtain ⟨l,hl,hb,he⟩ := dimension_period p a
  have hp : periodicAt p a n := ⟨l,hl,by simpa using he 0⟩
  obtain ⟨mu,hm,hmb,hmin⟩ := least_bounded (periodicAt p a) n ⟨n,by omega,hp⟩
  obtain ⟨j,hj⟩ := hm
  obtain ⟨lam,hr,_,hlmin⟩ := least_bounded (returnsAt p a mu) j ⟨j,by omega,hj⟩
  exact ⟨mu,lam,⟨hr,hmin,hlmin⟩,hmb⟩

theorem canonical_unique {n : Nat} (p : Rule n) (a : Space n) (m l m' l' : Nat)
    (h : canonicalSignature p a m l) (h' : canonicalSignature p a m' l') :
    m=m' ∧ l=l' := by
  have e : m=m' := Nat.le_antisymm (h.2.1 m' ⟨l',h'.1⟩) (h'.2.1 m ⟨l,h.1⟩)
  subst m'
  exact ⟨rfl,Nat.le_antisymm (h.2.2 l' h'.1) (h'.2.2 l h.1)⟩

theorem canonical_continuation {n : Nat} (p : Rule n) (a : Space n) (m l : Nat)
    (h : canonicalSignature p a m l) (s : Nat) :
    iterateEval p (m+s+l) a=iterateEval p (m+s) a := by
  have e : m+s+l=m+l+s := by omega
  rw [e,iterate_add p (m+l) s,h.1.2,iterate_add p m s]

#print axioms canonical_exists
#print axioms canonical_unique
#print axioms canonical_continuation
end SignalY.Audit.TernaryRule
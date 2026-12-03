import AuditTernaryDigitOrbit
namespace SignalY.Audit.TernaryRule
open Tracework.RecursiveGrowth

def finiteAdmission {n : Nat} (p : Rule n) (a : Space n) (m l : Nat) : Prop :=
  returnsAt p a m l ∧
  Function.Injective (fun i : Fin (m+l) => iterateEval p i.val a)

theorem finite_admission_exact {n : Nat} (p : Rule n) (a : Space n) (m l : Nat) :
    finiteAdmission p a m l ↔ canonicalSignature p a m l := by
  constructor
  · intro h
    obtain ⟨u,v,hc,_⟩ := canonical_exists p a
    have hm : u≤m := hc.2.1 m ⟨l,h.1⟩
    have hd : m+l≤u+v := by
      apply Classical.byContradiction
      intro hn
      have ht : u+v<m+l := by omega
      have hu : u<m+l := by omega
      have e := h.2 (a₁ := ⟨u+v,ht⟩) (a₂ := ⟨u,hu⟩) hc.1.2
      have ee := congrArg Fin.val e
      change u+v=u at ee
      have hv := hc.1.1
      omega
    have hd' : u+v≤m+l := by
      apply Classical.byContradiction
      intro hn
      have ht : m+l<u+v := by omega
      have hmi : m<u+v := by have := h.1.1; omega
      have e := orbit_history_distinct p a u v hc
        (a₁ := ⟨m+l,ht⟩) (a₂ := ⟨m,hmi⟩) h.1.2
      have ee := congrArg Fin.val e
      change m+l=m at ee
      have hl := h.1.1
      omega
    have ht : m+l=u+v := by omega
    have hu : u<m+l := by have := hc.1.1; omega
    have hmi : m<m+l := by have := h.1.1; omega
    have e : iterateEval p u a=iterateEval p m a :=
      hc.1.2.symm.trans ((congrArg (fun k => iterateEval p k a) ht.symm).trans h.1.2)
    have ei := h.2 (a₁ := ⟨u,hu⟩) (a₂ := ⟨m,hmi⟩) e
    have em : u=m := congrArg Fin.val ei
    have el : v=l := by omega
    subst m
    subst l
    exact hc
  · intro h
    exact ⟨h.1,orbit_history_distinct p a m l h⟩
#print axioms finite_admission_exact
end SignalY.Audit.TernaryRule
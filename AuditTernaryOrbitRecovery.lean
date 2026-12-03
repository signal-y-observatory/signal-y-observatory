import AuditTernarySignature
namespace SignalY.Audit.TernaryRule
open Tracework.RecursiveGrowth

def orbitIndex (m l k : Nat) : Nat :=
  if k<m then k else m+(k-m)%l

theorem orbitIndex_bound (m l k : Nat) (hl : 0<l) :
    orbitIndex m l k < m+l := by
  unfold orbitIndex
  split
  · omega
  · have h := Nat.mod_lt (k-m) hl
    omega

theorem periodic_reduce {n : Nat} (p : Rule n) (a : Space n) (m l : Nat)
    (h : canonicalSignature p a m l) (s q : Nat) :
    iterateEval p (m+s+q*l) a=iterateEval p (m+s) a := by
  induction q with
  | zero => simp
  | succ q ih =>
    have e : m+s+(q+1)*l=m+(s+q*l)+l := by rw [Nat.succ_mul]; omega
    rw [e,canonical_continuation p a m l h (s+q*l)]
    simpa only [Nat.add_assoc] using ih

theorem orbit_recover {n : Nat} (p : Rule n) (a : Space n) (m l : Nat)
    (h : canonicalSignature p a m l) (k : Nat) :
    iterateEval p k a=iterateEval p (orbitIndex m l k) a := by
  unfold orbitIndex
  split
  · rfl
  · rename_i hk
    have he := Nat.mod_add_div (k-m) l
    have eq : k=m+(k-m)%l+((k-m)/l)*l := by
      rw [Nat.mul_comm ((k-m)/l) l]
      omega
    calc
      iterateEval p k a = iterateEval p (m+(k-m)%l+((k-m)/l)*l) a := congrArg (fun j => iterateEval p j a) eq
      _ = iterateEval p (m+(k-m)%l) a := periodic_reduce p a m l h ((k-m)%l) ((k-m)/l)

theorem orbit_history_distinct {n : Nat} (p : Rule n) (a : Space n) (m l : Nat)
    (h : canonicalSignature p a m l) :
    Function.Injective (fun i : Fin (m+l) => iterateEval p i.val a) := by
  intro i j e
  apply Fin.ext
  apply Classical.byContradiction
  intro hn
  have hc (u v : Fin (m+l)) (huv : u.val<v.val)
      (he : iterateEval p u.val a=iterateEval p v.val a) : False := by
    have hr : returnsAt p a u.val (v.val-u.val) := by
      constructor
      · omega
      · have eq : u.val+(v.val-u.val)=v.val := by omega
        rw [eq]
        exact he.symm
    have hm := h.2.1 u.val ⟨_,hr⟩
    have hv : returnsAt p a m (v.val-u.val) := by
      constructor
      · omega
      · have hh : iterateEval p (m+(v.val-u.val)+(u.val-m)) a =
            iterateEval p (m+(u.val-m)) a := by
          have e1 : m+(v.val-u.val)+(u.val-m)=v.val := by omega
          have e2 : m+(u.val-m)=u.val := by omega
          rw [e1,e2]
          exact he.symm
        have hp : m+(v.val-u.val) < m+l := by omega
        -- cancellation on the cycle via a full return
        have h1 := canonical_continuation p a m l h (v.val-u.val)
        have h0 := canonical_continuation p a m l h 0
        have hd : m+(v.val-u.val)+l =
            (m+(v.val-u.val)+(u.val-m))+(l-(u.val-m)) := by omega
        have hd0 : m+0+l =
            (m+(u.val-m))+(l-(u.val-m)) := by omega
        rw [hd,iterate_add] at h1
        rw [hd0,iterate_add] at h0
        rw [← h1,hh,h0]
        rfl
    have hmin := h.2.2 _ hv
    omega
  have ht : i.val<j.val ∨ j.val<i.val := by omega
  exact ht.elim (fun q => hc i j q e) (fun q => hc j i q e.symm)

#print axioms orbit_recover
#print axioms orbit_history_distinct
end SignalY.Audit.TernaryRule
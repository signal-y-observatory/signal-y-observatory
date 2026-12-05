import SignalY.AssociativeIdealGate

/-! §7.326.4: track the side of coset transport, and keep the BCH
correspondence external to the checked polynomial-closure statements. -/
namespace SignalY.CoordinateStability
open SignalY.AffineSections SignalY.NestedAffineFibers
open SignalY.InvisibleEndomorphisms SignalY.OrderLoweringFiltration
open SignalY.InvisibleAutomorphismFiltration SignalY.SplitSocleLifting SignalY.ExactGroupCommutator
open SignalY.UniformMaximalExponent SignalY.AdditiveCentralTests SignalY.AssociativeIdealGate
open scoped SignalY.AffineSections
variable {G : Type u} [Carrier G]
local instance (p : Nat) : Carrier (InvisibleMap p G) := invisibleCarrier p

def leftMove (p : Nat) (t : Lift (G := G)) (d : InvisibleMap p G) : InvisibleMap p G :=
  ⟨compEnd t.forward d.val,(level_ideal d.property t.forward).1⟩

def rightMove (p : Nat) (t : Lift (G := G)) (d : InvisibleMap p G) : InvisibleMap p G :=
  ⟨compEnd d.val t.forward,(level_ideal d.property t.forward).2⟩

theorem leftMove_injective (p : Nat) (t : Lift (G := G)) : Function.Injective (leftMove p t) := by
  intro d c eq
  apply Subtype.ext
  apply obs_ext
  intro x
  have h := congrArg (fun y : InvisibleMap p G => y.val.map x) eq
  change t.forward.map (d.val.map x) = t.forward.map (c.val.map x) at h
  simpa only [t.left] using congrArg t.backward.map h

theorem rightMove_injective (p : Nat) (t : Lift (G := G)) : Function.Injective (rightMove p t) := by
  intro d c eq
  apply Subtype.ext
  apply obs_ext
  intro x
  have h := congrArg (fun y : InvisibleMap p G => y.val.map (t.backward.map x)) eq
  change d.val.map (t.forward.map (t.backward.map x)) = c.val.map (t.forward.map (t.backward.map x)) at h
  rwa [t.right] at h

theorem left_exact (p a : Nat) (all : ∀ x : G, Killed p a x) (n m : InvisibleMap p G) :
    leftMove p (nearUnit p a all n.val n.property) (adj p (adjInverse p a all n) m) = diff m n := by
  let t := nearUnit p a all n.val n.property
  let d := adj p (adjInverse p a all n) m
  apply Subtype.ext
  apply obs_ext
  intro x
  change t.forward.map (d.val.map x) = (diff m n).val.map x
  have eq : d.val.map x = diff (t.backward.map ((near m.val).map x)) x := by
    have h := adj_replay p (adjInverse p a all n) m x
    rw [inverse_replays] at h
    change x ⋆ₐ d.val.map x = _ at h
    rw [← h,Carrier.comm x,diff,Carrier.assoc,Carrier.rightInv,Carrier.rightZero]
  rw [eq,map_diff,t.right,inv_diff_map]
  change diff (x ⋆ₐ m.val.map x) (x ⋆ₐ n.val.map x) = _
  exact diff_common_add _ _ _

theorem right_exact (p a : Nat) (all : ∀ x : G, Killed p a x) (n m : InvisibleMap p G) :
    rightMove p (nearUnit p a all n.val n.property) (adj p m (adjInverse p a all n)) = diff m n := by
  let t := nearUnit p a all n.val n.property
  let d := adj p m (adjInverse p a all n)
  apply Subtype.ext
  apply obs_ext
  intro x
  change d.val.map (t.forward.map x) = (diff m n).val.map x
  have h := adj_replay p m (adjInverse p a all n) (t.forward.map x)
  rw [inverse_replays,t.left] at h
  change t.forward.map x ⋆ₐ d.val.map (t.forward.map x) = (near m.val).map x at h
  have e := congrArg (fun y => diff y (t.forward.map x)) h
  have cancel (b c : G) : diff (b ⋆ₐ c) b = c := by
    rw [Carrier.comm b,diff,Carrier.assoc,Carrier.rightInv,Carrier.rightZero]
  rw [cancel] at e
  rw [e,inv_diff_map]
  change diff (x ⋆ₐ m.val.map x) (x ⋆ₐ n.val.map x) = _
  exact diff_common_add _ _ _

theorem left_coset_gate (p a : Nat) (all : ∀ x : G, Killed p a x)
    (L : Subgroup (InvisibleMap p G)) (n m : InvisibleMap p G) :
    L.mem (adj p (adjInverse p a all n) m) ↔
      ∃ d, L.mem d ∧ leftMove p (nearUnit p a all n.val n.property) d = diff m n := by
  constructor
  · intro h
    exact ⟨_,h,left_exact p a all n m⟩
  · rintro ⟨d,hd,eq⟩
    exact (leftMove_injective p _ (eq.trans (left_exact p a all n m).symm)) ▸ hd

theorem right_coset_gate (p a : Nat) (all : ∀ x : G, Killed p a x)
    (L : Subgroup (InvisibleMap p G)) (n m : InvisibleMap p G) :
    L.mem (adj p m (adjInverse p a all n)) ↔
      ∃ d, L.mem d ∧ rightMove p (nearUnit p a all n.val n.property) d = diff m n := by
  constructor
  · intro h
    exact ⟨_,h,right_exact p a all n m⟩
  · rintro ⟨d,hd,eq⟩
    exact (rightMove_injective p _ (eq.trans (right_exact p a all n m).symm)) ▸ hd

theorem left_stability_exact (p a : Nat) (all : ∀ x : G, Killed p a x)
    (L : Subgroup (InvisibleMap p G)) (n : InvisibleMap p G) :
    (∀ m, L.mem (adj p (adjInverse p a all n) m) ↔ L.mem (diff m n)) ↔
    (∀ d, L.mem d ↔ L.mem (leftMove p (nearUnit p a all n.val n.property) d)) := by
  constructor
  · intro h d
    have e := h (adj p n d)
    rw [← adj_assoc, (adj_inverse_laws p a all n).2,adj_lid] at e
    have hh := left_exact p a all n (adj p n d)
    rw [← adj_assoc, (adj_inverse_laws p a all n).2,adj_lid] at hh
    rwa [← hh] at e
  · intro h m
    have e := h (adj p (adjInverse p a all n) m)
    rwa [left_exact] at e

theorem right_stability_exact (p a : Nat) (all : ∀ x : G, Killed p a x)
    (L : Subgroup (InvisibleMap p G)) (n : InvisibleMap p G) :
    (∀ m, L.mem (adj p m (adjInverse p a all n)) ↔ L.mem (diff m n)) ↔
    (∀ d, L.mem d ↔ L.mem (rightMove p (nearUnit p a all n.val n.property) d)) := by
  constructor
  · intro h d
    have e := h (adj p d n)
    rw [adj_assoc,(adj_inverse_laws p a all n).1,adj_rid] at e
    have hh := right_exact p a all n (adj p d n)
    rw [adj_assoc,(adj_inverse_laws p a all n).1,adj_rid] at hh
    rwa [← hh] at e
  · intro h m
    have e := h (adj p m (adjInverse p a all n))
    rwa [right_exact] at e

def PrimeBase (p : Nat) := 1<p ∧ ∀ d, d∣p → d=1 ∨ d=p
def fact : Nat → Nat | 0 => 1 | n+1 => (n+1)*fact n

theorem small_denominator_coprime {p n : Nat} (hp : PrimeBase p) (hn : 0<n) (h : n<p) :
    Nat.gcd p n = 1 := by
  apply Nat.gcd_eq_one_iff.2
  intro d dp dn
  rcases hp.2 d dp with he | he
  · exact he
  · subst d
    have le := Nat.le_of_dvd hn dn
    omega

theorem factorial_coprime {p n : Nat} (hp : PrimeBase p) (h : n<p) :
    Nat.gcd p (fact n) = 1 := by
  induction n with
  | zero => simp [fact]
  | succ n ih =>
    rw [fact,Nat.gcd_mul_right_right_of_gcd_eq_one (small_denominator_coprime hp (by omega) h)]
    exact ih (by omega)

theorem denominator_gate {p a n : Nat} (hp : PrimeBase p) (hpa : a<p) (hn : 0<n) (small : n<a) :
    Nat.gcd (p^a) n = 1 ∧ Nat.gcd (p^a) (fact n) = 1 :=
  ⟨Nat.gcd_pow_left_of_gcd_eq_one (small_denominator_coprime hp hn (by omega)),
    Nat.gcd_pow_left_of_gcd_eq_one (factorial_coprime hp (by omega))⟩

theorem coprime_modular_inverse (m d : Nat) (hm : 1<m) (hg : Nat.gcd m d=1) :
    ∃ r : Fin m, d*r.val % m = 1 := by
  let f (r : Fin m) : Fin m := ⟨d*r.val%m,Nat.mod_lt _ (by omega)⟩
  have increasing (x y : Fin m) (le : y.val ≤ x.val) (e : f x=f y) : x=y := by
    have h : d*x.val % m = d*y.val % m := congrArg Fin.val e
    have hh : ((d*x.val : Nat):Int) % (m:Int) = ((d*y.val : Nat):Int) % (m:Int) := by
      simp only [← Int.natCast_emod]
      exact congrArg Int.ofNat h
    have hdiv := (SignalY.UniformCentralStages.mod_eq_iff_diff m _ _).1 hh
    have dd : m ∣ d*(x.val-y.val) := by
      apply Int.ofNat_dvd.1
      rwa [Nat.mul_sub,Int.natCast_sub (Nat.mul_le_mul_left d le)]
    have dv := (Nat.dvd_gcd_mul_iff_dvd_mul (k:=m) (n:=d) (m:=x.val-y.val)).2 dd
    rw [hg,Nat.one_mul] at dv
    have less : x.val-y.val<m := by have hx := x.isLt; omega
    have zz := Nat.mod_eq_zero_of_dvd dv
    rw [Nat.mod_eq_of_lt less] at zz
    exact Fin.ext (by omega)
  have injective : Function.Injective f := by
    intro x y e
    rcases Nat.le_total y.val x.val with h | h
    · exact increasing x y h e
    · exact (increasing y x h e.symm).symm
  let one : Fin m := ⟨1,hm⟩
  apply Classical.byContradiction
  intro absent
  have no : ∀ x, f x ≠ one := fun x h => absent ⟨x,congrArg Fin.val h⟩
  let l := List.finRange m
  have nd : (l.map f).Nodup := List.pairwise_map.mpr
    ((List.nodup_finRange m).imp (fun {_ _} ne he => ne (injective he)))
  have incl : l.map f ⊆ l.erase one := by
    intro z hz
    obtain ⟨x,_,rfl⟩ := List.mem_map.1 hz
    exact (List.mem_erase_of_ne (no x)).2 (List.mem_finRange _)
  have len := nd.length_le_of_subset incl
  rw [List.length_map,List.length_erase_of_mem (List.mem_finRange one)] at len
  have hp : 0< l.length := List.length_pos_of_mem (List.mem_finRange one)
  dsimp [l] at len hp
  omega

theorem factorial_and_log_units {p a n : Nat} (hp : PrimeBase p) (hpa : a<p)
    (hn : 0<n) (small : n<a) :
    (∃ r : Fin (p^a), n*r.val % p^a=1) ∧
    (∃ r : Fin (p^a), fact n*r.val % p^a=1) := by
  have m : 1<p^a := by
    have eq := Nat.pow_lt_pow_right hp.1 (show 0<a by omega)
    simpa using eq
  have h := denominator_gate hp hpa hn small
  exact ⟨coprime_modular_inverse _ _ m h.1,coprime_modular_inverse _ _ m h.2⟩

theorem two_nonunit (a : Nat) (ha : 0<a) (r : Nat) :
    (2*r) % 2^a ≠ 1 := by
  intro h
  have div : 2 ∣ 2^a := by simpa using Nat.pow_dvd_pow 2 (show 1≤a by omega)
  have h' := (Nat.dvd_mod_iff div).2 (Nat.dvd_mul_right 2 r)
  rw [h] at h'
  have f : ¬ 2 ∣ 1 := by decide
  exact f h'

def scalarMultiple (p r : Nat) (n : InvisibleMap p G) : InvisibleMap p G := by
  refine ⟨scalarEnd r n.val,fun x hx => ?_⟩
  rw [scalarEnd_map,n.property x hx,SignalY.PrimarySocleObservation.multiple_zero]

theorem subgroup_multiple (p : Nat) (L : Subgroup (InvisibleMap p G)) (r : Nat)
    (n : InvisibleMap p G) (hn : L.mem n) : L.mem (scalarMultiple p r n) := by
  induction r with
  | zero => exact L.zero
  | succ r ih => exact L.add ih hn

def positivePower (p : Nat) (n : InvisibleMap p G) : Nat → InvisibleMap p G
  | 0 => n
  | k+1 => prod p n (positivePower p n k)

def PowerClosed (p : Nat) (L : Subgroup (InvisibleMap p G)) :=
  ∀ n, L.mem n → ∀ k, L.mem (positivePower p n k)

def evalTerms (p : Nat) (n : InvisibleMap p G) : List (Nat × Nat × Bool) → InvisibleMap p G
  | [] => Carrier.z
  | (k,r,neg) :: tail =>
    let t := scalarMultiple p r (positivePower p n k)
    (if neg then ∼t else t) ⋆ₐ evalTerms p n tail

theorem power_closed_polynomial (p : Nat) (L : Subgroup (InvisibleMap p G))
    (closed : PowerClosed p L) (coeffs : List (Nat × Nat × Bool)) {n : InvisibleMap p G}
    (hn : L.mem n) : L.mem (evalTerms p n coeffs) := by
  induction coeffs with
  | nil => exact L.zero
  | cons term tail ih =>
    rcases term with ⟨k,r,neg⟩
    have h := subgroup_multiple p L r (positivePower p n k) (closed n hn k)
    apply L.add _ ih
    split
    · exact L.neg h
    · exact h

/-- The inverse identity comes from the exp/log theorem, not from
power closure. This theorem transports membership once it is supplied. -/
theorem conditional_log_membership (p : Nat) (L : Subgroup (InvisibleMap p G))
    (closed : PowerClosed p L) (exp log : List (Nat × Nat × Bool))
    (inverse : ∀ n : InvisibleMap p G, evalTerms p (evalTerms p n log) exp = n) (n : InvisibleMap p G) :
    L.mem (evalTerms p n log) ↔ L.mem n := by
  constructor
  · intro h
    have hx := power_closed_polynomial p L closed exp h
    rwa [inverse] at hx
  · exact power_closed_polynomial p L closed log

structure TaylorUnits (p a : Nat) where
  expInv : Fin (a-1) → Fin (p^a)
  logInv : Fin (a-1) → Fin (p^a)
  exp_ok : ∀ j, fact (j.val+1)*(expInv j).val % p^a=1
  log_ok : ∀ j, (j.val+1)*(logInv j).val % p^a=1

theorem taylor_units_exist (p a : Nat) (hp : PrimeBase p) (h : a<p) :
    Nonempty (TaylorUnits p a) := by
  classical
  have units (j : Fin (a-1)) := factorial_and_log_units hp h (n:=j.val+1)
    (by omega) (by have hj := j.isLt; omega)
  exact ⟨⟨fun j => Classical.choose (units j).2,fun j => Classical.choose (units j).1,
    fun j => Classical.choose_spec (units j).2,fun j => Classical.choose_spec (units j).1⟩⟩

def expTerms {p a : Nat} (w : TaylorUnits p a) : List (Nat × Nat × Bool) :=
  (List.finRange (a-1)).map (fun j => (j.val,(w.expInv j).val,false))

def logTerms {p a : Nat} (w : TaylorUnits p a) : List (Nat × Nat × Bool) :=
  (List.finRange (a-1)).map (fun j => (j.val,(w.logInv j).val,decide (j.val%2=1)))

theorem conditional_taylor_membership (p a : Nat) (w : TaylorUnits p a)
    (L : Subgroup (InvisibleMap p G)) (closed : PowerClosed p L)
    (inverse : ∀ n : InvisibleMap p G, evalTerms p (evalTerms p n (logTerms w)) (expTerms w) = n)
    (n : InvisibleMap p G) :
    L.mem (evalTerms p n (logTerms w)) ↔ L.mem n :=
  conditional_log_membership p L closed (expTerms w) (logTerms w) inverse n

#print axioms left_coset_gate
#print axioms right_stability_exact
#print axioms denominator_gate
#print axioms factorial_and_log_units
#print axioms two_nonunit
#print axioms taylor_units_exist
#print axioms conditional_taylor_membership
end SignalY.CoordinateStability

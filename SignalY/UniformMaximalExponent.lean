import SignalY.ExactGroupCommutator

/-! §7.324.2: a sharp commutator length when two components attain the maximum. -/
namespace SignalY.UniformMaximalExponent
open SignalY.AffineSections SignalY.NestedAffineFibers SignalY.PrimarySocleObservation
open SignalY.PrimaryHeightFiltration SignalY.FlagCompatiblePrivateAlignment
open SignalY.InvisibleEndomorphisms SignalY.OrderLoweringFiltration SignalY.SocleAutomorphismLift
open SignalY.InvisibleAutomorphismFiltration SignalY.SplitSocleLifting SignalY.ExactGroupCommutator
open scoped SignalY.AffineSections
variable {G : Type u} [Carrier G]

abbrev InvisibleMap (p : Nat) (G : Type u) [Carrier G] :=
  {n : Observation G G // KillsLevel p 1 n}

def groupStep (p a : Nat) (all : ∀ x : G, Killed p a x)
    (n m : InvisibleMap p G) : InvisibleMap p G :=
  ⟨groupDisplacement (nearUnit p a all n.val n.property) (nearUnit p a all m.val m.property),
    descending (show 1 ≤ 1+1 by decide)
      (group_displacement_level _ _ rfl rfl n.property m.property)⟩

def groupChain (p a : Nat) (all : ∀ x : G, Killed p a x)
    (n : InvisibleMap p G) : List (InvisibleMap p G) → InvisibleMap p G
  | [] => n
  | m :: ms => groupChain p a all (groupStep p a all n m) ms

def ringChain (n : Observation G G) : List (Observation G G) → Observation G G
  | [] => n
  | m :: ms => ringChain (ringBracket n m) ms

theorem group_chain_level (p a : Nat) (all : ∀ x : G, Killed p a x)
    (n : InvisibleMap p G) (fs : List (InvisibleMap p G)) (k : Nat)
    (hn : KillsLevel p k n.val) :
    KillsLevel p (k+fs.length) (groupChain p a all n fs).val := by
  induction fs generalizing n k with
  | nil => exact hn
  | cons m ms ih =>
    have h := ih (groupStep p a all n m) (k+1)
      (group_displacement_level _ _ rfl rfl hn m.property)
    simpa [groupChain,List.length_cons,Nat.add_assoc,Nat.add_comm 1] using h

theorem ring_chain_level (p : Nat) (n : Observation G G) (fs : List (Observation G G))
    (k : Nat) (hn : KillsLevel p k n)
    (each : ∀ f ∈ fs, KillsLevel p 1 f) : KillsLevel p (k+fs.length) (ringChain n fs) := by
  induction fs generalizing n k with
  | nil => exact hn
  | cons m ms ih =>
    have h := ih (ringBracket n m) (k+1)
      (additive_commutator_level hn (each m (by simp))) (fun f hf => each f (by simp [hf]))
    simpa [ringChain,List.length_cons,Nat.add_assoc,Nat.add_comm 1] using h

theorem all_long_commutators_vanish (p a : Nat) (all : ∀ x : G, Killed p a x)
    (n : InvisibleMap p G) (fs : List (InvisibleMap p G)) (long : a ≤ 1+fs.length) :
    (∀ x, (groupChain p a all n fs).val.map x = Carrier.z) ∧
    (∀ x, (ringChain n.val (fs.map Subtype.val)).map x = Carrier.z) := by
  refine ⟨fun x => descending long (group_chain_level p a all n fs 1 n.property) x (all x),
    fun x => ?_⟩
  have h := ring_chain_level p n.val (fs.map Subtype.val) 1 n.property
    (fun f hf => by obtain ⟨w,_,rfl⟩ := List.mem_map.1 hf; exact w.property)
  exact descending (by simpa using long) h x (all x)

def properPair (p : Nat) (n d : Observation G G) :=
  ∀ x, n.map (n.map x) = Carrier.z ∧ d.map (n.map x) = Carrier.z ∧
    n.map (d.map x) = multiple p (n.map x)

theorem ring_recurrence {p : Nat} {n d : Observation G G} (hn : properPair p n d) (x : G) :
    (ringBracket n d).map x = multiple p (n.map x) := by
  change diff (n.map (d.map x)) (d.map (n.map x)) = _
  rw [(hn x).2.1,diff_zero,(hn x).2.2]

theorem diag_inverse_commutes {d : Observation G G} (s : Lift (G := G))
    (hs : s.forward.map = (near d).map) (x : G) :
    d.map (s.backward.map x) = s.backward.map (d.map x) := by
  have commute (y : G) : s.forward.map (d.map y) = d.map (s.forward.map y) := by
    rw [hs]
    change d.map y ⋆ₐ d.map (d.map y) = d.map (y ⋆ₐ d.map y)
    rw [d.mapAdd]
  have eq := congrArg s.backward.map (commute (s.backward.map x))
  rwa [s.left,s.right] at eq

theorem square_zero_inverse {n : Observation G G} (t : Lift (G := G))
    (ht : t.forward.map = (near n).map) (sq : ∀ x, n.map (n.map x) = Carrier.z) (x : G) :
    t.backward.map x = diff x (n.map x) := by
  have h : t.forward.map (diff x (n.map x)) = x := by
    rw [ht]
    change diff x (n.map x) ⋆ₐ n.map (diff x (n.map x)) = x
    rw [map_diff,sq,diff_zero,diff_recovers]
  simpa only [t.left] using (congrArg t.backward.map h).symm

theorem group_recurrence {p : Nat} {n d : Observation G G} (hn : properPair p n d)
    (t s : Lift (G := G)) (ht : t.forward.map = (near n).map)
    (hs : s.forward.map = (near d).map) (x : G) :
    (groupDisplacement t s).map x = multiple p (n.map (s.backward.map x)) := by
  rw [exact_identity t s n d ht hs,ring_recurrence hn]
  change multiple p (n.map (t.backward.map (s.backward.map x))) = _
  rw [square_zero_inverse t ht (fun y => (hn y).1),map_diff,(hn _).1,diff_zero]

theorem pair_stays_ring {p : Nat} {n d : Observation G G} (hn : properPair p n d) :
    properPair p (ringBracket n d) d := by
  intro x
  have z₁ (y : G) := (hn y).1
  have z₂ (y : G) := (hn y).2.1
  have h (y : G) := (hn y).2.2
  refine ⟨?_, ?_, ?_⟩
  · rw [ring_recurrence hn,ring_recurrence hn,map_multiple,z₁,multiple_zero,multiple_zero]
  · rw [ring_recurrence hn,map_multiple,z₂,multiple_zero]
  · rw [ring_recurrence hn,ring_recurrence hn,h]

theorem pair_stays_group {p : Nat} {n d : Observation G G} (hn : properPair p n d)
    (t s : Lift (G := G)) (ht : t.forward.map = (near n).map)
    (hs : s.forward.map = (near d).map) :
    properPair p (groupDisplacement t s) d := by
  have run (x : G) := group_recurrence hn t s ht hs x
  intro x
  have dz : d.map ((groupDisplacement t s).map x) = Carrier.z := by
    rw [run,map_multiple,(hn _).2.1,multiple_zero]
  have hx : s.backward.map ((groupDisplacement t s).map x) = (groupDisplacement t s).map x := by
    have h : s.forward.map ((groupDisplacement t s).map x) = (groupDisplacement t s).map x := by
      rw [hs]
      change (groupDisplacement t s).map x ⋆ₐ d.map ((groupDisplacement t s).map x) = _
      rw [dz,Carrier.rightZero]
    exact (congrArg s.backward.map h).symm.trans (s.left _)
  refine ⟨?_, dz, ?_⟩
  · rw [run,hx,run,map_multiple,(hn _).1,multiple_zero,multiple_zero]
  · rw [run,← diag_inverse_commutes s hs,(hn _).2.2,run]

def repeatedRing (n d : Observation G G) : Nat → Observation G G
  | 0 => n
  | k+1 => ringBracket (repeatedRing n d k) d

def repeatedGroup (p a : Nat) (all : ∀ x : G, Killed p a x)
    (n d : InvisibleMap p G) : Nat → InvisibleMap p G
  | 0 => n
  | k+1 => groupStep p a all (repeatedGroup p a all n d k) d

def forwardPath (s : Lift (G := G)) : Nat → G → G
  | 0, x => x
  | k+1, x => s.forward.map (forwardPath s k x)

theorem step_on_right (p k : Nat) (x : G) :
    multiple p (steps p k x) = steps p (k+1) x :=
  (steps_add p 1 k x).symm.trans (congrArg (fun i => steps p i x) (Nat.add_comm 1 k))

theorem repeated_ring_witness {p : Nat} {n d : Observation G G} (hn : properPair p n d)
    (k : Nat) (x : G) :
    properPair p (repeatedRing n d k) d ∧
      (repeatedRing n d k).map x = steps p k (n.map x) := by
  induction k with
  | zero => exact ⟨hn,rfl⟩
  | succ k ih =>
    refine ⟨pair_stays_ring ih.1,?_⟩
    change (ringBracket (repeatedRing n d k) d).map x = _
    rw [ring_recurrence ih.1,ih.2,step_on_right]

theorem repeated_group_witness (p a : Nat) (all : ∀ x : G, Killed p a x)
    (n d : InvisibleMap p G) (hn : properPair p n.val d.val) (k : Nat) (x : G) :
    let s := nearUnit p a all d.val d.property
    properPair p (repeatedGroup p a all n d k).val d.val ∧
      (repeatedGroup p a all n d k).val.map (forwardPath s k x) = steps p k (n.val.map x) := by
  let s := nearUnit p a all d.val d.property
  induction k with
  | zero => exact ⟨hn,rfl⟩
  | succ k ih =>
    let f := repeatedGroup p a all n d k
    let t := nearUnit p a all f.val f.property
    refine ⟨pair_stays_group ih.1 t s rfl rfl,?_⟩
    change (groupDisplacement t s).map (s.forward.map (forwardPath s k x)) = _
    rw [group_recurrence ih.1 t s rfl rfl,s.left,ih.2,step_on_right]

theorem ring_chain_append (n : Observation G G) (fs gs : List (Observation G G)) :
    ringChain n (fs ++ gs) = ringChain (ringChain n fs) gs := by
  induction fs generalizing n with
  | nil => rfl
  | cons f fs ih => exact ih (ringBracket n f)

theorem group_chain_append (p a : Nat) (all : ∀ x : G, Killed p a x)
    (n : InvisibleMap p G) (fs gs : List (InvisibleMap p G)) :
    groupChain p a all n (fs ++ gs) = groupChain p a all (groupChain p a all n fs) gs := by
  induction fs generalizing n with
  | nil => rfl
  | cons f fs ih => exact ih (groupStep p a all n f)

theorem repeated_is_ring_chain (n d : Observation G G) (k : Nat) :
    repeatedRing n d k = ringChain n (List.replicate k d) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ',ring_chain_append,← ih,repeatedRing]; rfl

theorem repeated_is_group_chain (p a : Nat) (all : ∀ x : G, Killed p a x)
    (n d : InvisibleMap p G) (k : Nat) :
    repeatedGroup p a all n d k = groupChain p a all n (List.replicate k d) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ',group_chain_append,← ih,repeatedGroup]; rfl

def VanishesAt (p a : Nat) (all : ∀ x : G, Killed p a x) (len : Nat) :=
  ∀ (n : InvisibleMap p G) (fs : List (InvisibleMap p G)), 1+fs.length = len →
    (∀ x, (groupChain p a all n fs).val.map x = Carrier.z) ∧
    (∀ x, (ringChain n.val (fs.map Subtype.val)).map x = Carrier.z)

theorem upper_and_exponent_one (p a : Nat) (all : ∀ x : G, Killed p a x) (len : Nat)
    (late : a ≤ len) : VanishesAt p a all len :=
  fun n fs eq => all_long_commutators_vanish p a all n fs (eq ▸ late)

class BigBase (p : Nat) where
  gt : 1 < p

section Coordinates
variable (p q : Nat) [BigBase p] (e : Fin q → Nat)
local notation "hp" => BigBase.gt (p := p)
local instance : Carrier (PrimaryProduct p q e) := productCarrier p q e (Nat.zero_lt_of_lt hp)

def cellEntry (i j : Fin q) (c : Nat) : Entries p q e := fun u v =>
  ⟨(if u=i ∧ v=j then c else 0) % p^(e u+1), Nat.mod_lt _ (Nat.pow_pos (Nat.zero_lt_of_lt hp))⟩

theorem cell_valid (i j : Fin q) (eq : e i = e j) (c : Nat) :
    Valid (cellEntry p q e i j c) := by
  intro u v
  by_cases h : u=i ∧ v=j
  · obtain ⟨rfl,rfl⟩ := h
    have hh : p^(e v+1) = p^(e u+1) := congrArg (fun k => p^(k+1)) eq.symm
    rw [hh]
    exact Nat.dvd_mul_left _ _
  · change _ ∣ ((if u=i ∧ v=j then c else 0) % _)*_
    simp [h]

def cell (i j : Fin q) (eq : e i = e j) (c : Nat) :
    Observation (PrimaryProduct p q e) (PrimaryProduct p q e) :=
  matrixObservation p q e (Nat.zero_lt_of_lt hp) (cellEntry p q e i j c) (cell_valid p q e i j eq c)

theorem cell_map (i j : Fin q) (eq : e i = e j) (c : Nat)
    (x : PrimaryProduct p q e) (u : Fin q) :
    ((cell p q e i j eq c).map x u).val =
      if u=i then c*(x j).val % p^(e u+1) else 0 := by
  change rowSum (List.finRange q) (fun v => (cellEntry p q e i j c u v).val*(x v).val)
    % p^(e u+1) = _
  by_cases h : u=i
  · have he : (fun v => (cellEntry p q e i j c u v).val*(x v).val) =
      fun v => if v=j then (c % p^(e u+1))*(x v).val else 0 := by
      funext v
      by_cases g : v=j <;> simp [cellEntry,h,g]
    rw [he,rowSum_unit,ite_eq_left h,Nat.mod_mul_mod]
  · rw [ite_eq_right h,rowSum_zero]
    · simp
    · intro v _
      simp [cellEntry,h]

theorem cell_p_invisible (i j : Fin q) (eq : e i = e j) :
    KillsLevel p 1 (cell p q e i j eq p) := by
  intro x hx
  have hj := (killed_coordinate p q (Nat.zero_lt_of_lt hp) e 1 x).1 hx j
  funext u
  apply Fin.ext
  change ((cell p q e i j eq p).map x u).val = 0
  rw [cell_map]
  split
  · rename_i h
    subst u
    obtain ⟨v,vh⟩ := hj
    rw [eq,vh,levelColumn,show e j+1-1 = e j by omega,← Nat.mul_assoc,
      Nat.mul_comm p (p^e j),← Nat.pow_succ]
    exact Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_right _ _)
  · rfl

theorem paired_cells (i j : Fin q) (distinct : i ≠ j) (eq : e i = e j) :
    properPair p (cell p q e i j eq p) (cell p q e j j rfl p) := by
  let n := cell p q e i j eq p
  let d := cell p q e j j rfl p
  intro x
  have hz : (n.map x j).val = 0 := by rw [cell_map,ite_eq_right (Ne.symm distinct)]
  refine ⟨?_, ?_, ?_⟩
  · funext u
    apply Fin.ext
    change (n.map (n.map x) u).val = 0
    rw [cell_map,hz]
    split <;> simp
  · funext u
    apply Fin.ext
    change (d.map (n.map x) u).val = 0
    rw [cell_map,hz]
    split <;> simp
  · funext u
    apply Fin.ext
    change (n.map (d.map x) u).val = (multiple p (n.map x) u).val
    rw [cell_map,product_multiple,cell_map,cell_map,ite_eq_left rfl]
    split
    · rename_i h
      subst u
      rw [eq, Nat.mul_mod_mod]
    · simp

theorem diag_forward_coordinate (j : Fin q) (s : Lift (G := PrimaryProduct p q e))
    (hs : s.forward.map = (near (cell p q e j j rfl p)).map) (x : PrimaryProduct p q e) :
    (s.forward.map x j).val = (1+p)*(x j).val % p^(e j+1) := by
  rw [hs]
  change ((x j).val + ((cell p q e j j rfl p).map x j).val) % _ = _
  rw [cell_map,ite_eq_left rfl,Nat.add_mod_mod,Nat.add_mul,Nat.one_mul]

theorem diag_inverse_coordinate (j : Fin q)
    (s : Lift (G := PrimaryProduct p q e))
    (hs : s.forward.map = (near (cell p q e j j rfl p)).map) :
    ∃ u : Nat, (1+p)*u % p^(e j+1) = 1 ∧
      ∀ x : PrimaryProduct p q e, (s.backward.map x j).val = u*(x j).val % p^(e j+1) := by
  let z := ambientUnit p q hp e j
  let u := (s.backward.map z j).val
  have uv := diag_forward_coordinate p q e j s hs (s.backward.map z)
  rw [s.right] at uv
  have unit0 : (1+p)*u % p^(e j+1) = (z j).val := uv.symm
  have unit : (1+p)*u % p^(e j+1) = 1 := by
    have he : (z j).val = 1 := by
      dsimp [z]
      rw [value_ambientUnit,ite_eq_left rfl]
    exact unit0.trans he
  refine ⟨u,unit,fun x => ?_⟩
  have fx := diag_forward_coordinate p q e j s hs (s.backward.map x)
  rw [s.right] at fx
  rw [fx,Nat.mul_mod_mod,← Nat.mul_assoc,Nat.mul_comm u (1+p),
    ← Nat.mod_mul_mod ((1+p)*u),unit,Nat.one_mul,Nat.mod_eq_of_lt (s.backward.map x j).isLt]

theorem group_single_direction (i j : Fin q) (distinct : i ≠ j) (eq : e i=e j)
    (a : Nat) (upper : ∀ l, e l+1 ≤ a) :
    let all := mixed_uniform_exponent p q e (Nat.zero_lt_of_lt hp) a upper
    let n : InvisibleMap p (PrimaryProduct p q e) :=
      ⟨cell p q e i j eq p,cell_p_invisible p q e i j eq⟩
    let d : InvisibleMap p (PrimaryProduct p q e) :=
      ⟨cell p q e j j rfl p,cell_p_invisible p q e j j rfl⟩
    ∃ u : Nat, (1+p)*u % p^(e j+1) = 1 ∧
      ∀ (k : Nat) (x : PrimaryProduct p q e) (l : Fin q),
        ((repeatedGroup p a all n d k).val.map x l).val =
          if l=i then (p*(p*u)^k)*(x j).val % p^(e l+1) else 0 := by
  let all := mixed_uniform_exponent p q e (Nat.zero_lt_of_lt hp) a upper
  let n : InvisibleMap p (PrimaryProduct p q e) :=
    ⟨cell p q e i j eq p,cell_p_invisible p q e i j eq⟩
  let d : InvisibleMap p (PrimaryProduct p q e) :=
    ⟨cell p q e j j rfl p,cell_p_invisible p q e j j rfl⟩
  let s := nearUnit p a all d.val d.property
  have pp := paired_cells p q e i j distinct eq
  obtain ⟨u,hu, hcoord⟩ := diag_inverse_coordinate p q e j s rfl
  refine ⟨u,hu,?_⟩
  intro k
  induction k with
  | zero =>
    intro x l
    change (n.val.map x l).val = _
    simp only [Nat.pow_zero,Nat.mul_one]
    exact cell_map p q e i j eq p x l
  | succ k ih =>
    intro x l
    let f := repeatedGroup p a all n d k
    let t := nearUnit p a all f.val f.property
    have inv := (repeated_group_witness p a all n d pp k x).1
    have h := group_recurrence inv t s rfl rfl x
    change ((groupDisplacement t s).map x l).val = _
    rw [h,product_multiple,ih]
    split
    · rename_i eL
      subst l
      rw [eq,hcoord,Nat.mul_mod_mod,← Nat.mul_assoc,Nat.mul_mod_mod]
      simp only [Nat.pow_succ]
      congr 1
      ac_rfl
    · simp

theorem coordinate_survives (i j : Fin q) (eq : e i = e j) (k : Nat) (hk : k+1 < e i+1) :
    steps p k ((cell p q e i j eq p).map (ambientUnit p q hp e j)) ≠ Carrier.z := by
  intro h
  have hc := congrArg (fun x : PrimaryProduct p q e => (x i).val) h
  change (steps p k ((cell p q e i j eq p).map (ambientUnit p q hp e j)) i).val = 0 at hc
  rw [product_steps,cell_map,ite_eq_left rfl,value_ambientUnit,ite_eq_left rfl,Nat.mul_one,
    Nat.mul_mod_mod,← Nat.pow_succ,Nat.mod_eq_of_lt (Nat.pow_lt_pow_right hp hk)] at hc
  exact (Nat.ne_of_gt (Nat.pow_pos (Nat.zero_lt_of_lt hp))) hc

theorem sharp_repeated_maximum (i j : Fin q) (distinct : i ≠ j) (a : Nat)
    (hi : e i+1=a) (hj : e j+1=a) (upper : ∀ l, e l+1 ≤ a) (k : Nat) (hk : k+1<a) :
    let all := mixed_uniform_exponent p q e (Nat.zero_lt_of_lt hp) a upper
    let eq : e i=e j := by omega
    let n : InvisibleMap p (PrimaryProduct p q e) :=
      ⟨cell p q e i j eq p,cell_p_invisible p q e i j eq⟩
    let d : InvisibleMap p (PrimaryProduct p q e) :=
      ⟨cell p q e j j rfl p,cell_p_invisible p q e j j rfl⟩
    (∃ x, (repeatedRing n.val d.val k).map x ≠ Carrier.z) ∧
    (∃ x, (repeatedGroup p a all n d k).val.map x ≠ Carrier.z) := by
  let eq : e i=e j := by omega
  let n : InvisibleMap p (PrimaryProduct p q e) :=
    ⟨cell p q e i j eq p, cell_p_invisible p q e i j eq⟩
  let d : InvisibleMap p (PrimaryProduct p q e) :=
    ⟨cell p q e j j rfl p, cell_p_invisible p q e j j rfl⟩
  let all := mixed_uniform_exponent p q e (Nat.zero_lt_of_lt hp) a upper
  let x := ambientUnit p q hp e j
  have pp := paired_cells p q e i j distinct eq
  have nonzero := coordinate_survives p q e i j eq k (by omega)
  refine ⟨⟨x,?_⟩,⟨forwardPath (nearUnit p a all d.val d.property) k x,?_⟩⟩
  · rw [(repeated_ring_witness pp k x).2]
    exact nonzero
  · rw [(repeated_group_witness p a all n d pp k x).2]
    exact nonzero

theorem exact_vanishing_length (i j : Fin q) (distinct : i ≠ j) (a : Nat)
    (hi : e i+1=a) (hj : e j+1=a) (upper : ∀ l, e l+1 ≤ a) (len : Nat) (pos : 0 < len) :
    let all := mixed_uniform_exponent p q e (Nat.zero_lt_of_lt hp) a upper
    VanishesAt p a all len ↔ a ≤ len := by
  let all := mixed_uniform_exponent p q e (Nat.zero_lt_of_lt hp) a upper
  constructor
  · intro h
    apply Classical.byContradiction
    intro notle
    let k := len-1
    let eq : e i=e j := by omega
    let n : InvisibleMap p (PrimaryProduct p q e) :=
      ⟨cell p q e i j eq p, cell_p_invisible p q e i j eq⟩
    let d : InvisibleMap p (PrimaryProduct p q e) :=
      ⟨cell p q e j j rfl p, cell_p_invisible p q e j j rfl⟩
    obtain ⟨_,x,hx⟩ := sharp_repeated_maximum p q e i j distinct a hi hj upper k (by omega)
    exact hx (by
      rw [repeated_is_group_chain]
      exact (h n (List.replicate k d) (by simp; omega)).1 x)
  · exact upper_and_exponent_one p a all len

end Coordinates

#print axioms all_long_commutators_vanish
#print axioms group_recurrence
#print axioms diag_inverse_coordinate
#print axioms group_single_direction
#print axioms repeated_group_witness
#print axioms sharp_repeated_maximum
#print axioms exact_vanishing_length
end SignalY.UniformMaximalExponent

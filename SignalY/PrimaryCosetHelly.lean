import SignalY.MinimalIncompatibleSupport
import SignalY.PrimarySocleObservation

namespace SignalY.PrimaryCosetHelly
open SignalY.AffineSections SignalY.NestedAffineFibers SignalY.MinimalIncompatibleSupport
open scoped SignalY.AffineSections
open Lean.Grind
variable {G : Type u} [Carrier G]

structure Coset (G : Type u) [Carrier G] where
  sub : Subgroup G
  origin : G

def Coset.accepts (C : Coset G) (x : G) : Prop := Fiber C.sub C.origin x

theorem Coset.from_anchor (C : Coset G) {a b : G} (ha : C.accepts a) :
    C.accepts b ↔ C.sub.mem (diff b a) := by
  constructor
  · intro hb
    change C.sub.mem (diff a C.origin) at ha
    change C.sub.mem (diff b C.origin) at hb
    have hn : C.sub.mem (diff C.origin a) := by
      rw [diff_symm C.origin a]
      exact C.sub.neg ha
    exact diff_trans b C.origin a ▸ C.sub.add hb hn
  · intro hb
    change C.sub.mem (diff a C.origin) at ha
    change C.sub.mem (diff b C.origin)
    exact diff_trans b a C.origin ▸ C.sub.add hb ha

theorem private_directions {m : Nat} (c : Fin (m+1) → Coset G)
    (bad : ¬ ∃ x, ∀ i, (c i).accepts x)
    (deletion : ∀ i, ∃ x, ∀ j, j ≠ i → (c j).accepts x) :
    ∃ w : Fin (m+1) → G,
      (∀ i, ¬ (c i).accepts (w i)) ∧
      (∀ i j, j ≠ i → (c j).accepts (w i)) ∧
      (∀ i : Fin m, ¬ (c i.succ).sub.mem (diff (w i.succ) (w 0))) ∧
      (∀ i j : Fin m, j ≠ i →
        (c i.succ).sub.mem (diff (w j.succ) (w 0))) := by
  classical
  have cert := omitted_witness_violates_only_omission
    (L := Fin (m+1)) (accepts := fun i => (c i).accepts) (rows := id) bad deletion
  let w (i : Fin (m+1)) := Classical.choose (cert i)
  have hw (i : Fin (m+1)) :
      (∀ j, j ≠ i → (c j).accepts (w i)) ∧ ¬ (c i).accepts (w i) :=
    Classical.choose_spec (cert i)
  refine ⟨w,fun i => (hw i).2,fun i => (hw i).1,?_,?_⟩
  · intro i h
    exact (hw i.succ).2 (((c i.succ).from_anchor ((hw 0).1 _ (Fin.succ_ne_zero i))).2 h)
  · intro i j h
    have ne : i.succ ≠ j.succ := fun e => h (Fin.succ_inj.mp e).symm
    exact ((c i.succ).from_anchor ((hw 0).1 _ (Fin.succ_ne_zero i))).1 ((hw j.succ).1 _ ne)

theorem subgroup_multiple (H : Subgroup G) (n : Nat) {x : G} (hx : H.mem x) :
    H.mem (SignalY.PrimarySocleObservation.multiple n x) := by
  induction n with
  | zero => exact H.zero
  | succ _ ih => exact H.add ih hx

def PrimeDivisors (p : Nat) : Prop := 1 < p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

theorem gcd_power (p : Nat) (prime : PrimeDivisors p) (e a : Nat) :
    ∃ j, j ≤ e ∧ Nat.gcd a (p^e) = p^j := by
  induction e generalizing a with
  | zero => exact ⟨0,by simp,by simp⟩
  | succ e ih =>
    by_cases h : p ∣ a
    · obtain ⟨b,rfl⟩ := h
      obtain ⟨j,hj,he⟩ := ih b
      exact ⟨j+1,Nat.succ_le_succ hj,by rw [Nat.pow_succ',Nat.gcd_mul_left,he,Nat.pow_succ']⟩
    · have hg := prime.2 (a.gcd p) (Nat.gcd_dvd_right _ _)
      have hg1 : a.gcd p = 1 := hg.resolve_right (fun e => h (e ▸ Nat.gcd_dvd_left a p))
      exact ⟨0,by simp, Nat.gcd_pow_right_of_gcd_eq_one hg1⟩

private theorem bezout (a b : Nat) :
    ∃ u v : Int, ((a.gcd b : Nat) : Int) = u * (a : Int) + v * (b : Int) := by
  by_cases h : a = 0
  · subst a
    exact ⟨0,1,by simp⟩
  · obtain ⟨u,v,eq⟩ := bezout (b % a) a
    refine ⟨v-u*(b/a : Nat),u,?_⟩
    rw [Nat.gcd_rec,eq,Int.natCast_emod]
    have hd : ((b/a : Nat) : Int) = (b : Int) / (a : Int) := by simp
    rw [hd]
    have dm := Int.mul_ediv_add_emod (b : Int) (a : Int)
    grind
termination_by a
decreasing_by exact Nat.mod_lt b (Nat.pos_of_ne_zero h)

theorem modular_solve (a n b : Nat) (hn : 0 < n) (hb : b < n)
    (h : a.gcd n ∣ b) : ∃ k : Nat, k*a % n = b := by
  obtain ⟨t,ht⟩ := h
  obtain ⟨u,v,he⟩ := bezout a n
  let U : Int := (t : Int)*u
  let V : Int := (t : Int)*v
  have eb : (b : Int) = U*(a : Int) + V*(n : Int) := by
    rw [ht,Int.natCast_mul,he]
    dsimp [U,V]
    grind
  let k : Nat := (U % (n : Int)).toNat
  have ek : (k : Int) = U % (n : Int) := Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  refine ⟨k,?_⟩
  have ez : ((k*a%n : Nat) : Int) = (b : Int) := by
    rw [Int.natCast_emod,Int.natCast_mul,ek]
    calc
      ((U % (n : Int)) * (a : Int)) % (n : Int) = (U*(a : Int)) % (n : Int) := by
        rw [Int.mul_comm,Int.mul_emod,Int.emod_emod, ← Int.mul_emod,Int.mul_comm]
      _ = (b : Int) % (n : Int) := by
        rw [eb,Int.add_mul_emod_self_right]
      _ = (b : Int) := by exact Int.emod_eq_of_lt (by omega) (by omega)
  omega

private theorem least_gcd (p : Nat) (prime : PrimeDivisors p) (e : Nat)
    (a : Nat) (xs : List Nat) :
    ∃ b ∈ a :: xs, ∀ c ∈ a :: xs, b.gcd (p^e) ∣ c := by
  induction xs generalizing a with
  | nil => exact ⟨a,by simp,fun c hc => (List.mem_singleton.mp hc).symm ▸ Nat.gcd_dvd_left _ _⟩
  | cons x xs ih =>
    obtain ⟨b,hb,hbd⟩ := ih x
    obtain ⟨r,_,hr⟩ := gcd_power p prime e a
    obtain ⟨s,_,hs⟩ := gcd_power p prime e b
    by_cases h : r ≤ s
    · refine ⟨a,by simp,?_⟩
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact Nat.gcd_dvd_left _ _
      · apply Nat.dvd_trans (b := b.gcd (p^e)) _ (hbd c hc)
        rw [hr,hs]
        exact Nat.pow_dvd_pow _ h
    · refine ⟨b,by simp [hb],?_⟩
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · apply Nat.dvd_trans (b := c.gcd (p^e)) _ (Nat.gcd_dvd_left _ _)
        rw [hr,hs]
        exact Nat.pow_dvd_pow _ (by omega)
      · exact hbd c hc

open SignalY.PrimarySocleObservation

structure PrivateRow (G : Type u) [Carrier G] where
  point : G
  direction : Subgroup G
  hit : ¬ direction.mem point

def Cross (a b : PrivateRow G) : Prop :=
  a.direction.mem b.point ∧ b.direction.mem a.point

def clear (a b : PrivateRow G) (k : Nat) (ha : a.direction.mem b.point) : PrivateRow G where
  point := diff a.point (multiple k b.point)
  direction := a.direction
  hit h := a.hit (diff_recovers a.point (multiple k b.point) ▸
    a.direction.add h (subgroup_multiple a.direction k ha))

theorem rank_bound (p q : Nat) (prime : PrimeDivisors p) (e : Fin q → Nat) :
    letI := productCarrier p q e (by have := prime.1; omega)
    ∀ cols : List (Fin q), ∀ rows : List (PrivateRow (PrimaryProduct p q e)),
      rows.Pairwise Cross →
      (∀ a ∈ rows, ∀ i, i ∉ cols → (a.point i).val = 0) →
      rows.length ≤ cols.length := by
  have hp : 0 < p := by have := prime.1; omega
  letI := productCarrier p q e hp
  intro cols
  induction cols with
  | nil =>
    intro rows _ support
    cases rows with
    | nil => simp
    | cons a as =>
      have eq : a.point = Carrier.z := by
        funext i
        apply Fin.ext
        exact support a (by simp) i (by simp)
      exact (a.hit (eq.symm ▸ a.direction.zero)).elim
  | cons i is ih =>
    intro rows pair support
    cases rows with
    | nil => simp
    | cons a as =>
      let coord (r : PrivateRow (PrimaryProduct p q e)) := (r.point i).val
      obtain ⟨b,hb,gen⟩ := least_gcd p prime (e i+1) (coord a) (as.map coord)
      have hbm : b ∈ (a :: as).map coord := hb
      obtain ⟨pivot,hpiv,hbval⟩ := List.mem_map.mp hbm
      obtain ⟨left,right,hrows⟩ := List.mem_iff_append.mp hpiv
      rw [hrows] at pair support ⊢
      have pparts := List.pairwise_append.mp pair
      have pcons := List.pairwise_cons.mp pparts.2.1
      let rest := left ++ right
      have hrest (r) (hr : r ∈ rest) : r ∈ left ++ pivot :: right :=
        (List.mem_append.mp hr).elim (fun hl => List.mem_append.mpr (Or.inl hl))
          (fun ht => List.mem_append.mpr (Or.inr (List.mem_cons.mpr (Or.inr ht))))
      have pres : rest.Pairwise Cross := List.pairwise_append.mpr
        ⟨pparts.1,pcons.2,fun r hr s hs => pparts.2.2 r hr s (by simp [hs])⟩
      have cross (r) (hr : r ∈ rest) : r.direction.mem pivot.point := by
        rcases List.mem_append.mp hr with hl | ht
        · exact (pparts.2.2 r hl pivot (by simp)).1
        · exact (pcons.1 r ht).2
      have nums (r) (hr : r ∈ rest) :
          ∃ k : Nat, k * (pivot.point i).val % p^(e i+1) = (r.point i).val := by
        apply modular_solve _ _ _ (Nat.pow_pos hp) (r.point i).isLt
        change (coord pivot).gcd _ ∣ coord r
        rw [hbval]
        apply gen
        have hm : r ∈ a :: as := hrows.symm ▸ hrest r hr
        exact List.mem_map.mpr ⟨r,hm,rfl⟩
      classical
      let step (r : PrivateRow (PrimaryProduct p q e)) := if h : r ∈ rest then
        clear r pivot (Classical.choose (nums r h)) (cross r h) else r
      have new_pair : (rest.map step).Pairwise Cross := by
        apply List.pairwise_map.mpr
        apply pres.imp_of_mem
        intro r s hr hs h
        change Cross (step r) (step s)
        simp only [step,dite_eq_left hr,dite_eq_left hs,Cross,clear]
        exact ⟨r.direction.add h.1 (r.direction.neg (subgroup_multiple _ _ (cross r hr))),
                s.direction.add h.2 (s.direction.neg (subgroup_multiple _ _ (cross s hs)))⟩
      have new_support : ∀ r ∈ rest.map step, ∀ j, j ∉ is → (r.point j).val = 0 := by
        intro r hr j hnot
        obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hr
        let k := Classical.choose (nums a ha)
        have hrw : step a = clear a pivot k (cross a ha) := dite_eq_left ha
        rw [hrw]
        by_cases he : j = i
        · subst j
          have hk : (multiple k pivot.point i).val = (a.point i).val := by
            rw [product_multiple]
            exact Classical.choose_spec (nums a ha)
          have eq : multiple k pivot.point i = a.point i := Fin.ext hk
          change (diff a.point (multiple k pivot.point) i).val = 0
          change ((a.point i).val + ((p^(e i+1)-(multiple k pivot.point i).val)%p^(e i+1))) % p^(e i+1) = 0
          rw [eq,Nat.add_mod_mod,Nat.add_sub_of_le (Nat.le_of_lt (a.point i).isLt),Nat.mod_self]
        · have hn : j ∉ i :: is := by simp [he,hnot]
          have ha0 := support a (hrest a ha) j hn
          have hp0 := support pivot (by simp) j hn
          have hk0 : (multiple k pivot.point j).val = 0 := by
            rw [product_multiple,hp0,Nat.mul_zero,Nat.zero_mod]
          change ((a.point j).val + ((p^(e j+1)-(multiple k pivot.point j).val)%p^(e j+1))) % p^(e j+1) = 0
          simp [ha0,hk0]
      have len := ih (rest.map step) new_pair new_support
      simp only [List.length_map, rest, List.length_append] at len
      simp only [List.length_append,List.length_cons]
      omega

theorem minimal_coset_dimension_bound (p q : Nat) (prime : PrimeDivisors p)
    (e : Fin q → Nat) {m : Nat} :
    letI := productCarrier p q e (by have := prime.1; omega)
    ∀ c : Fin (m+1) → Coset (PrimaryProduct p q e),
      (¬ ∃ x, ∀ i, (c i).accepts x) →
      (∀ i, ∃ x, ∀ j, j ≠ i → (c j).accepts x) →
      m + 1 ≤ q + 1 := by
  have hp : 0 < p := by have := prime.1; omega
  letI := productCarrier p q e hp
  intro c bad deletion
  obtain ⟨w,_,_,hit,miss⟩ := private_directions c bad deletion
  let row (i : Fin m) : PrivateRow (PrimaryProduct p q e) :=
    ⟨diff (w i.succ) (w 0), (c i.succ).sub, hit i⟩
  let rows := (List.finRange m).map row
  have pwise : rows.Pairwise Cross := by
    apply List.pairwise_map.mpr
    exact (List.nodup_finRange m).imp (fun {a b} h => ⟨miss a b (Ne.symm h),miss b a h⟩)
  have len := rank_bound p q prime e (List.finRange q) rows pwise
    (fun _ _ j nh => (nh (List.mem_finRange j)).elim)
  simp [rows] at len
  omega

theorem finite_primary_helly {L : Type v} (p q : Nat) (prime : PrimeDivisors p)
    (e : Fin q → Nat) :
    letI := productCarrier p q e (by have := prime.1; omega)
    ∀ c : L → Coset (PrimaryProduct p q e), ∀ rows : List L,
      (¬ Feasible (fun i => (c i).accepts) rows) →
      ∃ core : List L, core.Sublist rows ∧ core.length ≤ q + 1 ∧
        ¬ Feasible (fun i => (c i).accepts) core ∧
        ∀ sub : List L, sub.Sublist core → sub.length < core.length →
          Feasible (fun i => (c i).accepts) sub := by
  have hp : 0 < p := by have := prime.1; omega
  letI := productCarrier p q e hp
  intro c rows bad
  obtain ⟨core, hsub, hbad, hmin⟩ := minimal_inconsistent_sublist _ _ bad
  have bound : core.length ≤ q + 1 := by
    cases core with
    | nil => simp
    | cons x xs =>
      let ys := x :: xs
      change ys.length ≤ q + 1
      apply minimal_coset_dimension_bound p q prime e (fun i => c (ys.get i))
      · rintro ⟨z,hz⟩
        apply hbad
        refine ⟨z,?_⟩
        intro y hy
        obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hy
        exact hz i
      · intro i
        have hi : i.val < ys.length := i.isLt
        obtain ⟨z,hz⟩ := hmin (ys.eraseIdx i.val) (List.eraseIdx_sublist _ _) (by
          rw [List.length_eraseIdx, ite_eq_left hi]
          exact Nat.sub_lt (Nat.zero_lt_of_lt hi) (by decide))
        refine ⟨z,?_⟩
        intro j hj
        exact hz _ (List.mem_eraseIdx_iff_getElem.mpr ⟨j.val,j.isLt,
          fun h => hj (Fin.ext h),rfl⟩)
  exact ⟨core,hsub,bound,hbad,hmin⟩

#print axioms private_directions
#print axioms modular_solve
#print axioms rank_bound
#print axioms finite_primary_helly

end SignalY.PrimaryCosetHelly

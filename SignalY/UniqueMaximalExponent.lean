import SignalY.UniformMaximalExponent

/-! §7.324.3. An image-bound filtration isolates paths entering a shorter
component. The maximal diagonal is scalar, so it contributes no bracket. -/
namespace SignalY.UniqueMaximalExponent
open SignalY.AffineSections SignalY.NestedAffineFibers SignalY.PrivateTerminalDirections
open SignalY.PrimarySocleObservation SignalY.PrimaryHeightFiltration SignalY.FlagCompatiblePrivateAlignment
open SignalY.InvisibleEndomorphisms SignalY.OrderLoweringFiltration SignalY.SocleAutomorphismLift
open SignalY.InvisibleAutomorphismFiltration SignalY.SplitSocleLifting SignalY.ExactGroupCommutator
open SignalY.UniformMaximalExponent
open scoped SignalY.AffineSections

variable {G : Type u} [Carrier G]

local instance : Std.Associative (Carrier.add : G → G → G) := ⟨Carrier.assoc⟩
local instance : Std.Commutative (Carrier.add : G → G → G) := ⟨Carrier.comm⟩

def ImageBound (p k : Nat) (f : Observation G G) := ∀ x, Killed p k (f.map x)
def ShortLevel (p b k : Nat) (f : Observation G G) :=
  KillsLevel p k f ∧ ImageBound p (b+1-k) f

theorem image_add {p k : Nat} {f g : Observation G G}
    (hf : ImageBound p k f) (hg : ImageBound p k g) : ImageBound p k (addEnd f g) := by
  intro x
  change steps p k (f.map x ⋆ₐ g.map x) = _
  rw [steps_additive,hf x,hg x,Carrier.rightZero]

def timesP (p : Nat) : Observation G G where
  map := multiple p
  mapZero := multiple_zero p
  mapAdd := multiple_add p

theorem times_power (p k : Nat) (x : G) : (endPow (timesP p) k).map x = steps p k x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change multiple p ((endPow (timesP p) k).map x) = _
    rw [ih,step_on_right]

theorem image_diff {p k : Nat} {f g : Observation G G}
    (hf : ImageBound p k f) (hg : ImageBound p k g) : ImageBound p k (diffEnd f g) := by
  intro x
  change steps p k (diff (f.map x) (g.map x)) = _
  rw [← times_power,map_diff,times_power,times_power,hf x,hg x,diff_refl]

theorem short_add {p b k : Nat} {f g : Observation G G}
    (hf : ShortLevel p b k f) (hg : ShortLevel p b k g) : ShortLevel p b k (addEnd f g) :=
  ⟨add_level hf.1 hg.1,image_add hf.2 hg.2⟩

theorem short_diff {p b k : Nat} {f g : Observation G G}
    (hf : ShortLevel p b k f) (hg : ShortLevel p b k g) : ShortLevel p b k (diffEnd f g) :=
  ⟨diff_level hf.1 hg.1,image_diff hf.2 hg.2⟩

theorem short_congr {p b k : Nat} {f g : Observation G G} (eq : f.map = g.map)
    (hf : ShortLevel p b k f) : ShortLevel p b k g := by
  unfold ShortLevel KillsLevel ImageBound at *
  rwa [← eq]

theorem short_times_left {p b k : Nat} {f n : Observation G G}
    (hf : ShortLevel p b k f) (hn : KillsLevel p 1 n) : ShortLevel p b (k+1) (compEnd n f) := by
  refine ⟨by simpa [Nat.add_comm] using product_level hn hf.1,fun x => ?_⟩
  have h := (lowering_iff p 1 n).1 hn _ (f.map x) (hf.2 x)
  exact (show b+1-k-1 = b+1-(k+1) by omega) ▸ h

theorem short_times_right {p b k : Nat} {f n P Q : Observation G G}
    (hf : ShortLevel p b k f) (hn : KillsLevel p 1 n)
    (split : ∀ x, P.map x ⋆ₐ Q.map x = x) (small : ImageBound p b Q)
    (top : ∀ x, ∃ y, P.map (n.map x) = multiple p y) :
    ShortLevel p b (k+1) (compEnd f n) := by
  refine ⟨product_level hf.1 hn,fun x => ?_⟩
  obtain ⟨y,hy⟩ := top x
  have hP : Killed p (b+1-(k+1)) (f.map (P.map (n.map x))) := by
    rw [hy,map_multiple]
    unfold Killed
    rw [← show steps p 1 (f.map y) = multiple p (f.map y) from rfl,← steps_add]
    by_cases h : k ≤ b
    · exact (show b+1-k = b+1-(k+1)+1 by omega) ▸ hf.2 y
    · exact killed_mono (show b+1-k ≤ b+1-(k+1)+1 by omega) (hf.2 y)
  have hQ := (lowering_iff p k f).1 hf.1 b (Q.map (n.map x)) (small (n.map x))
  have hQ' : Killed p (b+1-(k+1)) (f.map (Q.map (n.map x))) :=
    (show b-k = b+1-(k+1) by omega) ▸ hQ
  change steps p (b+1-(k+1)) (f.map (n.map x)) = _
  rw [← split (n.map x),f.mapAdd,steps_additive,hP,hQ',Carrier.rightZero]

theorem base_short_bracket {p b : Nat} {n m v w r s P Q : Observation G G}
    (nv : KillsLevel p 1 v) (mw : KillsLevel p 1 w)
    (nr : ShortLevel p b 1 r) (ms : ShortLevel p b 1 s)
    (hn : n.map = (addEnd v r).map) (hm : m.map = (addEnd w s).map)
    (comm : ∀ x, v.map (w.map x) = w.map (v.map x))
    (split : ∀ x, P.map x ⋆ₐ Q.map x = x) (small : ImageBound p b Q)
    (topm : ∀ x, ∃ y, P.map (m.map x) = multiple p y)
    (topn : ∀ x, ∃ y, P.map (n.map x) = multiple p y) :
    ShortLevel p b 2 (ringBracket n m) := by
  have ni : KillsLevel p 1 n := fun x hx => calc
    n.map x = (addEnd v r).map x := congrFun hn x
    _ = Carrier.z := add_level nv nr.1 x hx
  have mi : KillsLevel p 1 m := fun x hx => calc
    m.map x = (addEnd w s).map x := congrFun hm x
    _ = Carrier.z := add_level mw ms.1 x hx
  have image₁ := short_add (short_times_left ms nv) (short_times_right nr mi split small topm)
  have image₂ := short_add (short_times_left nr mw) (short_times_right ms ni split small topn)
  apply short_congr _ (short_diff image₁ image₂)
  funext x
  change diff (v.map (s.map x) ⋆ₐ r.map (m.map x)) (w.map (r.map x) ⋆ₐ s.map (n.map x)) =
    diff (n.map (m.map x)) (m.map (n.map x))
  have hn' (x : G) : n.map x = v.map x ⋆ₐ r.map x := congrFun hn x
  have hm' (x : G) : m.map x = w.map x ⋆ₐ s.map x := congrFun hm x
  rw [hn' (m.map x),hm' (n.map x),hm' x,hn' x,v.mapAdd,w.mapAdd,comm]
  rw [Carrier.assoc,Carrier.assoc,diff_common_add]

theorem short_bracket_step {p b k : Nat} {f n P Q : Observation G G}
    (hf : ShortLevel p b k f) (hn : KillsLevel p 1 n)
    (split : ∀ x, P.map x ⋆ₐ Q.map x = x) (small : ImageBound p b Q)
    (top : ∀ x, ∃ y, P.map (n.map x) = multiple p y) :
    ShortLevel p b (k+1) (ringBracket f n) :=
  short_diff (short_times_right hf hn split small top) (short_times_left hf hn)

theorem short_for_group {p b k : Nat} {n m : Observation G G}
    (t s : Lift (G := G)) (ht : t.forward.map = (near n).map) (hs : s.forward.map = (near m).map)
    (h : ShortLevel p b k (ringBracket n m)) :
    ShortLevel p b k (groupDisplacement t s) := by
  have hm := (level_ideal h.1 (inverseTail t s)).2
  have img : ImageBound p (b+1-k) (compEnd (ringBracket n m) (inverseTail t s)) :=
    fun x => h.2 ((inverseTail t s).map x)
  exact short_congr (funext (exact_identity t s n m ht hs)).symm ⟨hm,img⟩

section Coordinates
variable (p q : Nat) [BigBase p] (e : Fin q → Nat)
local notation "hp" => BigBase.gt (p := p)
local instance : Carrier (PrimaryProduct p q e) := productCarrier p q e (Nat.zero_lt_of_lt hp)
local notation "O" => PrimaryProduct p q e

def cz (i : Fin q) : Fin (p^(e i+1)) := ⟨0,Nat.pow_pos (Nat.zero_lt_of_lt hp)⟩

def axis (keep : Fin q → Bool) : Observation O O where
  map x i := if keep i then x i else cz p q e i
  mapZero := by
    funext i
    change (if keep i then cz p q e i else cz p q e i) = cz p q e i
    split <;> rfl
  mapAdd x y := by
    funext i
    apply Fin.ext
    change (if keep i then ⟨((x i).val+(y i).val)%p^(e i+1),Nat.mod_lt _ (Nat.pow_pos (Nat.zero_lt_of_lt hp))⟩ else cz p q e i :
      Fin (p^(e i+1))).val =
      (((if keep i then x i else cz p q e i).val + (if keep i then y i else cz p q e i).val) % p^(e i+1))
    split <;> simp [cz]

def topAxis (j : Fin q) := axis p q e (fun i => decide (i=j))
def shortAxis (j : Fin q) := axis p q e (fun i => decide (i≠j))

theorem top_coord (j i : Fin q) (x : O) :
    ((topAxis p q e j).map x i).val = if i=j then (x i).val else 0 := by
  by_cases h : i=j <;> simp [topAxis,axis,h,cz]

theorem short_coord (j i : Fin q) (x : O) :
    ((shortAxis p q e j).map x i).val = if i=j then 0 else (x i).val := by
  by_cases h : i=j <;> simp [shortAxis,axis,h,cz]

theorem axis_split (j : Fin q) (x : O) :
    (topAxis p q e j).map x ⋆ₐ (shortAxis p q e j).map x = x := by
  funext i
  apply Fin.ext
  change (((topAxis p q e j).map x i).val + ((shortAxis p q e j).map x i).val) %
    p^(e i+1) = (x i).val
  rw [top_coord,short_coord]
  split <;> simp [Nat.mod_eq_of_lt (x i).isLt]

theorem short_axis_bound (j : Fin q) (b : Nat) (bound : ∀ i ≠ j, e i+1 ≤ b) :
    ImageBound p b (shortAxis p q e j) := by
  intro x
  apply (killed_coordinate p q (Nat.zero_lt_of_lt hp) e b _).2
  intro i
  rw [short_coord]
  split
  · exact Nat.dvd_zero _
  · rename_i hi
    simp [levelColumn,Nat.sub_eq_zero_of_le (bound i hi)]

theorem top_is_multiple (j : Fin q) (a : Nat) (ha : e j+1=a) (upper : ∀ i, e i+1 ≤ a)
    (n : InvisibleMap p O) (x : O) :
    ∃ y, (topAxis p q e j).map (n.val.map x) = multiple p y := by
  have all := mixed_uniform_exponent p q e (Nat.zero_lt_of_lt hp) a upper x
  have h := (lowering_iff p 1 n.val).1 n.property a x all
  have hdiv := (killed_coordinate p q (Nat.zero_lt_of_lt hp) e (a-1) (n.val.map x)).1 h j
  unfold levelColumn at hdiv
  rw [show e j+1-(a-1)=1 by omega,Nat.pow_one] at hdiv
  obtain ⟨z,hz⟩ := hdiv
  let y : O := fun i => ⟨(if i=j then z else 0) % p^(e i+1),Nat.mod_lt _ (Nat.pow_pos (Nat.zero_lt_of_lt hp))⟩
  refine ⟨y,?_⟩
  funext i
  apply Fin.ext
  rw [top_coord,product_multiple]
  change _ = p*((if i=j then z else 0) % p^(e i+1)) % _
  by_cases h : i=j
  · subst i
    rw [ite_eq_left rfl,ite_eq_left rfl,Nat.mul_mod_mod,← hz,Nat.mod_eq_of_lt (n.val.map x j).isLt]
  · simp [h]

def pure (j : Fin q) (n : Observation O O) :=
  compEnd (topAxis p q e j) (compEnd n (topAxis p q e j))

def residual (j : Fin q) (n : Observation O O) := diffEnd n (pure p q e j n)

theorem residual_split (j : Fin q) (n : Observation O O) :
    n.map = (addEnd (pure p q e j n) (residual p q e j n)).map := by
  funext x
  change n.map x = (pure p q e j n).map x ⋆ₐ diff (n.map x) ((pure p q e j n).map x)
  rw [Carrier.comm,diff_recovers]

theorem pure_level (j : Fin q) (n : InvisibleMap p O) : KillsLevel p 1 (pure p q e j n.val) :=
  (level_ideal ((level_ideal n.property (topAxis p q e j)).2) (topAxis p q e j)).1

theorem residual_level (j : Fin q) (b : Nat) (bound : ∀ i ≠ j, e i+1 ≤ b)
    (n : InvisibleMap p O) : ShortLevel p b 1 (residual p q e j n.val) := by
  have small := short_axis_bound p q e j b bound
  refine ⟨diff_level n.property (pure_level p q e j n),fun x => ?_⟩
  change Killed p (b+1-1) (diff (n.val.map x) ((pure p q e j n.val).map x))
  have eq : diff (n.val.map x) ((pure p q e j n.val).map x) =
      (shortAxis p q e j).map (n.val.map ((topAxis p q e j).map x)) ⋆ₐ
        n.val.map ((shortAxis p q e j).map x) := by
    let P := topAxis p q e j
    let Q := shortAxis p q e j
    have decomp : n.val.map x = P.map (n.val.map (P.map x)) ⋆ₐ
      (Q.map (n.val.map (P.map x)) ⋆ₐ n.val.map (Q.map x)) := by
      rw [← Carrier.assoc,axis_split,← n.val.mapAdd,axis_split]
    change diff (n.val.map x) (P.map (n.val.map (P.map x))) = _
    rw [decomp,Carrier.comm (P.map (n.val.map (P.map x))),diff,Carrier.assoc,
      Carrier.rightInv,Carrier.rightZero]
  rw [eq,show b+1-1=b by omega]
  unfold Killed
  rw [steps_additive,small _, map_preserves_killed p b n.val (small x),Carrier.rightZero]

theorem top_is_scalar (j : Fin q) (x : O) :
    (topAxis p q e j).map x = multiple (x j).val (ambientUnit p q hp e j) := by
  funext i
  apply Fin.ext
  rw [top_coord,product_multiple,value_ambientUnit]
  by_cases h : i=j
  · subst i
    rw [ite_eq_left rfl,ite_eq_left rfl,Nat.mul_one,Nat.mod_eq_of_lt (x j).isLt]
  · simp [h]

theorem pure_coordinate (j i : Fin q) (n : Observation O O) (x : O) :
    ((pure p q e j n).map x i).val =
      if i=j then (x j).val*(n.map (ambientUnit p q hp e j) j).val % p^(e i+1) else 0 := by
  change ((topAxis p q e j).map (n.map ((topAxis p q e j).map x)) i).val = _
  rw [top_coord,top_is_scalar,map_multiple,product_multiple]
  by_cases h : i=j
  · subst i
    rfl
  · simp [h]

theorem pure_commutes (j : Fin q) (n m : Observation O O) (x : O) :
    (pure p q e j n).map ((pure p q e j m).map x) =
      (pure p q e j m).map ((pure p q e j n).map x) := by
  funext i
  apply Fin.ext
  rw [pure_coordinate,pure_coordinate,pure_coordinate,pure_coordinate]
  by_cases h : i=j
  · subst i
    simp only [ite_true]
    simp only [Nat.mod_mul_mod]
    congr 1
    ac_rfl
  · simp [h]

theorem base_image_level (j : Fin q) (a b : Nat) (ha : e j+1=a) (upper : ∀ i, e i+1 ≤ a)
    (bound : ∀ i ≠ j, e i+1 ≤ b) (n m : InvisibleMap p O) :
    ShortLevel p b 2 (ringBracket n.val m.val) :=
  base_short_bracket (pure_level p q e j n) (pure_level p q e j m)
    (residual_level p q e j b bound n) (residual_level p q e j b bound m)
    (residual_split p q e j n.val) (residual_split p q e j m.val)
    (pure_commutes p q e j n.val m.val) (axis_split p q e j) (short_axis_bound p q e j b bound)
    (top_is_multiple p q e j a ha upper m) (top_is_multiple p q e j a ha upper n)

theorem short_group_chain (j : Fin q) (a b : Nat) (ha : e j+1=a) (upper : ∀ i, e i+1 ≤ a)
    (bound : ∀ i ≠ j, e i+1 ≤ b) (n : InvisibleMap p O) (k : Nat)
    (hn : ShortLevel p b k n.val) (fs : List (InvisibleMap p O)) :
    let all := mixed_uniform_exponent p q e (Nat.zero_lt_of_lt hp) a upper
    ShortLevel p b (k+fs.length) (groupChain p a all n fs).val := by
  let all := mixed_uniform_exponent p q e (Nat.zero_lt_of_lt hp) a upper
  induction fs generalizing n k with
  | nil => exact hn
  | cons m ms ih =>
    have next := short_bracket_step hn m.property (axis_split p q e j)
      (short_axis_bound p q e j b bound) (top_is_multiple p q e j a ha upper m)
    have h := ih (groupStep p a all n m) (k+1) (short_for_group _ _ rfl rfl next)
    simpa [groupChain,List.length_cons,Nat.add_assoc,Nat.add_comm 1] using h

theorem short_ring_chain (j : Fin q) (a b : Nat) (ha : e j+1=a) (upper : ∀ i, e i+1 ≤ a)
    (bound : ∀ i ≠ j, e i+1 ≤ b) (n : Observation O O) (k : Nat)
    (hn : ShortLevel p b k n) (fs : List (InvisibleMap p O)) :
    ShortLevel p b (k+fs.length) (ringChain n (fs.map Subtype.val)) := by
  induction fs generalizing n k with
  | nil => exact hn
  | cons m ms ih =>
    have next := short_bracket_step hn m.property (axis_split p q e j)
      (short_axis_bound p q e j b bound) (top_is_multiple p q e j a ha upper m)
    have h := ih (ringBracket n m.val) (k+1) next
    simpa [ringChain,List.length_cons,Nat.add_assoc,Nat.add_comm 1] using h

theorem unique_upper (j : Fin q) (a b : Nat) (ha : e j+1=a) (upper : ∀ i, e i+1 ≤ a)
    (bound : ∀ i ≠ j, e i+1 ≤ b) (hb : 0 < b) (len : Nat) (h : b+1 ≤ len) :
    let all := mixed_uniform_exponent p q e (Nat.zero_lt_of_lt hp) a upper
    VanishesAt p a all len := by
  let all := mixed_uniform_exponent p q e (Nat.zero_lt_of_lt hp) a upper
  change VanishesAt p a all len
  intro n fs eq
  cases fs with
  | nil => simp at eq; omega
  | cons m more =>
    have base := base_image_level p q e j a b ha upper bound n m
    have hg := short_group_chain p q e j a b ha upper bound (groupStep p a all n m) 2
      (short_for_group _ _ rfl rfl base) more
    have hr := short_ring_chain p q e j a b ha upper bound (ringBracket n.val m.val) 2 base more
    have zero : b+1-(2+more.length) = 0 := by simp at eq; omega
    refine ⟨fun x => ?_,fun x => ?_⟩
    · have hx := hg.2 x
      rw [zero] at hx
      exact hx
    · have hx := hr.2 x
      rw [zero] at hx
      exact hx

def jump (i j : Fin q) (le : e i+1 ≤ e j) : Observation O O := by
  let c := cellEntry p q e i j 1
  refine matrixObservation p q e (Nat.zero_lt_of_lt hp) c ?_
  intro u v
  by_cases h : u=i ∧ v=j
  · obtain ⟨rfl,rfl⟩ := h
    exact Nat.dvd_trans (Nat.pow_dvd_pow p (by omega)) (Nat.dvd_mul_left _ _)
  · change _ ∣ ((if u=i ∧ v=j then 1 else 0) % _)*_
    simp [h]

theorem jump_map (i j : Fin q) (le : e i+1 ≤ e j) (x : O) (u : Fin q) :
    ((jump p q e i j le).map x u).val =
      if u=i then (x j).val % p^(e u+1) else 0 := by
  change rowSum (List.finRange q) (fun v => (cellEntry p q e i j 1 u v).val*(x v).val)
    % p^(e u+1) = _
  by_cases h : u=i
  · have he : (fun v => (cellEntry p q e i j 1 u v).val*(x v).val) =
      fun v => if v=j then (1 % p^(e u+1))*(x v).val else 0 := by
      funext v
      by_cases g : v=j <;> simp [cellEntry,h,g]
    rw [he,rowSum_unit,ite_eq_left h,Nat.mod_mul_mod,Nat.one_mul]
  · rw [ite_eq_right h,rowSum_zero]
    · exact Nat.zero_mod _
    · intro v _
      simp [cellEntry,h]

theorem jump_invisible (i j : Fin q) (le : e i+1 ≤ e j) :
    KillsLevel p 1 (jump p q e i j le) := by
  intro x hx
  have hj := (killed_coordinate p q (Nat.zero_lt_of_lt hp) e 1 x).1 hx j
  funext u
  apply Fin.ext
  change ((jump p q e i j le).map x u).val = 0
  rw [jump_map]
  split
  · rename_i h
    subst u
    apply Nat.mod_eq_zero_of_dvd
    apply Nat.dvd_trans (Nat.pow_dvd_pow p le)
    simpa [levelColumn] using hj
  · rfl

theorem paired_jump (i j : Fin q) (le : e i+1 ≤ e j) :
    properPair p (jump p q e i j le) (cell p q e j j rfl p) := by
  let n := jump p q e i j le
  let d := cell p q e j j rfl p
  have ne : j ≠ i := by intro h; subst j; omega
  intro x
  have hz : (n.map x j).val = 0 := by rw [jump_map,ite_eq_right ne]
  refine ⟨?_, ?_, ?_⟩
  · funext u
    apply Fin.ext
    change (n.map (n.map x) u).val = 0
    rw [jump_map,hz]
    split <;> simp
  · funext u
    apply Fin.ext
    change (d.map (n.map x) u).val = 0
    rw [cell_map,hz]
    split <;> simp
  · funext u
    apply Fin.ext
    change (n.map (d.map x) u).val = (multiple p (n.map x) u).val
    rw [jump_map,product_multiple,jump_map,cell_map,ite_eq_left rfl]
    split
    · rename_i h
      subst u
      rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow p (by omega)),Nat.mul_mod_mod]
    · simp

theorem jump_survives (i j : Fin q) (le : e i+1 ≤ e j) (k : Nat) (hk : k < e i+1) :
    steps p k ((jump p q e i j le).map (ambientUnit p q hp e j)) ≠ Carrier.z := by
  intro h
  have hc := congrArg (fun x : O => (x i).val) h
  change (steps p k ((jump p q e i j le).map (ambientUnit p q hp e j)) i).val = 0 at hc
  rw [product_steps,jump_map,ite_eq_left rfl,value_ambientUnit,ite_eq_left rfl,
    Nat.mul_mod_mod,Nat.mul_one,Nat.mod_eq_of_lt (Nat.pow_lt_pow_right hp hk)] at hc
  exact (Nat.ne_of_gt (Nat.pow_pos (Nat.zero_lt_of_lt hp))) hc

theorem unique_sharp (i j : Fin q) (le : e i+1 ≤ e j) (a : Nat)
    (upper : ∀ l, e l+1 ≤ a) (k : Nat) (hk : k < e i+1) :
    let all := mixed_uniform_exponent p q e (Nat.zero_lt_of_lt hp) a upper
    let n : InvisibleMap p O := ⟨jump p q e i j le,jump_invisible p q e i j le⟩
    let d : InvisibleMap p O := ⟨cell p q e j j rfl p,cell_p_invisible p q e j j rfl⟩
    (∃ x, (repeatedRing n.val d.val k).map x ≠ Carrier.z) ∧
    (∃ x, (repeatedGroup p a all n d k).val.map x ≠ Carrier.z) := by
  let n : InvisibleMap p O := ⟨jump p q e i j le,jump_invisible p q e i j le⟩
  let d : InvisibleMap p O := ⟨cell p q e j j rfl p,cell_p_invisible p q e j j rfl⟩
  let all := mixed_uniform_exponent p q e (Nat.zero_lt_of_lt hp) a upper
  let x := ambientUnit p q hp e j
  have pp := paired_jump p q e i j le
  have nonzero := jump_survives p q e i j le k hk
  refine ⟨⟨x,?_⟩,⟨forwardPath (nearUnit p a all d.val d.property) k x,?_⟩⟩
  · rw [(repeated_ring_witness pp k x).2]
    exact nonzero
  · rw [(repeated_group_witness p a all n d pp k x).2]
    exact nonzero

theorem unique_exact_length (i j : Fin q) (a b : Nat) (ha : e j+1=a) (hi : e i+1=b)
    (lt : b<a) (upper : ∀ l, e l+1 ≤ a) (bound : ∀ l ≠ j, e l+1 ≤ b)
    (len : Nat) (pos : 0 < len) :
    let all := mixed_uniform_exponent p q e (Nat.zero_lt_of_lt hp) a upper
    VanishesAt p a all len ↔ b+1 ≤ len := by
  let all := mixed_uniform_exponent p q e (Nat.zero_lt_of_lt hp) a upper
  constructor
  · intro van
    apply Classical.byContradiction
    intro notle
    let k := len-1
    have le : e i+1 ≤ e j := by omega
    let n : InvisibleMap p O := ⟨jump p q e i j le,jump_invisible p q e i j le⟩
    let d : InvisibleMap p O := ⟨cell p q e j j rfl p,cell_p_invisible p q e j j rfl⟩
    obtain ⟨_,x,hx⟩ := unique_sharp p q e i j le a upper k (by omega)
    exact hx (by
      rw [repeated_is_group_chain]
      exact (van n (List.replicate k d) (by simp; omega)).1 x)
  · exact unique_upper p q e j a b ha upper bound (by omega) len

theorem combined_exact_length (i j : Fin q) (distinct : i ≠ j) (a b : Nat)
    (ha : e j+1=a) (hi : e i+1=b) (upper : ∀ l, e l+1 ≤ a)
    (bound : ∀ l ≠ j, e l+1 ≤ b) (len : Nat) (pos : 0 < len) :
    let all := mixed_uniform_exponent p q e (Nat.zero_lt_of_lt hp) a upper
    VanishesAt p a all len ↔ min (a-1) b + 1 ≤ len := by
  by_cases h : b=a
  · rw [h, Nat.min_eq_left (by omega),show a-1+1=a by omega]
    exact exact_vanishing_length p q e i j distinct a (hi.trans h) ha upper len pos
  · have lt : b<a := by have hb := upper i; omega
    rw [Nat.min_eq_right (by omega)]
    exact unique_exact_length p q e i j a b ha hi lt upper bound len pos

theorem singleton_exact_length (j : Fin q) (single : ∀ l, l=j) (a : Nat)
    (ha : e j+1=a) (upper : ∀ l, e l+1 ≤ a) (len : Nat) (pos : 0 < len) :
    let all := mixed_uniform_exponent p q e (Nat.zero_lt_of_lt hp) a upper
    VanishesAt p a all len ↔ min a 2 ≤ len := by
  let all := mixed_uniform_exponent p q e (Nat.zero_lt_of_lt hp) a upper
  by_cases h : a=1
  · have hev : min a 2 = a := by omega
    rw [hev]
    exact ⟨fun _ => by omega,upper_and_exponent_one p a all len⟩
  · have hev : min a 2 = 2 := by omega
    rw [hev]
    constructor
    · intro vn
      apply Classical.byContradiction
      intro short
      let n : InvisibleMap p O := ⟨cell p q e j j rfl p,cell_p_invisible p q e j j rfl⟩
      have nz := coordinate_survives p q e j j rfl 0 (by omega)
      exact nz ((vn n [] (by simp; omega)).1 (ambientUnit p q hp e j))
    · intro le
      exact unique_upper p q e j a 1 ha upper (fun l h => (h (single l)).elim) (by decide) len le

end Coordinates

#print axioms unique_upper
#print axioms unique_sharp
#print axioms combined_exact_length
#print axioms singleton_exact_length
end SignalY.UniqueMaximalExponent

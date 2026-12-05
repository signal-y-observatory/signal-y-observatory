import SignalY.ExactInvisibleAnnihilator

/-! §7.325.2: the scalar residue and the terminal remainder of the center. -/
namespace SignalY.ScalarTerminalCenter
open SignalY.AffineSections SignalY.NestedAffineFibers SignalY.PrivateTerminalDirections
open SignalY.PrimarySocleObservation SignalY.SocleAutomorphismLift
open SignalY.InvisibleEndomorphisms SignalY.OrderLoweringFiltration
open SignalY.InvisibleAutomorphismFiltration SignalY.SplitSocleLifting SignalY.ExactGroupCommutator
open SignalY.UniformMaximalExponent SignalY.UniqueMaximalExponent
open SignalY.PenultimateCorrespondence SignalY.ExactInvisibleAnnihilator
open scoped SignalY.AffineSections
variable {G : Type u} [Carrier G]

def scalar (s : Nat) : Observation G G := scalarEnd s ident

theorem scalar_map (s : Nat) (x : G) : (scalar s).map x = multiple s x :=
  scalarEnd_map s ident x

theorem multiple_sum (a b : Nat) (x : G) :
    multiple (a+b) x = multiple a x ⋆ₐ multiple b x := by
  induction b with
  | zero => exact (Carrier.rightZero _).symm
  | succ b ih => change multiple (a+b) x ⋆ₐ x = _; rw [ih,Carrier.assoc,multiple]

theorem multiple_product (p k : Nat) (x : G) :
    multiple (p*k) x = multiple k (multiple p x) := by
  induction k with
  | zero => simp [multiple]
  | succ k ih => rw [Nat.mul_succ,multiple_sum,ih,multiple]

theorem scalar_invisible (p s : Nat) (div : p ∣ s) : KillsLevel p 1 (scalar s : Observation G G) := by
  obtain ⟨k,rfl⟩ := div
  intro x hx
  change multiple p x = Carrier.z at hx
  rw [scalar_map,multiple_product,hx,multiple_zero]

def Central (p : Nat) (c : Observation G G) :=
  KillsLevel p 1 c ∧ ∀ n : Observation G G, KillsLevel p 1 n →
    ∀ x, c.map (n.map x) = n.map (c.map x)

theorem central_add (p s : Nat) {r : Observation G G} (div : p ∣ s) (h : Ann p r) :
    Central p (addEnd (scalar s) r) := by
  refine ⟨add_level (scalar_invisible p s div) h.1,fun n hn x => ?_⟩
  change (scalar s).map (n.map x) ⋆ₐ r.map (n.map x) =
    n.map ((scalar s).map x ⋆ₐ r.map x)
  rw [n.mapAdd,(h.2 n hn x).1,(h.2 n hn x).2,Carrier.rightZero,Carrier.rightZero]
  simpa only [scalar_map] using (map_multiple n s x).symm

theorem group_center_equiv (p a : Nat) (all : ∀ x : G, Killed p a x) (n : InvisibleMap p G) :
    GroupCenter p a all 1 n ↔ Central p n.val := by
  rw [group_center_chain]
  constructor
  · intro h
    refine ⟨n.property,fun m hm x => diff_eq_zero.1 ?_⟩
    let mm : InvisibleMap p G := ⟨m,hm⟩
    let t := nearUnit p a all n.val n.property
    let s := nearUnit p a all m hm
    have z := h [mm] rfl (s.forward.map (t.forward.map x))
    change (groupDisplacement t s).map (s.forward.map (t.forward.map x)) = Carrier.z at z
    rw [exact_identity t s n.val m rfl rfl] at z
    change (ringBracket n.val m).map (t.backward.map (s.backward.map (s.forward.map (t.forward.map x)))) = _ at z
    rwa [s.left,t.left] at z
  · intro h fs len x
    cases fs with
    | nil => simp at len
    | cons m rest =>
      have e : rest = [] := by simpa using len
      subst rest
      change (groupDisplacement (nearUnit p a all n.val n.property) (nearUnit p a all m.val m.property)).map x = _
      rw [exact_identity _ _ _ _ rfl rfl]
      exact diff_eq_zero.2 (h.2 _ m.property _)

section Coordinates
variable (p q : Nat) [BigBase p] (e : Fin q → Nat)
local notation "hp" => BigBase.gt (p := p)
local notation "hpos" => Nat.zero_lt_of_lt hp
local instance : Carrier (PrimaryProduct p q e) := productCarrier p q e hpos
local notation "O" => PrimaryProduct p q e
local notation "unitAt" => ambientUnit p q hp e

theorem multiple_unit_coordinate (s : Nat) (i j : Fin q) :
    (multiple s (unitAt j) i).val =
      if i=j then s%p^(e i+1) else 0 := by
  rw [product_multiple,value_ambientUnit]
  split <;> simp

theorem cell_unit (j m : Fin q) (he : e j=e m) (r : Nat) :
    (cell p q e j m he r).map (unitAt m) = multiple r (unitAt j) := by
  funext i; apply Fin.ext
  rw [cell_map,multiple_unit_coordinate,value_ambientUnit,ite_eq_left rfl,Nat.mul_one]

theorem center_offdiag (c : Observation O O) (h : Central p c) (i j : Fin q) (ne : i≠j) :
    (multiple p (c.map (unitAt j)) i).val = 0 := by
  let d := cell p q e j j rfl p
  have eq := h.2 d (cell_p_invisible p q e j j rfl) (unitAt j)
  rw [cell_unit,map_multiple] at eq
  have v := congrArg (fun x : O => (x i).val) eq
  rwa [cell_map,ite_eq_right ne] at v

theorem center_short_column (c : Observation O O) (h : Central p c) (j m : Fin q)
    (short : e j+1 ≤ e m) :
    c.map (unitAt j) = multiple (c.map (unitAt m) m).val (unitAt j) := by
  let d := jump p q e j m short
  have eq := h.2 d (jump_invisible p q e j m short) (unitAt m)
  rw [jump_on_origin] at eq
  refine eq.trans ?_
  funext i; apply Fin.ext
  rw [jump_map,multiple_unit_coordinate]

theorem center_tall_column (c : Observation O O) (h : Central p c) (j m : Fin q)
    (he : e j=e m) :
    multiple p (c.map (unitAt j)) = multiple p (multiple (c.map (unitAt m) m).val (unitAt j)) := by
  let d := cell p q e j m he p
  have eq := h.2 d (cell_p_invisible p q e j m he) (unitAt m)
  rw [cell_unit,map_multiple] at eq
  refine eq.trans ?_
  funext i; apply Fin.ext
  rw [cell_map,product_multiple,multiple_unit_coordinate]
  split
  · rw [Nat.mul_mod_mod]
  · simp

theorem recover_raw_scalar (a : Nat) (m : Fin q) (hm : e m+1=a)
    (upper : ∀ j, e j+1 ≤ a) (c : Observation O O) (hc : Central p c) :
    p ∣ (c.map (unitAt m) m).val := by
  have h := top_is_multiple p q e m a hm upper ⟨c,hc.1⟩ (unitAt m)
  obtain ⟨y,hy⟩ := h
  have eq := congrArg (fun x : O => (x m).val) hy
  rw [top_coord,ite_eq_left rfl,product_multiple] at eq
  rw [eq]
  exact (Nat.dvd_mod_iff (by simpa using Nat.pow_dvd_pow p (show 1 ≤ e m+1 by omega))).2
    (Nat.dvd_mul_right _ _)

theorem scalar_short_mod (a : Nat) (ha : 2 ≤ a) (j : Fin q)
    (short : e j+1<a) (s : Nat) :
    multiple (s%p^(a-1)) (unitAt j) = multiple s (unitAt j) := by
  funext i; apply Fin.ext
  rw [multiple_unit_coordinate,multiple_unit_coordinate]
  split
  · rename_i h; subst i
    exact Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow p (by omega))
  · rfl

theorem scalar_times_p_mod (a : Nat) (ha : 2 ≤ a) (j : Fin q)
    (tall : e j+1=a) (s : Nat) :
    multiple p (multiple (s%p^(a-1)) (unitAt j)) = multiple p (multiple s (unitAt j)) := by
  funext i; apply Fin.ext
  have eval (r : Nat) : (multiple p (multiple r (unitAt j)) i).val =
      p*(if i=j then r%p^(e i+1) else 0)%p^(e i+1) :=
    (product_multiple p q e hpos p (multiple r (unitAt j)) i).trans
      (congrArg (fun z => p*z%p^(e i+1)) (multiple_unit_coordinate p q e r i j))
  simp only [eval]
  split
  · rename_i h; subst i
    simp only [Nat.mul_mod_mod]
    have eq : p^a = p*p^(a-1) := by
      exact (congrArg (p^·) (show a=a-1+1 by omega)).trans ((Nat.pow_succ p _).trans (Nat.mul_comm _ _))
    simp only [tall,eq,Nat.mul_mod_mul_left,Nat.mod_mod]
  · simp

def scalarResidue (a : Nat) (m : Fin q) (c : Observation O O) :=
  (c.map (unitAt m) m).val % p^(a-1)

theorem central_remainder (a : Nat) (ha : 2 ≤ a) (m : Fin q) (hm : e m+1=a)
    (upper : ∀ j, e j+1 ≤ a) (c : Observation O O) (h : Central p c) :
    p ∣ scalarResidue p q e a m c ∧ Ann p (diffEnd c (scalar (scalarResidue p q e a m c))) := by
  let raw := (c.map (unitAt m) m).val
  let r := scalarResidue p q e a m c
  have dr : p ∣ r := (Nat.dvd_mod_iff (by simpa using Nat.pow_dvd_pow p (show 1≤a-1 by omega))).2
    (recover_raw_scalar p q e a m hm upper c h)
  refine ⟨dr,(ann_iff_entries p q e a ha m hm upper _).2 ?_⟩
  constructor
  · intro i j
    have hq : multiple p (c.map (unitAt j)) = multiple p (multiple r (unitAt j)) := by
      by_cases short : e j+1<a
      · rw [center_short_column p q e c h j m (by omega)]
        exact congrArg (multiple p) (scalar_short_mod p q e a ha j short raw).symm
      · have tall : e j+1=a := by have hj := upper j; omega
        exact (center_tall_column p q e c h j m (by omega)).trans
          (scalar_times_p_mod p q e a ha j tall raw).symm
    have hz : multiple p (diff (c.map (unitAt j)) (multiple r (unitAt j))) = Carrier.z := by
      change (timesP p).map (diff (c.map (unitAt j)) (multiple r (unitAt j))) = _
      rw [map_diff]
      exact diff_eq_zero.2 hq
    have he := congrArg (fun x : O => (x i).val) hz
    change (multiple p (diff (c.map (unitAt j)) (multiple r (unitAt j))) i).val = 0 at he
    rw [product_multiple,Nat.mul_comm] at he
    change p^(e i+1) ∣ (diff (c.map (unitAt j)) ((scalar r).map (unitAt j)) i).val*p
    rw [scalar_map]
    exact Nat.dvd_of_mod_eq_zero he
  · intro i j short
    have hq : c.map (unitAt j) = multiple r (unitAt j) :=
      (center_short_column p q e c h j m (by omega)).trans
        (scalar_short_mod p q e a ha j short raw).symm
    change (diff (c.map (unitAt j)) ((scalar r).map (unitAt j)) i).val = 0
    rw [scalar_map,hq,diff_refl]
    rfl

theorem scalar_canonical_bound (a : Nat) (ha : 2 ≤ a) (t : Fin (p^(a-2))) :
    p*t.val < p^(a-1) := by
  have ht := Nat.mul_lt_mul_of_pos_left t.isLt hpos
  rw [← Nat.pow_succ'] at ht
  exact (show a-2+1=a-1 by omega) ▸ ht

theorem ann_anchor_div (a : Nat) (m : Fin q) (hm : e m+1=a)
    {c : Observation O O} (hc : Ann p c) :
    p^(a-1) ∣ (c.map (unitAt m) m).val := by
  have hx := ann_terminal hc (unitAt m)
  have v := congrArg (fun x : O => (x m).val) hx
  change (multiple p (c.map (unitAt m)) m).val=0 at v
  rw [product_multiple,Nat.mul_comm] at v
  have w := (power_annihilation_iff p (e m+1) 1 _ hpos).1 (by simpa using Nat.dvd_of_mod_eq_zero v)
  exact (congrArg (fun u => p^(u-1)) hm) ▸ w

theorem recover_scalar (a : Nat) (ha : 2 ≤ a) (m : Fin q) (hm : e m+1=a)
    (t : Fin (p^(a-2))) {c : Observation O O} (hc : Ann p c) :
    scalarResidue p q e a m (addEnd (scalar (p*t.val)) c) = p*t.val := by
  have bound := scalar_canonical_bound p a ha t
  have div := ann_anchor_div p q e a m hm hc
  unfold scalarResidue
  change (((scalar (p*t.val)).map (unitAt m) m).val+(c.map (unitAt m) m).val) %
    p^(e m+1) % p^(a-1) = _
  rw [scalar_map,multiple_unit_coordinate,ite_eq_left rfl,
    Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow p (by omega))]
  have lt : p*t.val < p^(e m+1) := Nat.lt_of_lt_of_le bound (Nat.pow_le_pow_right hpos (by omega))
  rw [Nat.mod_eq_of_lt lt]
  rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd div,Nat.add_zero,Nat.mod_mod,Nat.mod_eq_of_lt bound]

abbrev canonicalParts (a : Nat) := Fin (p^(a-2)) × {r : Observation O O // Ann p r}

def assembleCenter (a : Nat) (parts : canonicalParts p q e a) : {c : Observation O O // Central p c} :=
  ⟨addEnd (scalar (p*parts.1.val)) parts.2.val,
    central_add p _ (Nat.dvd_mul_right _ _) parts.2.property⟩

def recoverCenter (a : Nat) (ha : 2 ≤ a) (m : Fin q) (hm : e m+1=a)
    (upper : ∀ j, e j+1 ≤ a) (c : {c : Observation O O // Central p c}) :
    canonicalParts p q e a := by
  let r := scalarResidue p q e a m c.val
  have h := central_remainder p q e a ha m hm upper c.val c.property
  refine (⟨r/p,?_⟩,⟨diffEnd c.val (scalar r),h.2⟩)
  apply (Nat.div_lt_iff_lt_mul hpos).2
  rw [← Nat.pow_succ,show (a-2).succ=a-1 by omega]
  exact Nat.mod_lt _ (Nat.pow_pos hpos)

theorem assemble_recover (a : Nat) (ha : 2 ≤ a) (m : Fin q) (hm : e m+1=a)
    (upper : ∀ j, e j+1 ≤ a) (c : {c : Observation O O // Central p c}) :
    assembleCenter p q e a (recoverCenter p q e a ha m hm upper c) = c := by
  have div := (central_remainder p q e a ha m hm upper c.val c.property).1
  let r := scalarResidue p q e a m c.val
  apply Subtype.ext
  apply map_ext
  funext x
  change (scalar (p*(r/p))).map x ⋆ₐ diff (c.val.map x) ((scalar r).map x) = _
  rw [Nat.mul_comm p,Nat.div_mul_cancel div,Carrier.comm,diff_recovers]

theorem recover_assemble (a : Nat) (ha : 2 ≤ a) (m : Fin q) (hm : e m+1=a)
    (upper : ∀ j, e j+1 ≤ a) (parts : canonicalParts p q e a) :
    recoverCenter p q e a ha m hm upper (assembleCenter p q e a parts) = parts := by
  have hs := recover_scalar p q e a ha m hm parts.1 parts.2.property
  apply Prod.ext
  · apply Fin.ext
    change scalarResidue p q e a m (addEnd (scalar (p*parts.1.val)) parts.2.val) / p = _
    rw [hs,Nat.mul_comm,Nat.mul_div_cancel _ hpos]
  · apply Subtype.ext
    apply map_ext
    funext x
    change diff (((scalar (p*parts.1.val)).map x) ⋆ₐ parts.2.val.map x)
      ((scalar (scalarResidue p q e a m (addEnd (scalar (p*parts.1.val)) parts.2.val))).map x) = _
    rw [hs,Carrier.comm ((scalar (p*parts.1.val)).map x),diff,Carrier.assoc,Carrier.rightInv,Carrier.rightZero]

theorem anchor_independent (a : Nat) (ha : 2 ≤ a) (m j : Fin q) (hm : e m+1=a)
    (hj : e j+1=a) (upper : ∀ l, e l+1 ≤ a) (c : {c : Observation O O // Central p c}) :
    scalarResidue p q e a m c.val = scalarResidue p q e a j c.val := by
  let parts := recoverCenter p q e a ha m hm upper c
  have he : (assembleCenter p q e a parts).val = c.val :=
    congrArg Subtype.val (assemble_recover p q e a ha m hm upper c)
  rw [← he]
  exact (recover_scalar p q e a ha m hm parts.1 parts.2.property).trans
    (recover_scalar p q e a ha j hj parts.1 parts.2.property).symm

def centerCodec (a : Nat) (ha : 2 ≤ a) (m : Fin q) (hm : e m+1=a)
    (upper : ∀ j, e j+1 ≤ a) :
    FiniteCodec {c : Observation O O // Central p c} (p^(a-2+q*maxSourceCount q e a)) := by
  let terminal := annihilatorCodec p q e a ha m hm upper
  have h : 0 < p^(a-2) := Nat.pow_pos hpos
  let read := recoverCenter p q e a ha m hm upper
  let write := assembleCenter p q e a
  rw [Nat.pow_add]
  refine ⟨fun c => joinRadix (read c).1 (terminal.encode (read c).2),
    fun r => write (lowRadix h r,terminal.decode (highRadix h r)),?_,?_⟩
  · intro c
    rw [low_join,high_join,terminal.left]
    exact assemble_recover p q e a ha m hm upper c
  · intro r
    have he := recover_assemble p q e a ha m hm upper (lowRadix h r,terminal.decode (highRadix h r))
    change joinRadix (read (write _)).1 (terminal.encode (read (write _)).2) = _
    dsimp [read,write]
    rw [he,terminal.right,join_low_high]

def groupCenterCodec (a : Nat) (ha : 2 ≤ a) (m : Fin q) (hm : e m+1=a)
    (upper : ∀ j, e j+1 ≤ a) :
    let all := mixed_uniform_exponent p q e hpos a upper
    FiniteCodec {c : InvisibleMap p O // GroupCenter p a all 1 c} (p^(a-2+q*maxSourceCount q e a)) := by
  let all := mixed_uniform_exponent p q e hpos a upper
  let co := centerCodec p q e a ha m hm upper
  let F : {c : InvisibleMap p O // GroupCenter p a all 1 c} → {c : Observation O O // Central p c} :=
    fun c => ⟨c.val.val,(group_center_equiv p a all c.val).1 c.property⟩
  let B : {c : Observation O O // Central p c} → {c : InvisibleMap p O // GroupCenter p a all 1 c} :=
    fun c => ⟨⟨c.val,c.property.1⟩,(group_center_equiv p a all _).2 c.property⟩
  refine ⟨fun x => co.encode (F x),fun r => B (co.decode r),?_,?_⟩
  · intro x
    rw [co.left]
  · intro r
    have eq : F (B (co.decode r)) = co.decode r := Subtype.ext rfl
    rw [eq,co.right]

theorem scalar_intersection (a : Nat) (ha : 2 ≤ a) (m : Fin q) (hm : e m+1=a)
    (upper : ∀ j, e j+1 ≤ a) (s : Nat) :
    Ann p (scalar s : Observation O O) ↔ p^(a-1) ∣ s := by
  constructor
  · intro h
    have d := ann_anchor_div p q e a m hm h
    change p^(a-1) ∣ ((scalar s).map (unitAt m) m).val at d
    rw [scalar_map,multiple_unit_coordinate,ite_eq_left rfl,hm] at d
    exact (Nat.dvd_mod_iff (Nat.pow_dvd_pow p (by omega))).1 d
  · intro d
    apply (ann_iff_entries p q e a ha m hm upper _).2
    constructor
    · intro i j
      change p^(e i+1) ∣ ((scalar s).map (unitAt j) i).val*p
      rw [scalar_map,multiple_unit_coordinate]
      split
      · have ds : p^a ∣ s*p := by
          rw [show a=(a-1)+1 by omega,Nat.pow_succ]
          exact Nat.mul_dvd_mul_right d _
        have dl := Nat.dvd_trans (Nat.pow_dvd_pow p (upper i)) ds
        apply Nat.dvd_of_mod_eq_zero
        rw [Nat.mod_mul_mod,Nat.mod_eq_zero_of_dvd dl]
      · simp
    · intro i j short
      change ((scalar s).map (unitAt j) i).val=0
      rw [scalar_map,multiple_unit_coordinate]
      split
      · rename_i eq
        subst i
        exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.pow_dvd_pow p (by omega)) d)
      · rfl

theorem center_iff_scalar_terminal (a : Nat) (ha : 2 ≤ a) (m : Fin q) (hm : e m+1=a)
    (upper : ∀ j, e j+1 ≤ a) (c : Observation O O) :
    Central p c ↔ ∃ s : Nat, p ∣ s ∧ ∃ r : Observation O O, Ann p r ∧ c=addEnd (scalar s) r := by
  constructor
  · intro h
    let s := scalarResidue p q e a m c
    have hs := central_remainder p q e a ha m hm upper c h
    refine ⟨s,hs.1,diffEnd c (scalar s),hs.2,map_ext p q e _ _ ?_⟩
    funext x
    change c.map x = (scalar s).map x ⋆ₐ diff (c.map x) ((scalar s).map x)
    rw [Carrier.comm,diff_recovers]
  · rintro ⟨s,hs,r,hr,rfl⟩
    exact central_add p s hs hr

end Coordinates

#print axioms group_center_equiv
#print axioms central_remainder
#print axioms center_iff_scalar_terminal
#print axioms scalar_intersection
#print axioms anchor_independent
#print axioms centerCodec
#print axioms groupCenterCodec
end SignalY.ScalarTerminalCenter

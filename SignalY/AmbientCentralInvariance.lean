import SignalY.DirectionalConnectingClasses

/-! §7.328.5: ambient conjugation, terminal differences and the orbit gate. -/
namespace SignalY.AmbientCentralInvariance
open SignalY.AffineSections SignalY.NestedAffineFibers SignalY.PrimarySocleObservation
open SignalY.InvisibleEndomorphisms SignalY.OrderLoweringFiltration SignalY.InvisibleAutomorphismFiltration
open SignalY.SplitSocleLifting SignalY.ExactGroupCommutator SignalY.UniformMaximalExponent
open SignalY.PenultimateCorrespondence SignalY.AdditiveCentralTests SignalY.AssociativeIdealGate
open SignalY.UniqueMaximalExponent SignalY.TerminalRightAction SignalY.TerminalUpperCenter
open SignalY.OrderPLiftingObstruction SignalY.MultiplicativeRepresentative
open SignalY.ConditionalCentralLifting SignalY.IteratedLeadingResidue SignalY.ExactCorrectionCoordinates
open scoped SignalY.AffineSections
variable {G : Type u} [Carrier G]
local instance (p : Nat) : Carrier (InvisibleMap p G) := invisibleCarrier p

def conjugate (p : Nat) (u : Lift (G := G)) (n : InvisibleMap p G) : InvisibleMap p G :=
  ⟨transport u n.val,transport_level u n.property⟩

theorem conjugate_unwind (p : Nat) (u : Lift (G := G)) (n : InvisibleMap p G) :
    conjugate p (inverseLift u) (conjugate p u n) = n := by
  apply Subtype.ext
  apply obs_ext
  intro x
  change u.backward.map (u.forward.map (n.val.map (u.backward.map (u.forward.map x)))) = _
  rw [u.left,u.left]

theorem conjugate_rewind (p : Nat) (u : Lift (G := G)) (n : InvisibleMap p G) :
    conjugate p u (conjugate p (inverseLift u) n) = n :=
  conjugate_unwind p (inverseLift u) n

theorem conjugate_zero (p : Nat) (u : Lift (G := G)) :
    conjugate p u (Carrier.z : InvisibleMap p G) = Carrier.z := by
  apply Subtype.ext
  apply obs_ext
  intro x
  exact u.forward.mapZero

theorem conjugate_add (p : Nat) (u : Lift (G := G)) (n m : InvisibleMap p G) :
    conjugate p u (n ⋆ₐ m) = conjugate p u n ⋆ₐ conjugate p u m := by
  apply Subtype.ext
  apply obs_ext
  intro x
  exact u.forward.mapAdd _ _

theorem conjugate_diff (p : Nat) (u : Lift (G := G)) (n m : InvisibleMap p G) :
    conjugate p u (diff n m) = diff (conjugate p u n) (conjugate p u m) := by
  apply Subtype.ext
  apply obs_ext
  intro x
  rw [inv_diff_map]
  change u.forward.map ((diff n m).val.map (u.backward.map x)) = _
  rw [inv_diff_map,map_diff]
  rfl

theorem conjugate_scale (p k : Nat) (u : Lift (G := G)) (n : InvisibleMap p G) :
    conjugate p u (multiple k n) = multiple k (conjugate p u n) := by
  induction k with
  | zero => exact conjugate_zero p u
  | succ k ih => rw [multiple,conjugate_add,ih,multiple]

/-- The near-identity coordinates are precisely the units whose
restriction to the p-torsion carrier is the identity. -/
theorem restriction_kernel (p : Nat) (t : Lift (G := G)) :
    (∀ x, Killed p 1 x → t.forward.map x = x) ↔
      ∃ n : InvisibleMap p G, t.forward.map = (near n.val).map := by
  constructor
  · intro h
    exact ⟨⟨diffEnd t.forward ident,(fixes_iff_difference p 1 _).1 h⟩,
      funext (fun x => (near_recovers t.forward x).symm)⟩
  · rintro ⟨n,hn⟩
    intro x hx
    rw [hn]
    exact near_on_level n.property hx

section Group
variable (p a : Nat) (all : ∀ x : G, Killed p a x)
local infixr:68 " ⊙ " => adj p
local notation "inv" => adjInverse p a all

theorem conjugate_near (u : Lift (G := G)) (n : InvisibleMap p G) (x : G) :
    (near (conjugate p u n).val).map x =
      u.forward.map ((near n.val).map (u.backward.map x)) := by
  change (near (transport u n.val)).map x = _
  simpa only [u.right] using (transport_replay u n.val (u.backward.map x)).symm

theorem conjugate_adj (u : Lift (G := G)) (n m : InvisibleMap p G) :
    conjugate p u (n ⊙ m) = conjugate p u n ⊙ conjugate p u m := by
  apply near_faithful p
  intro x
  rw [conjugate_near,adj_replay,adj_replay,conjugate_near,conjugate_near,u.left]

private theorem inverse_unique (n m : InvisibleMap p G)
    (h : n ⊙ m = Carrier.z) : m = inv n := by
  calc
    m = Carrier.z ⊙ m := (adj_lid p _).symm
    _ = (inv n ⊙ n) ⊙ m := by rw [(adj_inverse_laws p a all n).2]
    _ = inv n ⊙ (n ⊙ m) := adj_assoc p _ _ _
    _ = inv n := by rw [h,adj_rid]

theorem conjugate_inverse (u : Lift (G := G)) (n : InvisibleMap p G) :
    conjugate p u (inv n) = inv (conjugate p u n) := by
  apply inverse_unique p a all
  rw [← conjugate_adj,(adj_inverse_laws p a all n).1,conjugate_zero]

theorem conjugate_step (u : Lift (G := G)) (n m : InvisibleMap p G) :
    conjugate p u (groupStep p a all n m) =
      groupStep p a all (conjugate p u n) (conjugate p u m) := by
  simp only [groupStep_eq_unit_word,conjugate_adj,conjugate_inverse]

theorem ambient_center_stable (u : Lift (G := G)) (k : Nat) (n : InvisibleMap p G)
    (h : GroupCenter p a all k n) : GroupCenter p a all k (conjugate p u n) := by
  induction k generalizing n with
  | zero =>
    intro x
    rw [conjugate_near,h _,u.right]
  | succ k ih =>
    intro x
    have hx := ih _ (h (conjugate p (inverseLift u) x))
    rwa [conjugate_step,conjugate_rewind] at hx

theorem ambient_center_iff (u : Lift (G := G)) (k : Nat) (n : InvisibleMap p G) :
    GroupCenter p a all k (conjugate p u n) ↔ GroupCenter p a all k n := by
  refine ⟨?_,ambient_center_stable p a all u k n⟩
  intro h
  have h' := ambient_center_stable p a all (inverseLift u) k _ h
  rwa [conjugate_unwind] at h'

theorem groupStep_zero (n : InvisibleMap p G) : groupStep p a all Carrier.z n = Carrier.z := by
  have zi : inv (Carrier.z : InvisibleMap p G) = Carrier.z :=
    (inverse_unique p a all _ _ (adj_lid p Carrier.z)).symm
  rw [groupStep_eq_unit_word,zi,adj_lid,adj_lid,(adj_inverse_laws p a all n).1]

theorem center_inverse (k : Nat) (n : InvisibleMap p G) (h : GroupCenter p a all k n) :
    GroupCenter p a all k (inv n) := by
  induction k generalizing n with
  | zero =>
    intro x
    let t := nearUnit p a all n.val n.property
    rw [inverse_replays]
    have hh : t.forward.map x = x := h x
    exact (congrArg t.backward.map hh).symm.trans (t.left x)
  | succ k ih =>
    intro x
    have he := groupStep_product p a all n (inv n) x
    rw [(adj_inverse_laws p a all n).1,groupStep_zero] at he
    rw [inverse_unique p a all _ _ he.symm]
    exact ih _ (h _)

def ambientDifference (u : Lift (G := G)) (n : InvisibleMap p G) :=
  diff (conjugate p u n) n

theorem ambient_relative_exact (u : Lift (G := G)) (n : InvisibleMap p G) :
    adj p (conjugate p u n) (inv n) =
      postcompose p (ambientDifference p u n) (nearUnit p a all n.val n.property).backward :=
  exact_change p a all (conjugate p u n) n

theorem terminal_ambient_difference (u : Lift (G := G)) (k : Nat) (n : InvisibleMap p G)
    (h : GroupCenter p a all k n) (ht : Terminal p (ambientDifference p u n)) :
    VLayer p k (ambientDifference p u n) := by
  have hc := group_center_product p a all k _ _
    (ambient_center_stable p a all u k n h) (center_inverse p a all k n h)
  rw [ambient_relative_exact] at hc
  have ht' := terminal_postcompose p _ (nearUnit p a all n.val n.property).backward ht
  exact (vlayer_unit_iff p k _ _).1
    ((terminal_group_center_iff p a all k _ ht').1 hc)

theorem ambient_residue_preserved (u : Lift (G := G)) (k : Nat) (n : InvisibleMap p G)
    (h : KillsLevel p k (ambientDifference p u n).val) :
    SameResidue p (k+1) (adj p (conjugate p u n) (inv n)).val (ambientDifference p u n).val := by
  let t := nearUnit p a all n.val n.property
  have hf := inverse_fixes_level (fun _ hz => near_on_level n.property hz) t.left
  have tail := (fixes_iff_difference p 1 t.backward).1 hf
  intro x hx
  rw [ambient_relative_exact]
  change (ambientDifference p u n).val.map (t.backward.map x) = _
  apply diff_eq_zero.1
  rw [← map_diff]
  exact product_level h tail x hx
end Group

section Orbit
variable (p : Nat) (u : Lift (G := G)) (L : Subgroup (InvisibleMap p G))

def Stable := ∀ n, L.mem n → L.mem (conjugate p u n)

theorem scale_image_stable (h : Stable p u L) :
    Stable p u (scaleImage p L) := by
  rintro y ⟨d,hd,rfl⟩
  exact ⟨conjugate p u d,h d hd,(conjugate_scale p p u d).symm⟩

def moveRestricted {P : InvisibleMap p G → Prop} (h : Stable p u L)
    (hP : ∀ n, P n → P (conjugate p u n)) :
    Restricted P L → Restricted P L :=
  Quotient.lift (fun x : {n // P n} => mk L (conjugate p u x.val) (hP _ x.property))
    (fun x y hxy => Quotient.sound (by
      change L.mem (diff (conjugate p u x.val) (conjugate p u y.val))
      rw [← conjugate_diff]
      exact h _ hxy))

def moveMiddle (h : Stable p u L) : Middle p L → Middle p L :=
  moveRestricted p u L h (by
    intro n hn
    change L.mem (multiple p (conjugate p u n))
    rw [← conjugate_scale]
    exact h _ hn)

def moveRight (h : Stable p u L) : Right p L → Right p L :=
  moveRestricted p u (scaleImage p L) (scale_image_stable p u L h)
    (by rintro y ⟨hy,x,rfl⟩; exact ⟨h _ hy,conjugate p u x,(conjugate_scale p p u x).symm⟩)

theorem connecting_natural (h : Stable p u L) (q : Middle p L) :
    connecting p L (moveMiddle p u L h q) = moveRight p u L h (connecting p L q) := by
  induction q using Quotient.inductionOn with
  | h x =>
    apply Quotient.sound
    change (scaleImage p L).mem (diff (multiple p (conjugate p u x.val))
      (conjugate p u (multiple p x.val)))
    rw [conjugate_scale,diff_refl]
    exact (scaleImage p L).zero

theorem orbit_kernel_iff (h : Stable p u L) (hi : Stable p (inverseLift u) L)
    (n : InvisibleMap p G) (hn : QuotTorsion p L n) :
    connecting p L (moveMiddle p u L h (mk L n hn)) = rightZero p L ↔
      connecting p L (mk L n hn) = rightZero p L := by
  change connecting p L (mk L (conjugate p u n) _) = rightZero p L ↔ _
  rw [connecting_zero_iff,connecting_zero_iff]
  constructor
  · rintro ⟨d,hd,he⟩
    refine ⟨conjugate p (inverseLift u) d,hi d hd,?_⟩
    rw [← conjugate_scale,he,← conjugate_scale,conjugate_unwind]
  · rintro ⟨d,hd,he⟩
    refine ⟨conjugate p u d,h d hd,?_⟩
    rw [← conjugate_scale,he,conjugate_scale]
end Orbit

section Transvection
variable (p q : Nat) [BigBase p] (e : Fin q → Nat)
local notation "hp" => BigBase.gt (p := p)
local instance : Carrier (PrimaryProduct p q e) := productCarrier p q e (Nat.zero_lt_of_lt hp)
local notation "O" => PrimaryProduct p q e

theorem ambient_cell_valid_iff (i j : Fin q) (c : Nat) :
    Valid (cellEntry p q e i j c) ↔ p^(e i+1-(e j+1)) ∣ c := by
  have main : p^(e i+1) ∣ (c % p^(e i+1))*p^(e j+1) ↔ p^(e i+1-(e j+1)) ∣ c := by
    rw [power_annihilation_iff p _ _ _ (Nat.zero_lt_of_lt hp)]
    exact Nat.dvd_mod_iff (Nat.pow_dvd_pow _ (Nat.sub_le ..))
  constructor
  · intro h
    exact main.1 (by simpa [cellEntry] using h i j)
  · intro h r s
    by_cases eq : r=i ∧ s=j
    · obtain ⟨rfl,rfl⟩ := eq
      simpa [cellEntry] using main.2 h
    · simp [cellEntry,eq]

def transvection (i j : Fin q) (ij : i ≠ j) (c : Nat)
    (ok : p^(e i+1-(e j+1)) ∣ c) : Lift (G := O) := by
  let X := elementary p q e i j c ((ambient_cell_valid_iff p q e i j c).2 ok)
  have sq := elementary_square_zero p q e i j ij c ((ambient_cell_valid_iff p q e i j c).2 ok)
  refine ⟨near X,diffEnd ident X,?_,?_⟩
  · intro x
    change diff (x ⋆ₐ X.map x) (X.map (x ⋆ₐ X.map x)) = x
    rw [X.mapAdd,sq,Carrier.rightZero,Carrier.comm x]
    simpa only [Carrier.rightZero,diff_zero] using diff_common_add x Carrier.z (X.map x)
  · intro x
    change diff x (X.map x) ⋆ₐ X.map (diff x (X.map x)) = x
    rw [map_diff,sq,diff_zero,diff_recovers]

theorem transvection_difference (i j : Fin q) (ij : i ≠ j) (c : Nat)
    (ok : p^(e i+1-(e j+1)) ∣ c) (N : InvisibleMap p O) (x : O) :
    let X := elementary p q e i j c ((ambient_cell_valid_iff p q e i j c).2 ok)
    (ambientDifference p (transvection p q e i j ij c ok) N).val.map x =
      diff ((ringBracket X N.val).map x) (X.map (N.val.map (X.map x))) := by
  dsimp only
  rw [ambientDifference,inv_diff_map]
  exact square_zero_correction _ _ _ rfl
    (elementary_square_zero p q e i j ij c _) x
end Transvection

#print axioms restriction_kernel
#print axioms ambient_center_iff
#print axioms terminal_ambient_difference
#print axioms ambient_residue_preserved
#print axioms connecting_natural
#print axioms orbit_kernel_iff
#print axioms ambient_cell_valid_iff
#print axioms transvection_difference
end SignalY.AmbientCentralInvariance

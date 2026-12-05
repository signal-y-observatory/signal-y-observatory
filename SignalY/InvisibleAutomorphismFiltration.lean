import SignalY.OrderLoweringFiltration

/-! §7.323.4: finite inversion, normality, and the additive leading residue. -/
namespace SignalY.InvisibleAutomorphismFiltration
open SignalY.AffineSections SignalY.NestedAffineFibers SignalY.PrivateTerminalDirections
open SignalY.PrimaryHeightFiltration SignalY.PrimarySocleObservation
open SignalY.InvisibleEndomorphisms SignalY.OrderLoweringFiltration SignalY.SocleAutomorphismLift
open scoped SignalY.AffineSections
variable {G : Type u} [Carrier G]

local instance : Std.Associative (Carrier.add : G → G → G) := ⟨Carrier.assoc⟩
local instance : Std.Commutative (Carrier.add : G → G → G) := ⟨Carrier.comm⟩

theorem diff_zero (a : G) : diff a Carrier.z = a := by
  simpa only [Carrier.rightZero] using diff_recovers a Carrier.z

theorem diff_eq_zero {a b : G} : diff a b = Carrier.z ↔ a = b := by
  constructor
  · intro h
    simpa only [h,Carrier.comm Carrier.z _,Carrier.rightZero] using (diff_recovers a b).symm
  · rintro rfl
    exact diff_refl a

theorem map_diff (f : Observation G G) (a b : G) :
    f.map (diff a b) = diff (f.map a) (f.map b) := by
  unfold diff
  rw [f.mapAdd,map_neg]

def zeroEnd : Observation G G := scalarEnd 0 ident
def minus (n : Observation G G) : Observation G G := diffEnd zeroEnd n
def near (n : Observation G G) : Observation G G := addEnd ident n

theorem zero_level (p k : Nat) : KillsLevel p k (zeroEnd : Observation G G) := fun _ _ => rfl

theorem minus_level {p k : Nat} {n : Observation G G} (hn : KillsLevel p k n) :
    KillsLevel p k (minus n) := diff_level (zero_level p k) hn

theorem diff_minus (x y : G) : diff x (diff Carrier.z y) = x ⋆ₐ y := by
  rw [diff_symm Carrier.z y,diff_zero]
  have hy := diff_recovers Carrier.z y
  have eq : ∼(∼y) = y := by
    calc
      ∼(∼y) = Carrier.z ⋆ₐ ∼(∼y) := by rw [Carrier.comm,Carrier.rightZero]
      _ = (y ⋆ₐ ∼y) ⋆ₐ ∼(∼y) := by rw [Carrier.rightInv]
      _ = y := by rw [Carrier.assoc,Carrier.rightInv,Carrier.rightZero]
  unfold diff
  rw [eq]

def geom (m : Observation G G) : Nat → Observation G G
  | 0 => zeroEnd
  | n+1 => addEnd ident (compEnd m (geom m n))

theorem geom_telescopes (m : Observation G G) (a : Nat) (x : G) :
    diff ((geom m a).map x) (m.map ((geom m a).map x)) =
      diff x ((endPow m a).map x) := by
  induction a with
  | zero => change diff Carrier.z (m.map Carrier.z) = diff x x; rw [m.mapZero,diff_refl,diff_refl]
  | succ a ih =>
    change diff (x ⋆ₐ m.map ((geom m a).map x))
      (m.map (x ⋆ₐ m.map ((geom m a).map x))) = diff x (m.map ((endPow m a).map x))
    rw [m.mapAdd,diff_add,← map_diff,ih,map_diff,diff_trans]

theorem geometric_inverse (p a : Nat) (all : ∀ x : G, Killed p a x)
    (n : Observation G G) (hn : KillsLevel p 1 n) :
    ∀ x, (near n).map ((geom (minus n) a).map x) = x := by
  intro x
  change (geom (minus n) a).map x ⋆ₐ n.map ((geom (minus n) a).map x) = x
  rw [← diff_minus]
  change diff ((geom (minus n) a).map x)
    ((minus n).map ((geom (minus n) a).map x)) = x
  rw [geom_telescopes, power_level (minus_level hn) a x (all x),diff_zero]

theorem near_on_level {p k : Nat} {n : Observation G G} (hn : KillsLevel p k n)
    {x : G} (hx : Killed p k x) : (near n).map x = x := by
  change x ⋆ₐ n.map x = x
  rw [hn x hx,Carrier.rightZero]

theorem fixes_iff_difference (p k : Nat) (t : Observation G G) :
    (∀ x, Killed p k x → t.map x = x) ↔ KillsLevel p k (diffEnd t ident) := by
  constructor
  · intro h x hx
    exact diff_eq_zero.2 (h x hx)
  · intro h x hx
    exact diff_eq_zero.1 (h x hx)

theorem near_recovers (t : Observation G G) (x : G) :
    (near (diffEnd t ident)).map x = t.map x := by
  change x ⋆ₐ diff (t.map x) x = t.map x
  rw [Carrier.comm,diff_recovers]

theorem geometric_two_sided (p a : Nat) (all : ∀ x : G, Killed p a x)
    (n : Observation G G) (hn : KillsLevel p 1 n) :
    (∀ x, (near n).map ((geom (minus n) a).map x) = x) ∧
    (∀ x, (geom (minus n) a).map ((near n).map x) = x) := by
  have hr := geometric_inverse p a all n hn
  have inj := (injective_iff_socle_restriction p (fun x => ⟨a,all x⟩) (near n)).2
    (fun {x y} eq => Subtype.ext ((near_on_level hn x.property).symm.trans (eq.trans (near_on_level hn y.property))))
  exact ⟨hr, fun x => inj (hr ((near n).map x))⟩

theorem near_product (n m : Observation G G) (x : G) :
    (near n).map ((near m).map x) =
      (near (addEnd (addEnd n m) (compEnd n m))).map x := by
  change (x ⋆ₐ m.map x) ⋆ₐ n.map (x ⋆ₐ m.map x) =
    x ⋆ₐ ((n.map x ⋆ₐ m.map x) ⋆ₐ n.map (m.map x))
  rw [n.mapAdd]
  ac_rfl

theorem map_preserves_killed (p k : Nat) (f : Observation G G) {x : G}
    (hx : Killed p k x) : Killed p k (f.map x) := by
  unfold Killed at *
  rw [← map_steps,hx,f.mapZero]

theorem level_ideal {p k : Nat} {n : Observation G G} (hn : KillsLevel p k n)
    (a : Observation G G) :
    KillsLevel p k (compEnd a n) ∧ KillsLevel p k (compEnd n a) := by
  exact ⟨fun x hx => (congrArg a.map (hn x hx)).trans a.mapZero,
    fun x hx => hn _ (map_preserves_killed p k a hx)⟩

theorem near_conjugate {p k : Nat} {n : Observation G G} (hn : KillsLevel p k n)
    (a b : Observation G G) (inv : ∀ x, a.map (b.map x) = x) :
    ∃ m, KillsLevel p k m ∧ ∀ x, a.map ((near n).map (b.map x)) = (near m).map x := by
  refine ⟨compEnd a (compEnd n b), (level_ideal ((level_ideal hn b).2) a).1,fun x => ?_⟩
  change a.map (b.map x ⋆ₐ n.map (b.map x)) = x ⋆ₐ a.map (n.map (b.map x))
  rw [a.mapAdd,inv]

theorem inverse_fixes_level {p k : Nat} {t s : Observation G G}
    (fixes : ∀ x, Killed p k x → t.map x = x) (inv : ∀ x, s.map (t.map x) = x) :
    ∀ x, Killed p k x → s.map x = x :=
  fun x hx => (congrArg s.map (fixes x hx)).symm.trans (inv x)

def SameResidue (p k : Nat) (f g : Observation G G) :=
  ∀ x, Killed p k x → f.map x = g.map x

theorem same_residue_iff (p k : Nat) (f g : Observation G G) :
    SameResidue p k f g ↔ KillsLevel p k (diffEnd f g) := by
  exact ⟨fun h x hx => diff_eq_zero.2 (h x hx), fun h x hx => diff_eq_zero.1 (h x hx)⟩

theorem near_residue_iff (p k : Nat) (n m : Observation G G) :
    SameResidue p k (near n) (near m) ↔ SameResidue p k n m := by
  constructor
  · intro h x hx
    have eq : x ⋆ₐ n.map x = x ⋆ₐ m.map x := h x hx
    have eq' := congrArg (fun z => ∼x ⋆ₐ z) eq
    simpa only [← Carrier.assoc,Carrier.comm (∼x) x,Carrier.rightInv,
      Carrier.comm Carrier.z _,Carrier.rightZero] using eq'
  · exact fun h x hx => congrArg (fun z => x ⋆ₐ z) (h x hx)

theorem same_residue_iff_relative_fixes (p k : Nat) (f g gi : Observation G G)
    (left : ∀ x, gi.map (g.map x) = x) (right : ∀ x, g.map (gi.map x) = x) :
    SameResidue p k f g ↔ (∀ x, Killed p k x → f.map (gi.map x) = x) := by
  constructor
  · intro h x hx
    exact (h _ (map_preserves_killed p k gi hx)).trans (right x)
  · intro h x hx
    have eq := h (g.map x) (map_preserves_killed p k g hx)
    rwa [left x] at eq

theorem product_residue_additive {p k : Nat} (hk : 1 ≤ k)
    {n m : Observation G G} (hn : KillsLevel p k n) (hm : KillsLevel p k m) :
    ∀ x, Killed p (k+1) x →
      (near n).map ((near m).map x) = (near (addEnd n m)).map x := by
  intro x hx
  rw [near_product]
  change x ⋆ₐ ((n.map x ⋆ₐ m.map x) ⋆ₐ (compEnd n m).map x) = x ⋆ₐ (n.map x ⋆ₐ m.map x)
  rw [descending (show k+1 ≤ k+k by omega) (product_level hn hm) x hx,Carrier.rightZero]

#print axioms geometric_two_sided
#print axioms near_conjugate
#print axioms near_residue_iff
#print axioms same_residue_iff_relative_fixes
#print axioms product_residue_additive
end SignalY.InvisibleAutomorphismFiltration

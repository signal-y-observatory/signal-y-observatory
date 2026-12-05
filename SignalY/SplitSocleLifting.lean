import SignalY.InvisibleAutomorphismFiltration

/-! §7.323.5: correction equations for a chosen family of socle lifts.
The existence of an individual lift does not assert a multiplicative section. -/
namespace SignalY.SplitSocleLifting
open SignalY.AffineSections SignalY.NestedAffineFibers SignalY.PrimarySocleObservation
open SignalY.InvisibleEndomorphisms SignalY.OrderLoweringFiltration
open SignalY.InvisibleAutomorphismFiltration
open scoped SignalY.AffineSections

variable {G : Type u} [Carrier G]

structure Lift where
  forward : Observation G G
  backward : Observation G G
  left : ∀ x, backward.map (forward.map x) = x
  right : ∀ x, forward.map (backward.map x) = x

def defect (f g h : Lift (G := G)) : Observation G G :=
  diffEnd (compEnd f.forward (compEnd g.forward h.backward)) ident

theorem defect_replays (f g h : Lift (G := G)) (x : G) :
    (near (defect f g h)).map (h.forward.map x) = f.forward.map (g.forward.map x) := by
  rw [defect,near_recovers]
  change f.forward.map (g.forward.map (h.backward.map (h.forward.map x))) = _
  rw [h.left]

def PairFits (p k : Nat) (f g h : Observation G G) :=
  SameResidue p k (compEnd f g) h

theorem pair_fits_iff_defect (p k : Nat) (f g h : Lift (G := G)) :
    PairFits p k f.forward g.forward h.forward ↔ KillsLevel p k (defect f g h) :=
  (same_residue_iff_relative_fixes p k _ _ h.backward h.left h.right).trans
    (fixes_iff_difference p k (compEnd f.forward (compEnd g.forward h.backward)))

def transport (f : Lift (G := G)) (v : Observation G G) :=
  compEnd f.forward (compEnd v f.backward)

theorem transport_level {p k : Nat} (f : Lift (G := G)) {v : Observation G G}
    (h : KillsLevel p k v) : KillsLevel p k (transport f v) :=
  (level_ideal ((level_ideal h f.backward).2) f.forward).1

theorem transport_replay (f : Lift (G := G)) (v : Observation G G) (x : G) :
    f.forward.map ((near v).map x) = (near (transport f v)).map (f.forward.map x) := by
  change f.forward.map (x ⋆ₐ v.map x) =
    f.forward.map x ⋆ₐ f.forward.map (v.map (f.backward.map (f.forward.map x)))
  rw [f.left,f.forward.mapAdd]

def corrected (f : Lift (G := G)) (u : Observation G G) :=
  compEnd (near u) f.forward

def rhs (f g h : Lift (G := G)) (u v : Observation G G) :=
  addEnd (addEnd u (transport f v)) (defect f g h)

theorem corrected_product_exact (f g h : Lift (G := G)) (u v : Observation G G) (x : G) :
    (corrected f u).map ((corrected g v).map x) =
      (near u).map ((near (transport f v)).map ((near (defect f g h)).map (h.forward.map x))) := by
  change (near u).map (f.forward.map ((near v).map (g.forward.map x))) = _
  rw [transport_replay, defect_replays]

theorem corrected_keeps_original {p k : Nat} (f : Lift (G := G)) {u : Observation G G}
    (hu : KillsLevel p k u) : SameResidue p k (corrected f u) f.forward :=
  fun _x hx => near_on_level hu (map_preserves_killed p k f.forward hx)

def correctedLift (p a : Nat) (all : ∀ x : G, Killed p a x)
    (f : Lift (G := G)) (u : Observation G G) (hu : KillsLevel p 1 u) : Lift (G := G) := by
  let inverse := geom (minus u) a
  let inv := geometric_two_sided p a all u hu
  refine ⟨corrected f u, compEnd f.backward inverse, ?_, ?_⟩
  · intro x
    change f.backward.map (inverse.map ((near u).map (f.forward.map x))) = x
    rw [inv.2,f.left]
  · intro x
    change (near u).map (f.forward.map (f.backward.map (inverse.map x))) = x
    rw [f.right,inv.1]

theorem corrected_product_residue {p k : Nat} (hk : 1 ≤ k) (f g h : Lift (G := G))
    {u v : Observation G G} (hu : KillsLevel p k u) (hv : KillsLevel p k v)
    (hd : KillsLevel p k (defect f g h)) (x : G) (hx : Killed p (k+1) x) :
    (corrected f u).map ((corrected g v).map x) =
      (near (rhs f g h u v)).map (h.forward.map x) := by
  rw [corrected_product_exact]
  let z := h.forward.map x
  let d := near (defect f g h)
  have hz : Killed p (k+1) z := map_preserves_killed p _ h.forward hx
  rw [product_residue_additive hk hu (transport_level f hv) (d.map z)
    (map_preserves_killed p _ d hz)]
  exact product_residue_additive hk (add_level hu (transport_level f hv)) hd z hz

theorem correction_iff_linear {p k : Nat} (hk : 1 ≤ k) (f g h : Lift (G := G))
    {u v w : Observation G G} (hu : KillsLevel p k u) (hv : KillsLevel p k v)
    (hd : KillsLevel p k (defect f g h)) :
    PairFits p (k+1) (corrected f u) (corrected g v) (corrected h w) ↔
      KillsLevel p (k+1) (diffEnd (rhs f g h u v) w) := by
  rw [← same_residue_iff,← near_residue_iff]
  constructor
  · intro fit z hz
    let x := h.backward.map z
    have hx := map_preserves_killed p (k+1) h.backward hz
    have he := fit x hx
    change (corrected f u).map ((corrected g v).map x) = (near w).map (h.forward.map x) at he
    rw [corrected_product_residue hk f g h hu hv hd x hx] at he
    exact (h.right z) ▸ he
  · intro fit x hx
    change (corrected f u).map ((corrected g v).map x) = (near w).map (h.forward.map x)
    rw [corrected_product_residue hk f g h hu hv hd x hx]
    exact fit _ (map_preserves_killed p _ h.forward hx)

theorem global_iff_cutoff {I : Type v} (p a : Nat) (all : ∀ x : G, Killed p a x)
    (mul : I → I → I) (s : I → Lift (G := G)) :
    (∀ g h x, (s g).forward.map ((s h).forward.map x) = (s (mul g h)).forward.map x) ↔
    (∀ g h, KillsLevel p a (defect (s g) (s h) (s (mul g h)))) := by
  constructor
  · intro h g l
    exact (pair_fits_iff_defect p a _ _ _).1 (fun x _ => h g l x)
  · intro h g l x
    exact (pair_fits_iff_defect p a _ _ _).2 (h g l) x (all x)

theorem global_normalizes_unit {I : Type v} (mul : I → I → I)
    (s : I → Lift (G := G)) (e : I) (ee : mul e e = e)
    (law : ∀ g h x, (s g).forward.map ((s h).forward.map x) = (s (mul g h)).forward.map x) :
    ∀ x, (s e).forward.map x = x := by
  intro x
  have h := law e e x
  rw [ee] at h
  simpa only [(s e).left] using congrArg (s e).backward.map h

theorem compatible_family_iff_all_levels {I : Type v} (p a : Nat)
    (all : ∀ x : G, Killed p a x) (mul : I → I → I) (s : I → Lift (G := G)) :
    (∀ g h x, (s g).forward.map ((s h).forward.map x) = (s (mul g h)).forward.map x) ↔
    ∀ k ≤ a, ∀ g h, KillsLevel p k (defect (s g) (s h) (s (mul g h))) := by
  rw [global_iff_cutoff p a all mul s]
  exact ⟨fun h _ hk g l => descending hk (h g l), fun h => h a (Nat.le_refl a)⟩

#print axioms pair_fits_iff_defect
#print axioms corrected_product_exact
#print axioms correctedLift
#print axioms correction_iff_linear
#print axioms global_iff_cutoff
#print axioms compatible_family_iff_all_levels
#print axioms global_normalizes_unit
end SignalY.SplitSocleLifting

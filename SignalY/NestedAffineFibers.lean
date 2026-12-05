import SignalY.AffineSections

/-! §7.321.3. Exact coset refinement and common witnesses for a projection path. -/
namespace SignalY.NestedAffineFibers
open SignalY.AffineSections
open scoped SignalY.AffineSections

variable {G : Type u} [Carrier G]

local instance : Std.Associative (Carrier.add : G → G → G) := ⟨Carrier.assoc⟩
local instance : Std.Commutative (Carrier.add : G → G → G) := ⟨Carrier.comm⟩

structure Subgroup (G : Type u) [Carrier G] where
  mem : G → Prop
  zero : mem Carrier.z
  add : ∀ {x y}, mem x → mem y → mem (x ⋆ₐ y)
  neg : ∀ {x}, mem x → mem (∼x)

def diff (b a : G) := b ⋆ₐ ∼a

theorem diff_recovers (b a : G) : diff b a ⋆ₐ a = b := by
  unfold diff
  rw [Carrier.assoc, Carrier.comm (∼a) a, Carrier.rightInv, Carrier.rightZero]

theorem diff_refl (a : G) : diff a a = Carrier.z := Carrier.rightInv a

theorem diff_trans (c b a : G) : diff c b ⋆ₐ diff b a = diff c a := by
  unfold diff
  calc
    _ = (c ⋆ₐ ∼a) ⋆ₐ (b ⋆ₐ ∼b) := by ac_rfl
    _ = _ := by rw [Carrier.rightInv, Carrier.rightZero]

theorem diff_symm (a b : G) : diff a b = ∼(diff b a) := by
  have h : diff a b ⋆ₐ diff b a = Carrier.z := by rw [diff_trans, diff_refl]
  calc
    diff a b = (diff a b ⋆ₐ diff b a) ⋆ₐ ∼(diff b a) := by
      rw [Carrier.assoc, Carrier.rightInv, Carrier.rightZero]
    _ = ∼(diff b a) := by rw [h, Carrier.comm, Carrier.rightZero]

def Fiber (K : Subgroup G) (a : G) (b : G) : Prop := K.mem (diff b a)

theorem anchor_mem (K : Subgroup G) (a : G) : Fiber K a a := by
  rw [Fiber, diff_refl]; exact K.zero

theorem refine_iff (H K : Subgroup G) (nested : ∀ {x}, H.mem x → K.mem x)
    (a b : G) : (∀ x, Fiber H b x → Fiber K a x) ↔ K.mem (diff b a) := by
  constructor
  · intro incl
    exact incl b (anchor_mem H b)
  · intro h x hx
    change K.mem (diff x a)
    exact diff_trans x b a ▸ K.add (nested hx) h

theorem common_iff (H K : Subgroup G) (nested : ∀ {x}, H.mem x → K.mem x)
    (a b : G) : (∃ x, Fiber H b x ∧ Fiber K a x) ↔ K.mem (diff b a) := by
  constructor
  · rintro ⟨x, hx, hy⟩
    have hxb : K.mem (diff b x) := by rw [diff_symm b x]; exact K.neg (nested hx)
    exact diff_trans b x a ▸ K.add hxb hy
  · intro h
    exact ⟨b, anchor_mem H b, h⟩

def cosetSetoid (K : Subgroup G) : Setoid G where
  r a b := K.mem (diff a b)
  iseqv := ⟨fun a => diff_refl a ▸ K.zero,
    fun {a b} h => by change K.mem (diff b a); rw [diff_symm b a]; exact K.neg h,
    fun {a b c} h₁ h₂ => diff_trans a b c ▸ K.add h₁ h₂⟩

def residue (K : Subgroup G) (r : G) : Quotient (cosetSetoid K) :=
  Quotient.mk (cosetSetoid K) r

theorem residue_zero_iff (K : Subgroup G) (r : G) :
    residue K r = residue K Carrier.z ↔ K.mem r := by
  have hz : ∼(Carrier.z : G) = Carrier.z := by
    simpa only [Carrier.comm Carrier.z _, Carrier.rightZero] using
      (Carrier.rightInv (Carrier.z : G))
  have hd : diff r Carrier.z = r := by unfold diff; rw [hz, Carrier.rightZero]
  constructor
  · intro h
    have hr : K.mem (diff r Carrier.z) := Quotient.exact h
    exact hd ▸ hr
  · intro h
    apply Quotient.sound
    change K.mem (diff r Carrier.z)
    rwa [hd]

theorem rejection_iff (H K : Subgroup G) (nested : ∀ {x}, H.mem x → K.mem x)
    (a b : G) : (¬ ∃ x, Fiber H b x ∧ Fiber K a x) ↔
      residue K (diff b a) ≠ residue K Carrier.z :=
  not_congr ((common_iff H K nested a b).trans (residue_zero_iff K _).symm)

/-- Each pair is an exact preimage condition on the same originating witness. -/
def Pullback {C : Type a} {D : Type v} (p : C → D) (b : D) : C → Prop := fun x => p x = b

def PathLift (K : Subgroup G) (a : G) (path : List (G → Prop)) (x : G) : Prop :=
  Fiber K a x ∧ ∀ P, P ∈ path → P x

theorem path_append (K : Subgroup G) (a x : G) (p q : List (G → Prop)) :
    PathLift K a (p ++ q) x ↔ PathLift K a p x ∧ PathLift K a q x := by
  simp only [PathLift, List.mem_append]
  constructor
  · intro ⟨h, hs⟩
    exact ⟨⟨h, fun P hp => hs P (Or.inl hp)⟩, ⟨h, fun P hq => hs P (Or.inr hq)⟩⟩
  · intro ⟨⟨h, hp⟩, ⟨_, hq⟩⟩
    exact ⟨h, fun P hm => hm.elim (hp P) (hq P)⟩

theorem refine_path (H K : Subgroup G)
    (a b : G) (p q : List (G → Prop)) (x : G) :
    PathLift H b (p ++ q) x ∧ Fiber K a x ↔
      PathLift H b q x ∧ PathLift K a p x := by
  rw [path_append]
  constructor
  · intro ⟨⟨hp, hq⟩, hk⟩
    exact ⟨hq, hk, hp.2⟩
  · intro ⟨hq, hk⟩
    exact ⟨⟨⟨hq.1, hk.2⟩, hq⟩, hk.1⟩

/-- When the residue vanishes, retaining the coarse fiber is redundant, not optional
 as a compatibility check. The same fine witness must still meet the entire path. -/
theorem compatible_path (H K : Subgroup G) (nested : ∀ {x}, H.mem x → K.mem x)
    (a b : G) (h : K.mem (diff b a)) (p q : List (G → Prop)) (x : G) :
    PathLift H b (p ++ q) x ↔ PathLift H b q x ∧ PathLift K a p x := by
  have incl := (refine_iff H K nested a b).2 h
  exact (Iff.intro (fun hx => ⟨hx, incl x hx.1⟩) And.left).trans
    (refine_path H K a b p q x)

/-- Pulling back along two projections preserves the lower condition on the same witness. -/
theorem pullback_comp {C : Type a} {D : Type v} {E : Type w}
    (p : C → D) (q : D → E) (c : E) (x : C) :
    Pullback (q ∘ p) c x ↔ Pullback q c (p x) := Iff.rfl

/-- Separate lifts of exact observations cannot substitute for one path witness. -/
theorem independent_lifts_fail (K : Subgroup G) (a b c : G)
    (hb : Fiber K a b) (hc : Fiber K a c) (hne : b ≠ c) :
    (∃ x, PathLift K a [Pullback id b] x) ∧
    (∃ x, PathLift K a [Pullback id c] x) ∧
    (¬ ∃ x, PathLift K a [Pullback id b, Pullback id c] x) := by
  have single (d : G) (hd : Fiber K a d) : PathLift K a [Pullback id d] d := by
    refine ⟨hd, ?_⟩
    intro P hm
    have e : P = Pullback id d := List.mem_singleton.mp hm
    subst P
    rfl
  refine ⟨⟨b, single b hb⟩, ⟨c, single c hc⟩, ?_⟩
  rintro ⟨x, _, h⟩
  have xb : x = b := h (Pullback id b) (by simp)
  have xc : x = c := h (Pullback id c) (by simp)
  exact hne (xb.symm.trans xc)

#print axioms refine_iff
#print axioms common_iff
#print axioms rejection_iff
#print axioms compatible_path

end SignalY.NestedAffineFibers

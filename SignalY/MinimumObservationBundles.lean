import SignalY.AffineSections

/-! §7.321.4: exact kernel retention and private removal witnesses. -/
namespace SignalY.MinimumObservationBundles

variable {I : Type u} {G : Type v}

/-- `zeroAt i x` is true exactly when channel `i` cannot see displacement `x`. -/
def Kernel (zeroAt : I → G → Prop) (kept : I → Prop) (x : G) :=
  ∀ i, kept i → zeroAt i x

def Included (small large : I → Prop) :=
  ∀ i, small i → large i

def Retains (zeroAt : I → G → Prop) (all kept : I → Prop) :=
  ∀ x, Kernel zeroAt kept x ↔ Kernel zeroAt all x

def Drop (kept : I → Prop) (i : I) : I → Prop := fun j => kept j ∧ j ≠ i

def Private (zeroAt : I → G → Prop) (kept : I → Prop) (i : I) :=
  ∃ x, Kernel zeroAt (Drop kept i) x ∧ ¬ zeroAt i x

def Minimal (zeroAt : I → G → Prop) (all kept : I → Prop) :=
  Included kept all ∧ Retains zeroAt all kept ∧
    ∀ small, Included small kept → Retains zeroAt all small → Included kept small

theorem kernel_antitone {small large : I → Prop} {zeroAt : I → G → Prop}
    (h : Included small large) {x : G} (hx : Kernel zeroAt large x) :
    Kernel zeroAt small x :=
  fun i hi => hx i (h i hi)

theorem empty_kernel (zeroAt : I → G → Prop) (x : G) :
    Kernel zeroAt (fun _ => False) x := fun _ h => h.elim

theorem retention_equiv_observations {zeroAt : I → G → Prop}
    {all kept : I → Prop} (h : Retains zeroAt all kept) (x : G) :
    (∀ i, kept i → zeroAt i x) ↔ (∀ i, all i → zeroAt i x) := h x

theorem private_iff_drop_changes_kernel (zeroAt : I → G → Prop) (kept : I → Prop)
    {i : I} (hi : kept i) : Private zeroAt kept i ↔
      ∃ x, Kernel zeroAt (Drop kept i) x ∧ ¬ Kernel zeroAt kept x := by
  classical
  constructor
  · rintro ⟨x, hx, hn⟩
    exact ⟨x, hx, fun hk => hn (hk i hi)⟩
  · rintro ⟨x, hx, hk⟩
    refine ⟨x, hx, fun hz => hk (fun j hj => ?_)⟩
    by_cases e : j = i
    · subst j
      exact hz
    · exact hx j ⟨hj, e⟩

theorem minimal_iff_private {zeroAt : I → G → Prop} {all kept : I → Prop}
    (hsub : Included kept all) (hret : Retains zeroAt all kept) :
    Minimal zeroAt all kept ↔ ∀ i, kept i → Private zeroAt kept i := by
  classical
  constructor
  · intro hmin i hi
    apply (private_iff_drop_changes_kernel zeroAt kept hi).2
    apply Classical.byContradiction; intro hn
    have ret : Retains zeroAt all (Drop kept i) := by
      intro x
      constructor
      · intro hx
        apply (hret x).1
        apply Classical.byContradiction; intro hk
        exact hn ⟨x, hx, hk⟩
      · exact fun hx => kernel_antitone (fun j hj => hsub j hj.1) hx
    exact (hmin.2.2 _ (fun _ hj => hj.1) ret i hi).2 rfl
  · intro cert
    refine ⟨hsub, hret, fun small hsmall hsame i hi => ?_⟩
    apply Classical.byContradiction; intro hn
    obtain ⟨x, hx, hdetect⟩ := cert i hi
    have hdrop : Included small (Drop kept i) := by
      intro j hj
      exact ⟨hsmall j hj, fun e => hn (e ▸ hj)⟩
    have ha := (hsame x).1 (kernel_antitone hdrop hx)
    exact hdetect (ha i (hsub i hi))

/-- For homomorphic observations, retention of the kernel is exactly retention of
 all source equivalences, not a claim that the full images can be reconstructed. -/
theorem retains_iff_equal_source_pairs {G : Type v} {D : I → Type w}
    [SignalY.AffineSections.Carrier G] [∀ i, SignalY.AffineSections.Carrier (D i)]
    (f : ∀ i, SignalY.AffineSections.Observation G (D i)) (all kept : I → Prop) :
    Retains (fun i x => (f i).map x = SignalY.AffineSections.Carrier.z) all kept ↔
    ∀ a b, (∀ i, kept i → (f i).map a = (f i).map b) ↔
      (∀ i, all i → (f i).map a = (f i).map b) := by
  open SignalY.AffineSections in
  open scoped SignalY.AffineSections in
  have eq_iff_zero (i : I) (a b : G) :
      (f i).map a = (f i).map b ↔ (f i).map (a ⋆ₐ ∼b) = Carrier.z := by
    rw [(f i).mapAdd, map_neg]
    constructor
    · intro h
      rw [h, Carrier.rightInv]
    · intro h
      have hh := congrArg (fun x => x ⋆ₐ (f i).map b) h
      rwa [Carrier.assoc, Carrier.comm (∼((f i).map b)) ((f i).map b),
        Carrier.rightInv, Carrier.rightZero, Carrier.comm Carrier.z, Carrier.rightZero] at hh
  constructor
  · intro h a b
    have hk (p : I → Prop) :
        (∀ i, p i → (f i).map a = (f i).map b) ↔
        Kernel (fun i x => (f i).map x = SignalY.AffineSections.Carrier.z) p _ :=
      ⟨fun ha i hi => (eq_iff_zero i a b).mp (ha i hi),
        fun ha i hi => (eq_iff_zero i a b).mpr (ha i hi)⟩
    exact (hk kept).trans ((h _).trans (hk all).symm)
  · intro h x
    constructor
    · intro hx i hi
      exact ((h x _).1 (fun j hj => (hx j hj).trans (f j).mapZero.symm) i hi).trans (f i).mapZero
    · intro hx i hi
      exact ((h x _).2 (fun j hj => (hx j hj).trans (f j).mapZero.symm) i hi).trans (f i).mapZero

inductive Channel where
  | both | left | right
  deriving DecidableEq

def blind : Channel → Bool × Bool → Prop
  | .both, (x, y) => x = false ∧ y = false
  | .left, (x, _) => x = false
  | .right, (_, y) => y = false

def combined : List Channel := [.both]
def split : List Channel := [.left, .right]
def cost : Channel → Nat
  | .both => 5
  | _ => 1

theorem two_minimal_bundles :
    Minimal blind (fun _ => True) (· ∈ combined) ∧
    Minimal blind (fun _ => True) (· ∈ split) := by
  have retain (J : List Channel)
      (h : ∀ x, Kernel blind (· ∈ J) x → blind .both x) :
      Retains blind (fun _ => True) (· ∈ J) := by
    rintro ⟨x,y⟩
    constructor
    · intro hk i _
      have hxy := h (x,y) hk
      cases i
      · exact hxy
      · exact hxy.1
      · exact hxy.2
    · intro hk i _
      exact hk i trivial
  have h1 := retain combined (fun x h => h .both (by simp [combined]))
  have h2 := retain split (fun x h => ⟨h .left (by simp [split]), h .right (by simp [split])⟩)
  constructor
  · apply (minimal_iff_private (fun _ _ => trivial) h1).2
    intro i hi
    cases i
    · refine ⟨(true,false), ?_, by simp [blind]⟩
      intro j hj
      cases j <;> simp_all [Drop, combined]
    · simp [combined] at hi
    · simp [combined] at hi
  · apply (minimal_iff_private (fun _ _ => trivial) h2).2
    intro i hi
    cases i
    · simp [split] at hi
    · refine ⟨(true,false), ?_, by simp [blind]⟩
      intro j hj
      cases j <;> simp_all [Drop, split, blind]
    · refine ⟨(false,true), ?_, by simp [blind]⟩
      intro j hj
      cases j <;> simp_all [Drop, split, blind]

theorem minimal_does_not_optimize :
    combined.length < split.length ∧ (split.map cost).sum < (combined.map cost).sum := by
  decide

#print axioms kernel_antitone
#print axioms minimal_iff_private
#print axioms retains_iff_equal_source_pairs

end SignalY.MinimumObservationBundles

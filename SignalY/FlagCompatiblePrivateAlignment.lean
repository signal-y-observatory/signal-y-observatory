import SignalY.PrimaryHeightFiltration
import SignalY.PrivateTerminalDirections

/-! §7.322.5: exact compatibility of private summands with the height flag. -/
namespace SignalY.FlagCompatiblePrivateAlignment
open SignalY.AffineSections SignalY.NestedAffineFibers
open SignalY.PrimarySocleObservation SignalY.PrimaryHeightFiltration
open SignalY.PrivateTerminalDirections
open scoped SignalY.AffineSections
variable {G : Type u} [Carrier G] {m : Nat}

theorem steps_additive (p h : Nat) (a b : G) :
    steps p h (a ⋆ₐ b) = steps p h a ⋆ₐ steps p h b := by
  induction h generalizing a b with
  | zero => rfl
  | succ h ih => simp only [steps,multiple_add,ih]

theorem steps_zero (p h : Nat) : steps p h (Carrier.z : G) = Carrier.z := by
  induction h with
  | zero => rfl
  | succ h ih => simp only [steps,multiple_zero,ih]

theorem zero_has_height (p h : Nat) : Height p h (Carrier.z : G) :=
  ⟨multiple_zero p,Carrier.z,steps_zero p h⟩

theorem height_add (p h : Nat) {a b : G} (ha : Height p h a) (hb : Height p h b) :
    Height p h (a ⋆ₐ b) := by
  obtain ⟨sa,x,hx⟩ := ha
  obtain ⟨sb,y,hy⟩ := hb
  refine ⟨?_,x ⋆ₐ y,by rw [steps_additive,hx,hy]⟩
  change multiple p (a ⋆ₐ b) = Carrier.z
  rw [multiple_add,show multiple p a = Carrier.z from sa,
    show multiple p b = Carrier.z from sb,Carrier.rightZero]

theorem bundle_height (p h : Nat) (w : Fin m → G) (xs : List (Fin m))
    (hw : ∀ i ∈ xs, Height p h (w i)) : Height p h (addBundle w xs) := by
  induction xs with
  | nil => exact zero_has_height p h
  | cons i is ih =>
    exact height_add p h (hw i (by simp)) (ih (fun j hj => hw j (by simp [hj])))

def Parts (p : Nat) (H : Fin m → Subgroup G) :=
    (i : Fin m) → {x : G // Terminal p H i x}

def assembled {p : Nat} {H : Fin m → Subgroup G} (w : Parts p H) : G :=
    addBundle (fun i => (w i).val) (List.finRange m)

def LevelEquality (p : Nat) (H : Fin m → Subgroup G) (h : Nat) : Prop :=
    ∀ x : G,
      ((∃ w : Parts p H, assembled w = x) ∧ Height p h x) ↔
        ∃ w : Parts p H, assembled w = x ∧ ∀ i, Height p h (w i).val

def ReflectsParts (p : Nat) (H : Fin m → Subgroup G) (h : Nat) :=
    ∀ w : Parts p H, Height p h (assembled w) → ∀ i, Height p h (w i).val

/-- The direct-sum decomposition makes the all-level set equality an
exact pointwise test on the retained tuple, with no alternative tuple. -/
theorem level_equality_iff_reflects (p : Nat) (H : Fin m → Subgroup G)
    (faith : Faithful H) (h : Nat) : LevelEquality p H h ↔ ReflectsParts p H h := by
  constructor
  · intro eq w hw
    obtain ⟨v,he,hv⟩ := (eq (assembled w)).1 ⟨⟨w,rfl⟩,hw⟩
    have vv : v = w := private_space_sum_injective H faith p he
    exact vv ▸ hv
  · intro refl x
    constructor
    · rintro ⟨⟨w,rfl⟩,hx⟩
      exact ⟨w,rfl,refl w hx⟩
    · rintro ⟨w,rfl,hi⟩
      exact ⟨⟨w,rfl⟩,bundle_height p h _ _ (fun i _ => hi i)⟩

/-- An explicit obstruction: the sum has a depth no choice of components
can match. Nothing is repaired by selecting a new independent representative. -/
theorem discrepancy_no_replacement (p : Nat) (H : Fin m → Subgroup G)
    (faith : Faithful H) (h : Nat) (w : Parts p H) (i : Fin m)
    (deep : Height p h (assembled w)) (shallow : ¬ Height p h (w i).val) :
    Height p h (assembled w) ∧
      ¬ ∃ v : Parts p H, assembled v = assembled w ∧ ∀ j, Height p h (v j).val := by
  refine ⟨deep,?_⟩
  rintro ⟨v,he,hv⟩
  have vv : v = w := private_space_sum_injective H faith p he
  exact shallow (vv ▸ hv i)

theorem failed_level_exhibits_discrepancy (p : Nat) (H : Fin m → Subgroup G)
    (faith : Faithful H) (h : Nat) (fail : ¬ LevelEquality p H h) :
    ∃ (w : Parts p H) (i : Fin m), Height p h (assembled w) ∧
      ¬ Height p h (w i).val := by
  classical
  apply Classical.byContradiction
  intro hn
  apply fail
  apply (level_equality_iff_reflects p H faith h).2
  intro w hw i
  exact Classical.byContradiction (fun hi => hn ⟨w,i,hw,hi⟩)

/-- Coordinate data for independently adapted local bases. Each coefficient
object represents a unique vector, and allowed coefficients are exactly those
supported on the basis vectors at the specified depth. -/
structure LocalBasis (p : Nat) (H : Fin m → Subgroup G) (i : Fin m) where
  Coeff : Type u
  eval : Coeff → {x : G // Terminal p H i x}
  encode : {x : G // Terminal p H i x} → Coeff
  exactEval : ∀ x, eval (encode x) = x
  exactEncode : ∀ a, encode (eval a) = a
  allowed : Nat → Coeff → Prop
  localHeight : ∀ h a, allowed h a ↔ Height p h (eval a).val

def evaluate {p : Nat} {H : Fin m → Subgroup G}
    (b : ∀ i, LocalBasis p H i) (c : ∀ i, (b i).Coeff) : G :=
    assembled (fun i => (b i).eval (c i))

theorem combined_basis_is_exact {p : Nat} {H : Fin m → Subgroup G} (faith : Faithful H)
    (b : ∀ i, LocalBasis p H i) :
    Function.Injective (evaluate b) ∧
    ∀ w : Parts p H, ∃ c, evaluate b c = assembled w := by
  constructor
  · intro a c he
    have hw : (fun i => (b i).eval (a i)) = (fun i => (b i).eval (c i)) :=
      private_space_sum_injective H faith p he
    funext i
    have h := congrArg (b i).encode (congrFun hw i)
    rwa [(b i).exactEncode,(b i).exactEncode] at h
  · intro w
    refine ⟨fun i => (b i).encode (w i),?_⟩
    exact congrArg assembled (funext (fun i => (b i).exactEval (w i)))

/-- The union of locally adapted bases is globally adapted at every level
exactly when the manuscript's level equalities hold. -/
theorem combined_basis_adapted_iff {p : Nat} {H : Fin m → Subgroup G} (faith : Faithful H)
    (b : ∀ i, LocalBasis p H i) :
    (∀ h, LevelEquality p H h) ↔
    ∀ h c, Height p h (evaluate b c) ↔ ∀ i, (b i).allowed h (c i) := by
  constructor
  · intro all h c
    constructor
    · intro ht i
      exact ((b i).localHeight h (c i)).2
        ((level_equality_iff_reflects p H faith h).1 (all h) _ ht i)
    · intro hc
      exact bundle_height p h _ _ (fun i _ => ((b i).localHeight h (c i)).1 (hc i))
  · intro adapted h
    apply (level_equality_iff_reflects p H faith h).2
    intro w hw i
    let c := fun j => (b j).encode (w j)
    have he : evaluate b c = assembled w :=
      congrArg assembled (funext (fun j => (b j).exactEval (w j)))
    have ha := (adapted h c).1 (he.symm ▸ hw) i
    have ht := ((b i).localHeight h (c i)).1 ha
    change Height p h ((b i).eval ((b i).encode (w i))).val at ht
    rwa [(b i).exactEval] at ht

#print axioms level_equality_iff_reflects
#print axioms failed_level_exhibits_discrepancy
#print axioms combined_basis_is_exact
#print axioms combined_basis_adapted_iff

end SignalY.FlagCompatiblePrivateAlignment

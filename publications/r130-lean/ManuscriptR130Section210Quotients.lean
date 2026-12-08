import Std

/-! R130, physical pp. 20-24, integer carrier.
    Exact subsets are predicates on the original ordered pair. Movement retains
    both coordinates; the pair of Euclidean remainders is only an observation.
    A finite ordered bundle is represented by binary concatenation and empty. -/
namespace SignalY.Manuscript.R130.Section210

abbrev State := Int × Int
abbrev StateSet := State → Prop

def Locked (r : Int) (x : State) : Prop := x.2 - x.1 = r
def shift (d : Int) (x : State) : State := (x.1 + d, x.2 + d)
def move (d : Int) (S : StateSet) : StateSet := fun x => S (shift (-d) x)
def observe (m : Int) (x : State) : State := (x.1 % m, x.2 % m)
def saturate (r m : Int) (S : StateSet) : StateSet :=
  fun x => Locked r x ∧ ∃ y, S y ∧ observe m y = observe m x
def refineLimit (r : Int) (m : Nat → Int) (S : StateSet) : StateSet :=
  fun x => ∀ k, saturate r (m k) S x

@[simp] theorem shift_back (d : Int) (x : State) : shift (-d) (shift d x) = x := by
  apply Prod.ext <;> simp [shift, Int.add_assoc] <;> omega

@[simp] theorem shift_forth (d : Int) (x : State) : shift d (shift (-d) x) = x := by
  apply Prod.ext <;> simp [shift, Int.add_assoc] <;> omega

theorem shift_add (d e : Int) (x : State) : shift e (shift d x) = shift (d+e) x := by
  apply Prod.ext <;> simp [shift, Int.add_assoc] <;> omega

theorem move_is_image (d : Int) (S : StateSet) (x : State) :
    move d S x ↔ ∃ y, S y ∧ shift d y = x := by
  constructor
  · intro hx
    exact ⟨shift (-d) x, hx, shift_forth d x⟩
  · rintro ⟨y, hy, rfl⟩
    simpa [move] using hy

theorem locked_shift (r d : Int) (x : State) :
    Locked r (shift d x) ↔ Locked r x := by
  change ((x.2+d)-(x.1+d) = r) ↔ x.2-x.1 = r
  omega

theorem locked_move (r d : Int) : move d (Locked r) = Locked r := by
  funext x
  apply propext
  change ((x.2 + -d) - (x.1 + -d) = r) ↔ x.2 - x.1 = r
  omega

theorem move_subset_locked {r : Int} {S : StateSet}
    (hS : ∀ x, S x → Locked r x) (d : Int) :
    ∀ x, move d S x → Locked r x := by
  intro x hx
  have h : move d (Locked r) x := hS _ hx
  rw [locked_move] at h
  exact h

theorem move_injective {d : Int} {S U : StateSet} (h : move d S = move d U) : S = U := by
  funext x
  have hx := congrFun h (shift d x)
  simpa [move] using hx

theorem observe_shift (m d : Int) (x : State) :
    observe m (shift d x) = observe m (shift d (observe m x)) := by
  have one (a : Int) : (a+d) % m = (a % m+d) % m := by
    calc
      (a+d) % m = (a % m+d % m) % m := Int.add_emod a d m
      _ = (a % m+d) % m := by rw [Int.add_emod (a % m) d m, Int.emod_emod]
  exact Prod.ext (one x.1) (one x.2)

theorem observe_shift_of_eq (m d : Int) {x y : State} (h : observe m x = observe m y) :
    observe m (shift d x) = observe m (shift d y) := by
  rw [observe_shift m d x, observe_shift m d y, h]

theorem saturate_move (r m d : Int) (S : StateSet) :
    saturate r m (move d S) = move d (saturate r m S) := by
  funext x
  apply propext
  constructor
  · rintro ⟨hx, y, hy, h⟩
    exact ⟨(locked_shift r (-d) x).mpr hx, shift (-d) y, hy, observe_shift_of_eq m (-d) h⟩
  · intro hx
    obtain ⟨hl, y, hy, h⟩ := (show saturate r m S (shift (-d) x) from hx)
    refine ⟨(locked_shift r (-d) x).mp hl, shift d y, ?_, ?_⟩
    · simpa [move] using hy
    · simpa using observe_shift_of_eq m d h

theorem refineLimit_move (r : Int) (m : Nat → Int) (d : Int) (S : StateSet) :
    refineLimit r m (move d S) = move d (refineLimit r m S) := by
  funext x
  apply propext
  change (∀ k, saturate r (m k) (move d S) x) ↔
    (∀ k, saturate r (m k) S (shift (-d) x))
  simp only [saturate_move, move]

theorem exact_recovery_iff (r : Int) (m : Nat → Int) (d : Int) (S : StateSet) :
    refineLimit r m (move d S) = move d S ↔ refineLimit r m S = S := by
  rw [refineLimit_move]
  exact ⟨move_injective, congrArg (move d)⟩

inductive Movement where
  | empty
  | leaf (d : Int)
  | append (left right : Movement)

def total : Movement → Int
  | .empty => 0
  | .leaf d => d
  | .append l r => total l + total r

def replay : Movement → State → State
  | .empty, x => x
  | .leaf d, x => shift d x
  | .append l r, x => replay r (replay l x)

theorem replay_eq_shift (D : Movement) (x : State) : replay D x = shift (total D) x := by
  induction D generalizing x with
  | empty => apply Prod.ext <;> simp [replay, shift, total]
  | leaf => rfl
  | append l r ihl ihr =>
    change replay r (replay l x) = shift (total l + total r) x
    rw [ihl, ihr, shift_add]

/-- The identities and exact-recovery equivalence at the core of R130 §2.10.7.
    Positivity and nestedness are not needed for these equivariance identities;
    they are needed for other convergence and separation results in the text. -/
theorem unified_triple_lattice (r : Int) (D : Movement) (S : StateSet)
    (hS : ∀ x, S x → Locked r x) (m : Int) (levels : Nat → Int) :
    move (total D) (Locked r) = Locked r ∧
    (∀ x, move (total D) S x → Locked r x) ∧
    saturate r m (move (total D) S) = move (total D) (saturate r m S) ∧
    refineLimit r levels (move (total D) S) = move (total D) (refineLimit r levels S) ∧
    (refineLimit r levels (move (total D) S) = move (total D) S ↔
      refineLimit r levels S = S) :=
  ⟨locked_move r _, move_subset_locked hS _, saturate_move r m _ _,
    refineLimit_move r levels _ _, exact_recovery_iff r levels _ _⟩

/-- The bounded carrier of §2.10.3, expressed without absolute value. -/
def bounded (r h : Int) (x : State) : Prop :=
  Locked r x ∧ -h ≤ x.1 ∧ x.1 ≤ h

theorem observe_inj_on_bounded {r h m : Int} (hm : 2*h < m) {x y : State}
    (hx : bounded r h x) (hy : bounded r h y)
    (he : observe m x = observe m y) : x = y := by
  obtain ⟨hxL, hxLo, hxHi⟩ := hx
  obtain ⟨hyL, hyLo, hyHi⟩ := hy
  have ha : x.1 % m = y.1 % m := congrArg Prod.fst he
  have component (a b : Int) (haLo : -h ≤ a) (haHi : a ≤ h)
      (hbLo : -h ≤ b) (hbHi : b ≤ h) (hle : b ≤ a)
      (hr : a % m = b % m) : a = b := by
    have hz := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hr
    rw [Int.emod_eq_of_lt (by omega : 0 ≤ a-b) (by omega : a-b < m)] at hz
    omega
  have he1 : x.1 = y.1 := by
    by_cases hle : y.1 ≤ x.1
    · exact component _ _ hxLo hxHi hyLo hyHi hle ha
    · exact (component _ _ hyLo hyHi hxLo hxHi (by omega) ha.symm).symm
  apply Prod.ext he1
  unfold Locked at hxL hyL
  omega

theorem bounded_recovery {r h m : Int} {S : StateSet}
    (hm : 2*h < m) (hS : ∀ x, S x → bounded r h x) (x : State) :
    (saturate r m S x ∧ bounded r h x) ↔ S x := by
  constructor
  · rintro ⟨⟨_, y, hy, he⟩, hx⟩
    have eq := observe_inj_on_bounded hm (hS y hy) hx he
    exact eq ▸ hy
  · intro hx
    exact ⟨⟨(hS x hx).1, x, hx, rfl⟩, hS x hx⟩

theorem bounded_recovery_moves {r h m : Int} {S : StateSet}
    (hm : 2*h < m) (hS : ∀ x, S x → bounded r h x) (d : Int) (x : State) :
    (saturate r m (move d S) x ∧ move d (bounded r h) x) ↔ move d S x := by
  rw [saturate_move]
  exact bounded_recovery hm hS (shift (-d) x)

#print axioms observe_inj_on_bounded
#print axioms bounded_recovery_moves

#print axioms move_is_image
#print axioms replay_eq_shift
#print axioms unified_triple_lattice


/-! R130 physical pp. 22-24: the same integer carrier, with no new axioms. -/

def ImageResidue (m : Int) (S : StateSet) : StateSet :=
  fun z => ∃ x, S x ∧ observe m x = z

def cylinder (r m : Int) (U : StateSet) : StateSet :=
  fun x => Locked r x ∧ U (observe m x)

theorem saturate_is_cylinder (r m : Int) (S : StateSet) :
    saturate r m S = cylinder r m (ImageResidue m S) := rfl

theorem residue_adjoint (r m : Int) (S U : StateSet)
    (hS : ∀ x, S x → Locked r x) :
    (∀ z, ImageResidue m S z → U z) ↔ (∀ x, S x → cylinder r m U x) := by
  constructor
  · intro h x hx
    exact ⟨hS x hx, h _ ⟨x, hx, rfl⟩⟩
  · intro h z hz
    obtain ⟨x, hx, rfl⟩ := hz
    exact (h x hx).2

theorem saturate_extensive {r m : Int} {S : StateSet} {x : State}
    (hl : Locked r x) (hx : S x) : saturate r m S x :=
  ⟨hl, x, hx, rfl⟩

theorem saturate_monotone {r m : Int} {S U : StateSet}
    (h : ∀ x, S x → U x) (x : State) :
    saturate r m S x → saturate r m U x := by
  rintro ⟨hx, y, hy, he⟩
  exact ⟨hx, y, h y hy, he⟩

theorem saturate_least_cylinder {r m : Int} {S U : StateSet}
    (h : ∀ x, S x → cylinder r m U x) (x : State) :
    saturate r m S x → cylinder r m U x := by
  rintro ⟨hx, y, hy, he⟩
  exact ⟨hx, he ▸ (h y hy).2⟩

theorem saturate_idempotent (r m : Int) (S : StateSet) :
    saturate r m (saturate r m S) = saturate r m S := by
  funext x
  apply propext
  constructor
  · rintro ⟨hx, y, ⟨_, z, hz, he₁⟩, he₂⟩
    exact ⟨hx, z, hz, he₁.trans he₂⟩
  · intro h
    exact saturate_extensive h.1 h

theorem saturate_fixed_iff_cylinder (r m : Int) (S : StateSet) :
    saturate r m S = S ↔ ∃ U, S = cylinder r m U := by
  constructor
  · intro h
    exact ⟨ImageResidue m S, h.symm.trans (saturate_is_cylinder r m S)⟩
  · rintro ⟨U, rfl⟩
    funext x
    apply propext
    exact ⟨saturate_least_cylinder (fun _ h => h) x,
      fun hx => saturate_extensive hx.1 hx⟩

theorem observe_factor {m n : Int} (hmn : m ∣ n) (x : State) :
    observe m (observe n x) = observe m x :=
  Prod.ext (Int.emod_emod_of_dvd x.1 hmn) (Int.emod_emod_of_dvd x.2 hmn)

theorem observe_eq_coarsens {m n : Int} (hmn : m ∣ n) {x y : State}
    (h : observe n x = observe n y) : observe m x = observe m y := by
  rw [← observe_factor hmn x, ← observe_factor hmn y, h]

theorem saturate_nested {r m n : Int} (hmn : m ∣ n) (S : StateSet) (x : State) :
    saturate r n S x → saturate r m S x := by
  rintro ⟨hx, y, hy, he⟩
  exact ⟨hx, y, hy, observe_eq_coarsens hmn he⟩

theorem finer_after_coarser {r m n : Int} (hmn : m ∣ n) (S : StateSet) :
    saturate r n (saturate r m S) = saturate r m S := by
  funext x
  apply propext
  constructor
  · rintro ⟨hx, y, ⟨_, z, hz, he⟩, hxy⟩
    exact ⟨hx, z, hz, he.trans (observe_eq_coarsens hmn hxy)⟩
  · intro hx
    exact saturate_extensive hx.1 hx

theorem coarser_after_finer {r m n : Int} (hmn : m ∣ n) (S : StateSet)
    (hS : ∀ x, S x → Locked r x) :
    saturate r m (saturate r n S) = saturate r m S := by
  funext x
  apply propext
  constructor
  · rintro ⟨hx, y, ⟨_, z, hz, he⟩, hxy⟩
    exact ⟨hx, z, hz, (observe_eq_coarsens hmn he).trans hxy⟩
  · rintro ⟨hx, y, hy, hxy⟩
    exact ⟨hx, y, saturate_extensive (hS y hy) hy, hxy⟩

private theorem finite_anchors_bounded (xs : List State) :
    ∃ h : Int, 0 ≤ h ∧ ∀ x ∈ xs, -h ≤ x.1 ∧ x.1 ≤ h := by
  induction xs with
  | nil =>
    exact ⟨0, by omega, by simp⟩
  | cons y ys ih =>
    obtain ⟨h, hh, hall⟩ := ih
    let H := h + (if y.1 < 0 then -y.1 else y.1)
    have hH : h ≤ H := by
      dsimp [H]
      split <;> omega
    refine ⟨H, by omega, ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with hxy | hxs
    · subst x
      dsimp [H]
      split <;> omega
    · obtain ⟨hl, hu⟩ := hall x hxs
      constructor <;> omega

/-- Cofinality, not nestedness, is sufficient for the finite separation result. -/
theorem finite_separation (r : Int) (levels : Nat → Int) (S : StateSet)
    (hLevels : ∀ h : Int, ∃ k, h < levels k)
    (hS : ∀ x, S x → Locked r x) (xs : List State) (hxs : ∀ x, S x → x ∈ xs) :
    refineLimit r levels S = S := by
  funext x
  apply propext
  constructor
  · intro hx
    have hL : Locked r x := (hx 0).1
    obtain ⟨h, _, hall⟩ := finite_anchors_bounded (x :: xs)
    have hb : bounded r h x := ⟨hL, hall x (by simp)⟩
    have hsB : ∀ y, S y → bounded r h y :=
      fun y hy => ⟨hS y hy, hall y (List.mem_cons.mpr (Or.inr (hxs y hy)))⟩
    obtain ⟨k, hk⟩ := hLevels (2*h)
    exact (bounded_recovery hk hsB x).mp ⟨hx k, hb⟩
  · intro hx k
    exact saturate_extensive (hS x hx) hx

theorem observe_shift_modulus (m : Int) (x : State) :
    observe m (shift m x) = observe m x := by
  have once (a : Int) : (a+m) % m = a % m := by
    rw [Int.add_emod a m m, Int.emod_self, Int.add_zero, Int.emod_emod]
  exact Prod.ext (once x.1) (once x.2)

def exceptPoint (r : Int) (a : State) : StateSet :=
  fun x => Locked r x ∧ x ≠ a

theorem punctured_saturates (r m : Int) (hm : m ≠ 0) (a : State) :
    saturate r m (exceptPoint r a) = Locked r := by
  funext x
  apply propext
  constructor
  · exact And.left
  · intro hx
    by_cases he : x = a
    · subst x
      have hn : shift m a ≠ a := by
        intro h
        have hf : a.1+m = a.1 := congrArg Prod.fst h
        omega
      exact ⟨hx, shift m a, ⟨(locked_shift r m a).mpr hx, hn⟩, observe_shift_modulus m a⟩
    · exact ⟨hx, x, ⟨hx, he⟩, rfl⟩

theorem punctured_refinement_misses (r : Int) (levels : Nat → Int)
    (hm : ∀ k, levels k ≠ 0) (a : State) (ha : Locked r a) :
    refineLimit r levels (exceptPoint r a) ≠ exceptPoint r a := by
  intro h
  have all : refineLimit r levels (exceptPoint r a) a := by
    intro k
    rw [punctured_saturates r (levels k) (hm k) a]
    exact ha
  rw [h] at all
  exact all.2 rfl

#print axioms residue_adjoint
#print axioms saturate_fixed_iff_cylinder
#print axioms finer_after_coarser
#print axioms coarser_after_finer
#print axioms finite_separation
#print axioms punctured_refinement_misses


/-! R130 §§2.10.6 and 2.10.8: actual opens on the locked subtype and the
    invariant-fiber criterion for a general reversible map. -/

abbrev Carrier (r : Int) := {x : State // Locked r x}
abbrev OnCarrier (r : Int) := Carrier r → Prop

def sameFiber {r : Int} (levels : Nat → Int) (k : Nat)
    (x y : Carrier r) : Prop := observe (levels k) y.val = observe (levels k) x.val

def residueOpen {r : Int} (levels : Nat → Int) (U : OnCarrier r) : Prop :=
  ∀ x, U x → ∃ k, ∀ y, sameFiber levels k x y → U y

theorem residueOpen_empty (r : Int) (levels : Nat → Int) :
    residueOpen (r := r) levels (fun _ => False) := by
  intro x h
  exact False.elim h

theorem residueOpen_univ (r : Int) (levels : Nat → Int) :
    residueOpen (r := r) levels (fun _ => True) :=
  fun _ _ => ⟨0, fun _ _ => True.intro⟩

theorem residueOpen_iUnion {r : Int} {ι : Type} (levels : Nat → Int)
    (U : ι → OnCarrier r) (h : ∀ i, residueOpen levels (U i)) :
    residueOpen levels (fun x => ∃ i, U i x) := by
  rintro x ⟨i, hi⟩
  obtain ⟨k,hk⟩ := h i x hi
  exact ⟨k, fun y hy => ⟨i, hk y hy⟩⟩

theorem levels_divides_of_le (levels : Nat → Int)
    (steps : ∀ k, levels k ∣ levels (k+1)) {i j : Nat} (h : i ≤ j) :
    levels i ∣ levels j := by
  induction h with
  | refl => exact Int.dvd_refl _
  | step h ih => exact Int.dvd_trans ih (steps _)

theorem residueOpen_inter {r : Int} (levels : Nat → Int)
    (steps : ∀ k, levels k ∣ levels (k+1)) (U V : OnCarrier r)
    (hU : residueOpen levels U) (hV : residueOpen levels V) :
    residueOpen levels (fun x => U x ∧ V x) := by
  rintro x ⟨hxU,hxV⟩
  obtain ⟨i,hi⟩ := hU x hxU
  obtain ⟨j,hj⟩ := hV x hxV
  let k := max i j
  have hik : i ≤ k := by dsimp [k]; omega
  have hjk : j ≤ k := by dsimp [k]; omega
  refine ⟨k, fun y hy => ?_⟩
  exact ⟨hi y (observe_eq_coarsens (levels_divides_of_le levels steps hik) hy),
    hj y (observe_eq_coarsens (levels_divides_of_le levels steps hjk) hy)⟩

theorem sameFiber_open {r : Int} (levels : Nat → Int) (k : Nat) (x : Carrier r) :
    residueOpen levels (sameFiber levels k x) := by
  intro y hy
  exact ⟨k, fun z hz => hz.trans hy⟩

/-- The usual open-neighborhood definition of topological closure. -/
def residueClosure {r : Int} (levels : Nat → Int) (S : OnCarrier r) (x : Carrier r) :
    Prop := ∀ U, residueOpen levels U → U x → ∃ y, S y ∧ U y

theorem residueClosure_iff_refineLimit {r : Int} (levels : Nat → Int)
    (S : StateSet) (hS : ∀ x, S x → Locked r x) (x : Carrier r) :
    residueClosure levels (fun y => S y.val) x ↔ refineLimit r levels S x.val := by
  constructor
  · intro h k
    obtain ⟨y,hy,he⟩ := h (sameFiber levels k x) (sameFiber_open levels k x) rfl
    exact ⟨x.property, y.val, hy, he⟩
  · intro h U hU hx
    obtain ⟨k,hk⟩ := hU x hx
    obtain ⟨_,y,hy,he⟩ := h k
    exact ⟨⟨y,hS y hy⟩, hy, hk ⟨y,hS y hy⟩ he⟩

theorem residueClosed_iff_fixed {r : Int} (levels : Nat → Int)
    (S : StateSet) (hS : ∀ x, S x → Locked r x) :
    residueOpen (r := r) levels (fun x => ¬ S x.val) ↔ refineLimit r levels S = S := by
  classical
  constructor
  · intro h
    funext x
    apply propext
    constructor
    · intro hx
      apply Classical.byContradiction
      intro hn
      let y : Carrier r := ⟨x, (hx 0).1⟩
      have hc := (residueClosure_iff_refineLimit levels S hS y).mpr hx
      obtain ⟨_,hs,hn'⟩ := hc (fun z => ¬ S z.val) h hn
      exact hn' hs
    · intro hx k
      exact saturate_extensive (hS x hx) hx
  · intro h x hx
    have hn : ¬ refineLimit r levels S x.val := by rw [h]; exact hx
    change ¬ (∀ k, saturate r (levels k) S x.val) at hn
    obtain ⟨k,hk⟩ := Classical.not_forall.mp hn
    refine ⟨k, ?_⟩
    intro y he hy
    exact hk ⟨x.property,y.val,hy,he⟩

namespace Observation

def sat {X Y : Type} (P : X → Y) (S : X → Prop) (x : X) : Prop :=
  ∃ y, S y ∧ P y = P x

structure Reversible (X : Type) where
  forward : X → X
  back : X → X
  left : ∀ x, back (forward x) = x
  right : ∀ x, forward (back x) = x

def transport {X : Type} (T : Reversible X) (S : X → Prop) (x : X) : Prop :=
  S (T.back x)

theorem sat_extensive {X Y : Type} (P : X → Y) (S : X → Prop) (x : X) :
    S x → sat P S x := fun h => ⟨x,h,rfl⟩

theorem sat_monotone {X Y : Type} (P : X → Y) (S U : X → Prop)
    (h : ∀ x, S x → U x) (x : X) : sat P S x → sat P U x := by
  rintro ⟨y,hy,he⟩
  exact ⟨y,h y hy,he⟩

theorem sat_idempotent {X Y : Type} (P : X → Y) (S : X → Prop) :
    sat P (sat P S) = sat P S := by
  funext x
  apply propext
  constructor
  · rintro ⟨y,⟨z,hz,hzy⟩,hyx⟩
    exact ⟨z,hz,hzy.trans hyx⟩
  · exact sat_extensive P (sat P S) x

theorem sat_commutes_iff {X Y : Type} (P : X → Y) (T : Reversible X) :
    (∀ S, sat P (transport T S) = transport T (sat P S)) ↔
    (∀ x y, P x = P y ↔ P (T.forward x) = P (T.forward y)) := by
  constructor
  · intro h x y
    let S : X → Prop := fun z => z = x
    have eq := congrFun (h S) (T.forward y)
    constructor
    · intro hp
      have a : transport T (sat P S) (T.forward y) := by
        unfold transport
        rw [T.left]
        exact ⟨x,rfl,hp⟩
      have b : sat P (transport T S) (T.forward y) := Eq.mpr eq a
      obtain ⟨z,hz,hp'⟩ := b
      change T.back z = x at hz
      have hz' : z = T.forward x := (T.right z).symm.trans (congrArg T.forward hz)
      simpa only [hz'] using hp'
    · intro hp
      have a : sat P (transport T S) (T.forward y) := ⟨T.forward x,T.left x,hp⟩
      have b := Eq.mp eq a
      change sat P S (T.back (T.forward y)) at b
      rw [T.left] at b
      obtain ⟨z,hz,hp'⟩ := b
      change z = x at hz
      simpa only [hz] using hp'
  · intro h S
    funext x
    apply propext
    constructor
    · rintro ⟨y,hy,he⟩
      refine ⟨T.back y,hy, (h (T.back y) (T.back x)).mpr ?_⟩
      simpa only [T.right] using he
    · rintro ⟨y,hy,he⟩
      refine ⟨T.forward y, ?_, ?_⟩
      · change S (T.back (T.forward y))
        rwa [T.left]
      · have e := (h y (T.back x)).mp he
        simpa only [T.right] using e

end Observation

#print axioms residueOpen_inter
#print axioms residueClosure_iff_refineLimit
#print axioms residueClosed_iff_fixed
#print axioms Observation.sat_commutes_iff


/-! R130 §2.10.8: quotient observations on an arbitrary additive abelian
    group. The group/subgroup interfaces retain algebraic hypotheses only. -/
namespace AnchorQuotient

structure AbelianOps (G : Type) where
  add : G → G → G
  zero : G
  neg : G → G
  assoc : ∀ x y z, add (add x y) z = add x (add y z)
  comm : ∀ x y, add x y = add y x
  zero_add : ∀ x, add zero x = x
  add_neg : ∀ x, add x (neg x) = zero

variable {G : Type} (A : AbelianOps G)

theorem add_zero (x : G) : A.add x A.zero = x :=
  (A.comm x A.zero).trans (A.zero_add x)

theorem neg_add (x : G) : A.add (A.neg x) x = A.zero :=
  (A.comm (A.neg x) x).trans (A.add_neg x)

theorem swap_last (x y z : G) : A.add (A.add x y) z = A.add (A.add x z) y := by
  rw [A.assoc x y z, A.comm y z, ← A.assoc x z y]

structure Subgroup where
  mem : G → Prop
  zero_mem : mem A.zero
  add_mem : ∀ {x y}, mem x → mem y → mem (A.add x y)
  neg_mem : ∀ {x}, mem x → mem (A.neg x)

def related (H : Subgroup A) (x y : G) : Prop :=
  ∃ h, H.mem h ∧ A.add x h = y

def cosetSetoid (H : Subgroup A) : Setoid G where
  r := related A H
  iseqv :=
    ⟨fun x => ⟨A.zero,H.zero_mem,add_zero A x⟩,
     fun {x y} h => by
      obtain ⟨z,hz,rfl⟩ := h
      refine ⟨A.neg z,H.neg_mem hz,?_⟩
      rw [A.assoc, A.add_neg, add_zero],
     fun {x y z} hxy hyz => by
      obtain ⟨u,hu,rfl⟩ := hxy
      obtain ⟨v,hv,rfl⟩ := hyz
      exact ⟨A.add u v,H.add_mem hu hv,(A.assoc x u v).symm⟩⟩

def quotientObs (H : Subgroup A) (x : G) : Quotient (cosetSetoid A H) :=
  Quotient.mk (cosetSetoid A H) x

theorem quotientObs_eq_iff (H : Subgroup A) (x y : G) :
    quotientObs A H x = quotientObs A H y ↔ related A H x y :=
  by
    constructor
    · exact Quotient.exact
    · intro h
      unfold quotientObs
      apply Quotient.sound
      exact h

theorem related_iff_difference (H : Subgroup A) (x y : G) :
    related A H x y ↔ H.mem (A.add y (A.neg x)) := by
  constructor
  · rintro ⟨h,hh,rfl⟩
    rw [swap_last A x h (A.neg x), A.add_neg, A.zero_add]
    exact hh
  · intro h
    refine ⟨A.add y (A.neg x),h,?_⟩
    rw [A.comm x (A.add y (A.neg x)), A.assoc, neg_add, add_zero]

def translation (d : G) : Observation.Reversible G where
  forward x := A.add x d
  back x := A.add x (A.neg d)
  left x := by rw [A.assoc, A.add_neg, add_zero]
  right x := by rw [A.assoc, neg_add, add_zero]

theorem related_translate (H : Subgroup A) (d : G) {x y : G} :
    related A H x y → related A H (A.add x d) (A.add y d) := by
  rintro ⟨h, hh, rfl⟩
  exact ⟨h,hh,swap_last A x d h⟩

theorem translation_fibers (H : Subgroup A) (d x y : G) :
    quotientObs A H x = quotientObs A H y ↔
    quotientObs A H ((translation A d).forward x) =
      quotientObs A H ((translation A d).forward y) := by
  simp only [quotientObs_eq_iff]
  constructor
  · exact related_translate A H d
  · intro h
    have h' := related_translate A H (A.neg d) h
    change related A H ((translation A d).back ((translation A d).forward x))
      ((translation A d).back ((translation A d).forward y)) at h'
    rwa [(translation A d).left x, (translation A d).left y] at h'

def LockedPairs (r : G) := {x : G × G // A.add x.1 r = x.2}

def anchored (r x : G) : LockedPairs A r := ⟨(x,A.add x r),rfl⟩

theorem anchored_recovers (r : G) (x : LockedPairs A r) :
    anchored A r x.val.1 = x := by
  apply Subtype.ext
  exact Prod.ext rfl x.property

def onLockedPairs (r : G) (T : Observation.Reversible G) :
    Observation.Reversible (LockedPairs A r) where
  forward x := anchored A r (T.forward x.val.1)
  back x := anchored A r (T.back x.val.1)
  left x := by
    change anchored A r (T.back (T.forward x.val.1)) = x
    rw [T.left, anchored_recovers]
  right x := by
    change anchored A r (T.forward (T.back x.val.1)) = x
    rw [T.right, anchored_recovers]

def lockedObs (r : G) (H : Subgroup A) (x : LockedPairs A r) :
    Quotient (cosetSetoid A H) := quotientObs A H x.val.1

theorem translation_both_coordinates (r d : G) (x : LockedPairs A r) :
    ((onLockedPairs A r (translation A d)).forward x).val =
      (A.add x.val.1 d, A.add x.val.2 d) := by
  apply Prod.ext
  · rfl
  · change A.add (A.add x.val.1 d) r = A.add x.val.2 d
    rw [swap_last A x.val.1 d r, x.property]

theorem locked_translation_compatible (r : G) (H : Subgroup A) (d : G)
    (S : LockedPairs A r → Prop) :
    Observation.sat (lockedObs A r H) (Observation.transport (onLockedPairs A r (translation A d)) S) =
      Observation.transport (onLockedPairs A r (translation A d)) (Observation.sat (lockedObs A r H) S) := by
  apply (Observation.sat_commutes_iff (lockedObs A r H) (onLockedPairs A r (translation A d))).mpr ?_ S
  intro x y
  exact translation_fibers A H d x.val.1 y.val.1

structure AdditiveAuto where
  rev : Observation.Reversible G
  map_add : ∀ x y, rev.forward (A.add x y) = A.add (rev.forward x) (rev.forward y)

theorem auto_fibers (H : Subgroup A) (M : AdditiveAuto A)
    (pres : ∀ h, H.mem (M.rev.forward h) ↔ H.mem h) (x y : G) :
    quotientObs A H x = quotientObs A H y ↔
    quotientObs A H (M.rev.forward x) = quotientObs A H (M.rev.forward y) := by
  simp only [quotientObs_eq_iff]
  constructor
  · rintro ⟨h,hh,e⟩
    exact ⟨M.rev.forward h,(pres h).mpr hh,(M.map_add x h).symm.trans (congrArg M.rev.forward e)⟩
  · rintro ⟨h,hh,e⟩
    refine ⟨M.rev.back h,(pres (M.rev.back h)).mp (by rwa [M.rev.right]),?_⟩
    have e' : M.rev.forward (A.add x (M.rev.back h)) = M.rev.forward y := by
      rw [M.map_add, M.rev.right]
      exact e
    have back := congrArg M.rev.back e'
    rwa [M.rev.left, M.rev.left] at back

theorem locked_automorphism_compatible (r : G) (H : Subgroup A) (M : AdditiveAuto A)
    (pres : ∀ h, H.mem (M.rev.forward h) ↔ H.mem h) (S : LockedPairs A r → Prop) :
    Observation.sat (lockedObs A r H) (Observation.transport (onLockedPairs A r M.rev) S) =
      Observation.transport (onLockedPairs A r M.rev) (Observation.sat (lockedObs A r H) S) := by
  apply (Observation.sat_commutes_iff (lockedObs A r H) (onLockedPairs A r M.rev)).mpr ?_ S
  intro x y
  exact auto_fibers A H M pres x.val.1 y.val.1

/-- Applying the automorphism to both coordinates sends the displacement
    to its image. Staying in the same locked carrier requires that it fix r. -/
theorem auto_coordinate_displacement (r : G) (M : AdditiveAuto A) (x : LockedPairs A r) :
    A.add (M.rev.forward x.val.1) (M.rev.forward r) = M.rev.forward x.val.2 :=
  (M.map_add x.val.1 r).symm.trans (congrArg M.rev.forward x.property)

theorem auto_same_lock_iff (r : G) (M : AdditiveAuto A) (x : LockedPairs A r) :
    A.add (M.rev.forward x.val.1) r = M.rev.forward x.val.2 ↔ M.rev.forward r = r := by
  rw [← auto_coordinate_displacement A r M x]
  constructor
  · intro e
    have h := congrArg (A.add (A.neg (M.rev.forward x.val.1))) e
    rw [← A.assoc, neg_add, A.zero_add, ← A.assoc, neg_add, A.zero_add] at h
    exact h.symm
  · intro h
    rw [h]

end AnchorQuotient

#print axioms AnchorQuotient.quotientObs_eq_iff
#print axioms AnchorQuotient.related_iff_difference
#print axioms AnchorQuotient.translation_both_coordinates
#print axioms AnchorQuotient.locked_translation_compatible
#print axioms AnchorQuotient.locked_automorphism_compatible
#print axioms AnchorQuotient.auto_same_lock_iff

end SignalY.Manuscript.R130.Section210

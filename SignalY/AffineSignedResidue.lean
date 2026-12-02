import SignalY.AffineLockedLattice
namespace SignalY.AffineSignedResidue
open SignalY.ThreeLatticeSequence SignalY.AffineLockedLattice

def recover (m h x : Int) : Option Int :=
  if x < 0 ∨ m ≤ x ∨ h < 0 ∨ m ≤ 2*h then none
  else if x ≤ h then some x
  else if m-h ≤ x then some (x-m)
  else none

theorem bounded_unique (m h a b : Int) (hm : 2*h < m)
    (ha : -h ≤ a ∧ a ≤ h) (hb : -h ≤ b ∧ b ≤ h)
    (hr : a % m = b % m) : a = b := by
  have hp : 0 < m := by omega
  have hd : (a-b) % m = 0 := by rw [Int.sub_emod, hr]; simp
  have hl : -m < a-b := by omega
  have hu : a-b < m := by omega
  by_cases hn : 0 ≤ a-b
  · rw [Int.emod_eq_of_lt hn hu] at hd
    omega
  · have hh : 0 ≤ a-b+m := by omega
    have ht : a-b+m < m := by omega
    have he : (a-b+m) % m = 0 := by rw [Int.add_emod, hd]; simp
    rw [Int.emod_eq_of_lt hh ht] at he
    omega

theorem locked_bounded_unique {A B : Type} {root : Tracework.Rel A B} {n k : Nat}
    (s : LockedState A B root (k+n)) (m h a b : Int) (hm : 2*h < m)
    (ha : -h ≤ a ∧ a ≤ h) (hb : -h ≤ b ∧ b ≤ h)
    (hr : a % m = b % m) :
    (advance s).relation = root ∧ a = b :=
  ⟨advance_locked s, bounded_unique m h a b hm ha hb hr⟩
#print axioms locked_bounded_unique
end SignalY.AffineSignedResidue

namespace SignalY.AffineSignedResidue
theorem recover_roundtrip (m h a : Int) (hh : 0 ≤ h) (hm : 2*h < m)
    (ha : -h ≤ a ∧ a ≤ h) : recover m h (a % m) = some a := by
  have hp : 0 < m := by omega
  have hl := Int.emod_nonneg a (by omega : m ≠ 0)
  have hu := Int.emod_lt_of_pos a hp
  unfold recover
  split
  · rename_i bad
    omega
  · by_cases hn : 0 ≤ a
    · have he : a % m = a := Int.emod_eq_of_lt hn (by omega)
      rw [he]
      simp [show a ≤ h by omega]
    · have he : (a+m) % m = a+m := Int.emod_eq_of_lt (by omega) (by omega)
      have hr : a % m = a+m := by
        rw [Int.add_emod] at he
        simpa [Int.emod_emod] using he
      rw [hr]
      simp [show ¬ a+m ≤ h by omega, show m-h ≤ a+m by omega]
#print axioms recover_roundtrip
end SignalY.AffineSignedResidue

namespace SignalY.AffineSignedResidue
def recoverPair (m ha hr x y : Int) : Option (Int × Int) := do
  let a ← recover m ha x
  let r ← recover m hr y
  pure (a,a+r)

theorem pair_roundtrip (m ha hr a b : Int)
    (hha : 0 ≤ ha) (hhr : 0 ≤ hr)
    (hma : 2*ha < m) (hmr : 2*hr < m)
    (hA : -ha ≤ a ∧ a ≤ ha)
    (hR : -hr ≤ b-a ∧ b-a ≤ hr) :
    recoverPair m ha hr (a % m) ((b-a) % m) = some (a,b) := by
  unfold recoverPair
  rw [recover_roundtrip m ha a hha hma hA,
      recover_roundtrip m hr (b-a) hhr hmr hR]
  simp
  omega

theorem locked_pair_roundtrip {A B : Type} {root : Tracework.Rel A B} {n k : Nat}
    (s : SignalY.ThreeLatticeSequence.LockedState A B root (k+n))
    (m ha hr a b : Int) (hha : 0 ≤ ha) (hhr : 0 ≤ hr)
    (hma : 2*ha < m) (hmr : 2*hr < m)
    (hA : -ha ≤ a ∧ a ≤ ha) (hR : -hr ≤ b-a ∧ b-a ≤ hr) :
    (SignalY.ThreeLatticeSequence.advance s).relation = root ∧
    recoverPair m ha hr (a % m) ((b-a) % m) = some (a,b) :=
  ⟨SignalY.ThreeLatticeSequence.advance_locked s,
    pair_roundtrip m ha hr a b hha hhr hma hmr hA hR⟩
#print axioms locked_pair_roundtrip
end SignalY.AffineSignedResidue

namespace SignalY.AffineSignedResidue
theorem movement_roundtrip (m h a d : Int) (hh : 0 ≤ h)
    (hm : 2*h < m) (hd : -h ≤ d ∧ d ≤ h) :
    recover m h (((a+d)%m-a%m)%m) = some d := by
  have he : ((a+d)%m-a%m)%m = d%m := by
    rw [← Int.sub_emod]
    have e : a+d-a=d := by omega
    rw [e]
  rw [he]
  exact recover_roundtrip m h d hh hm hd

theorem affine_movement_recovery (m h a b d : Int) (hh : 0 ≤ h)
    (hm : 2*h < m) (hd : -h ≤ d ∧ d ≤ h) :
    recover m h (((a+d)%m-a%m)%m) = some d ∧
    (b+d)-(a+d)=b-a :=
  ⟨movement_roundtrip m h a d hh hm hd, by omega⟩
#print axioms affine_movement_recovery
end SignalY.AffineSignedResidue

namespace SignalY.AffineSignedResidue
def observations (m a : Int) : List Int → List Int
  | [] => []
  | d :: ds => ((a+d)%m) :: observations m (a+d) ds

def recoverHistory (m h previous : Int) : List Int → Option (List Int)
  | [] => some []
  | x :: xs => do
    let d ← recover m h ((x-previous)%m)
    let ds ← recoverHistory m h x xs
    pure (d::ds)

theorem history_roundtrip (m h : Int) (hh : 0 ≤ h) (hm : 2*h < m)
    (ds : List Int) (hd : ∀ d ∈ ds, -h ≤ d ∧ d ≤ h) (a : Int) :
    recoverHistory m h (a%m) (observations m a ds) = some ds := by
  induction ds generalizing a with
  | nil => rfl
  | cons d ds ih =>
    have hstep := movement_roundtrip m h a d hh hm (hd d (by simp))
    have htail := ih (fun x hx => hd x (by simp [hx])) (a+d)
    simp only [observations, recoverHistory]
    rw [hstep]
    simp [htail]

def replay (a : Int) : List Int → Int
  | [] => a
  | d::ds => replay (a+d) ds

theorem replay_translation (ds : List Int) (a b : Int) :
    replay b ds - replay a ds = b-a := by
  induction ds generalizing a b with
  | nil => rfl
  | cons d ds ih =>
    simp only [replay]
    rw [ih]
    omega

theorem ordered_affine_recovery (m h a b : Int) (ds : List Int)
    (hh : 0 ≤ h) (hm : 2*h < m)
    (hd : ∀ d ∈ ds, -h ≤ d ∧ d ≤ h) :
    recoverHistory m h (a%m) (observations m a ds) = some ds ∧
    replay b ds - replay a ds = b-a :=
  ⟨history_roundtrip m h hh hm ds hd a, replay_translation ds a b⟩
#print axioms ordered_affine_recovery
end SignalY.AffineSignedResidue

namespace SignalY.AffineSignedResidue
def rewind (a : Int) : List Int → Int
  | [] => a
  | d::ds => rewind a ds - d

theorem rewind_replay (ds : List Int) (a : Int) :
    rewind (replay a ds) ds = a := by
  induction ds generalizing a with
  | nil => rfl
  | cons d ds ih =>
    simp only [replay, rewind]
    rw [ih]
    omega

theorem recovered_reverse (m h a b : Int) (ds : List Int)
    (hh : 0 ≤ h) (hm : 2*h < m)
    (hd : ∀ d ∈ ds, -h ≤ d ∧ d ≤ h) :
    recoverHistory m h (a%m) (observations m a ds) = some ds ∧
    (rewind (replay a ds) ds, rewind (replay b ds) ds) = (a,b) :=
  ⟨history_roundtrip m h hh hm ds hd a, by rw [rewind_replay, rewind_replay]⟩
#print axioms recovered_reverse
end SignalY.AffineSignedResidue

namespace SignalY.AffineSignedResidue
theorem replay_append (a : Int) (xs ys : List Int) :
    replay a (xs ++ ys) = replay (replay a xs) ys := by
  induction xs generalizing a with
  | nil => rfl
  | cons d ds ih => exact ih (a+d)

theorem replay_aggregate (a : Int) (xs : List Int) :
    replay a xs = a + xs.sum := by
  induction xs generalizing a with
  | nil => simp [replay]
  | cons d ds ih =>
    simp only [replay, List.sum_cons]
    rw [ih]
    omega

theorem normalization_endpoint (a b : Int) (xs : List Int) :
    (replay a xs, replay b xs) = (replay a [xs.sum], replay b [xs.sum]) := by
  simp only [replay_aggregate, List.sum_cons, List.sum_nil, Int.add_zero]

theorem normalization_not_history : ([1,2] : List Int) ≠ [3] := by decide
#print axioms replay_append
#print axioms normalization_endpoint
end SignalY.AffineSignedResidue

namespace SignalY.AffineSignedResidue
inductive MovementTree where
  | leaf : Int → MovementTree
  | bundle : List MovementTree → MovementTree
  deriving Repr

mutual
  def flatten : MovementTree → List Int
    | .leaf d => [d]
    | .bundle ts => flattenForest ts
  def flattenForest : List MovementTree → List Int
    | [] => []
    | t::ts => flatten t ++ flattenForest ts
end

def treeReplay (a : Int) (t : MovementTree) : Int := replay a (flatten t)

theorem tree_affine (a b : Int) (t : MovementTree) :
    treeReplay b t - treeReplay a t = b-a :=
  replay_translation (flatten t) a b

theorem tree_normalization (a : Int) (t : MovementTree) :
    treeReplay a t = treeReplay a (.leaf (flatten t).sum) := by
  simp [treeReplay, flatten, replay_aggregate]

theorem tree_bundle_composition (a : Int) (t : MovementTree) (ts : List MovementTree) :
    treeReplay a (.bundle (t::ts)) = treeReplay (treeReplay a t) (.bundle ts) := by
  simp only [treeReplay, flatten, flattenForest]
  exact replay_append a (flatten t) (flattenForest ts)
#print axioms tree_affine
#print axioms tree_normalization
#print axioms tree_bundle_composition
end SignalY.AffineSignedResidue

namespace SignalY.AffineSignedResidue
inductive TreeToken where
  | leaf : Int → TreeToken
  | bundle : Nat → TreeToken
  deriving DecidableEq, Repr

mutual
  def encodeTree : MovementTree → List TreeToken
    | .leaf d => [.leaf d]
    | .bundle ts => .bundle ts.length :: encodeForest ts
  def encodeForest : List MovementTree → List TreeToken
    | [] => []
    | t::ts => encodeTree t ++ encodeForest ts
end

mutual
  def decodeTree : Nat → List TreeToken → Option (MovementTree × List TreeToken)
    | 0, _ => none
    | _+1, [] => none
    | _+1, .leaf d :: xs => some (.leaf d,xs)
    | fuel+1, .bundle n :: xs => do
      let (ts,rest) ← decodeForest fuel n xs
      pure (.bundle ts,rest)
  def decodeForest : Nat → Nat → List TreeToken → Option (List MovementTree × List TreeToken)
    | _, 0, xs => some ([],xs)
    | 0, _+1, _ => none
    | fuel+1, n+1, xs => do
      let (t,rest) ← decodeTree fuel xs
      let (ts,tail) ← decodeForest fuel n rest
      pure (t::ts,tail)
end

def decodeExact (xs : List TreeToken) : Option MovementTree := do
  let (t,rest) ← decodeTree (2*xs.length+1) xs
  if rest.isEmpty then some t else none
end SignalY.AffineSignedResidue

namespace SignalY.AffineSignedResidue
mutual
 theorem tree_decode_prefix (t : MovementTree) (fuel : Nat) (tail : List TreeToken)
    (h : 2*(encodeTree t).length ≤ fuel+1) :
    decodeTree fuel (encodeTree t ++ tail) = some (t,tail) := by
  have ht : 0 < (encodeTree t).length := by cases t <;> simp [encodeTree]
  cases fuel with
  | zero => omega
  | succ fuel =>
    cases t with
    | leaf d => rfl
    | bundle ts =>
      simp only [encodeTree, List.cons_append, decodeTree]
      have hb : 2*(encodeForest ts).length ≤ fuel := by
        simp [encodeTree] at h
        omega
      rw [forest_decode_prefix ts fuel tail hb]
      rfl
 theorem forest_decode_prefix (ts : List MovementTree) (fuel : Nat) (tail : List TreeToken)
    (h : 2*(encodeForest ts).length ≤ fuel) :
    decodeForest fuel ts.length (encodeForest ts ++ tail) = some (ts,tail) := by
  cases ts with
  | nil => cases fuel <;> rfl
  | cons t ts =>
    have ht : 0 < (encodeTree t).length := by cases t <;> simp [encodeTree]
    cases fuel with
    | zero => simp [encodeForest] at h; omega
    | succ fuel =>
      have h1 : 2*(encodeTree t).length ≤ fuel+1 := by
        simp [encodeForest] at h
        omega
      have h2 : 2*(encodeForest ts).length ≤ fuel := by
        simp [encodeForest] at h
        omega
      simp only [encodeForest, List.length_cons, decodeForest, List.append_assoc]
      rw [tree_decode_prefix t fuel (encodeForest ts ++ tail) h1]
      simp [forest_decode_prefix ts fuel tail h2]
end
end SignalY.AffineSignedResidue

namespace SignalY.AffineSignedResidue
theorem tree_roundtrip (t : MovementTree) : decodeExact (encodeTree t) = some t := by
  have h := tree_decode_prefix t (2*(encodeTree t).length+1) [] (by omega)
  simp only [List.append_nil] at h
  unfold decodeExact
  rw [h]
  rfl
#print axioms tree_roundtrip
end SignalY.AffineSignedResidue

namespace SignalY.AffineSignedResidue
def recoverRecord (a r : Int) (tokens : List TreeToken) : Option (Int × Int × MovementTree) := do
  let t ← decodeExact tokens
  pure (a,a+r,t)

theorem record_roundtrip (a b : Int) (t : MovementTree) :
    recoverRecord a (b-a) (encodeTree t) = some (a,b,t) := by
  unfold recoverRecord
  rw [tree_roundtrip]
  simp
  omega

theorem record_endpoint (a b : Int) (t : MovementTree) :
    recoverRecord a (b-a) (encodeTree t) = some (a,b,t) ∧
    treeReplay b t - treeReplay a t = b-a ∧
    (rewind (treeReplay a t) (flatten t), rewind (treeReplay b t) (flatten t)) = (a,b) := by
  refine ⟨record_roundtrip a b t, tree_affine a b t, ?_⟩
  unfold treeReplay
  rw [rewind_replay, rewind_replay]
#print axioms record_endpoint
end SignalY.AffineSignedResidue

namespace SignalY.AffineSignedResidue
def signedCylinder (m : Int) (s : Int → Prop) : Int → Prop := fun x => s (x%m)
def residueImage (m : Int) (s : Int → Prop) := Growth.image (fun x => x%m) s
def saturation (m : Int) (s : Int → Prop) := signedCylinder m (residueImage m s)
theorem signed_cylinder_meet (m : Int) (s t : Int → Prop) :
    signedCylinder m (Growth.meet s t) = Growth.meet (signedCylinder m s) (signedCylinder m t) := rfl
theorem signed_cylinder_join (m : Int) (s t : Int → Prop) :
    signedCylinder m (Growth.join s t) = Growth.join (signedCylinder m s) (signedCylinder m t) := rfl
theorem residue_image_join (m : Int) (s t : Int → Prop) :
    residueImage m (Growth.join s t) = Growth.join (residueImage m s) (residueImage m t) :=
  Growth.join_preserved (fun x : Int => x%m) s t
theorem bounded_subset_recovery (m h : Int) (s : Int → Prop)
    (hm : 2*h < m) (hs : ∀ x, s x → -h ≤ x ∧ x ≤ h)
    (x : Int) (hx : -h ≤ x ∧ x ≤ h) :
    saturation m s x ↔ s x := by
  constructor
  · rintro ⟨y,hy,he⟩
    have e := bounded_unique m h y x hm (hs y hy) hx he
    simpa [e] using hy
  · intro h
    exact ⟨x,h,rfl⟩
theorem saturation_adjunction (m : Int) (s t : Int → Prop) :
    Growth.included (residueImage m s) t ↔ Growth.included s (signedCylinder m t) := by
  constructor
  · intro h x hx
    exact h (x%m) ⟨x,hx,rfl⟩
  · intro h y hy
    obtain ⟨x,hx,rfl⟩ := hy
    exact h x hx
#print axioms bounded_subset_recovery
#print axioms saturation_adjunction
end SignalY.AffineSignedResidue

namespace SignalY.AffineSignedResidue
def translate (d : Int) (s : Int → Prop) : Int → Prop := fun x => s (x-d)

theorem residue_translation (m a d : Int) :
    (a+d)%m = (a%m+d%m)%m := Int.add_emod a d m

theorem saturation_translation (m d : Int) (s : Int → Prop) (x : Int) :
    saturation m (translate d s) x ↔ translate d (saturation m s) x := by
  constructor
  · rintro ⟨y,hy,he⟩
    refine ⟨y-d,hy,?_⟩
    change y % m = x % m at he
    change (y-d)%m = (x-d)%m
    rw [Int.sub_emod y d, Int.sub_emod x d, he]
  · rintro ⟨y,hy,he⟩
    refine ⟨y+d,?_,?_⟩
    · change s (y+d-d)
      simpa only [Int.add_sub_cancel] using hy
    · change y % m = (x-d)%m at he
      change (y+d)%m = x%m
      rw [Int.add_emod y d, he, ← Int.add_emod]
      congr 1
      omega

theorem tree_residue_commutes (m a : Int) (t : MovementTree) :
    treeReplay a t % m = (a%m + (flatten t).sum%m)%m := by
  unfold treeReplay
  rw [replay_aggregate, Int.add_emod]

theorem saturation_extensive (m : Int) (s : Int → Prop) :
    Growth.included s (saturation m s) := fun x hx => ⟨x,hx,rfl⟩

theorem saturation_idempotent (m : Int) (s : Int → Prop) :
    saturation m (saturation m s) = saturation m s := by
  funext x
  apply propext
  constructor
  · rintro ⟨y,⟨z,hz,he⟩,hy⟩
    exact ⟨z,hz,he.trans hy⟩
  · intro h
    exact ⟨x,h,rfl⟩
#print axioms saturation_translation
#print axioms tree_residue_commutes
#print axioms saturation_idempotent
end SignalY.AffineSignedResidue

namespace SignalY.AffineSignedResidue
theorem refinement (m n : Int) (h : m ∣ n) (s : Int → Prop) :
    Growth.included (saturation n s) (saturation m s) := by
  intro x hx
  obtain ⟨y,hy,he⟩ := hx
  change y%n = x%n at he
  refine ⟨y,hy,?_⟩
  change y%m = x%m
  have e := congrArg (fun z : Int => z%m) he
  simpa only [Int.emod_emod_of_dvd _ h] using e

theorem saturation_monotone (m : Int) (s t : Int → Prop)
    (h : Growth.included s t) : Growth.included (saturation m s) (saturation m t) := by
  rintro x ⟨y,hy,he⟩
  exact ⟨y,h y hy,he⟩

theorem refinement_compose (m n : Int) (h : m ∣ n) (s : Int → Prop) :
    saturation m (saturation n s) = saturation m s := by
  apply Growth.included_antisymm
  · intro x hx
    have hh := saturation_monotone m (saturation n s) (saturation m s) (refinement m n h s) x hx
    rwa [saturation_idempotent] at hh
  · exact saturation_monotone m s (saturation n s) (saturation_extensive n s)

def limitingClosure (s : Int → Prop) : Int → Prop :=
  fun x => ∀ m : Int, 0 < m → saturation m s x

theorem limiting_translation (d : Int) (s : Int → Prop) (x : Int) :
    limitingClosure (translate d s) x ↔ translate d (limitingClosure s) x := by
  constructor
  · intro h m hm
    exact (saturation_translation m d s x).mp (h m hm)
  · intro h m hm
    exact (saturation_translation m d s x).mpr (h m hm)
#print axioms refinement_compose
#print axioms limiting_translation
end SignalY.AffineSignedResidue

namespace SignalY.AffineSignedResidue
theorem refinement_compose_reverse (m n : Int) (h : m ∣ n) (s : Int → Prop) :
    saturation n (saturation m s) = saturation m s := by
  apply Growth.included_antisymm
  · intro x hx
    have hh := refinement m n h (saturation m s) x hx
    rwa [saturation_idempotent] at hh
  · exact saturation_extensive n (saturation m s)

theorem limiting_extensive (s : Int → Prop) :
    Growth.included s (limitingClosure s) :=
  fun x hx m _ => saturation_extensive m s x hx

theorem limiting_idempotent (s : Int → Prop) :
    limitingClosure (limitingClosure s) = limitingClosure s := by
  apply Growth.included_antisymm
  · intro x hx m hm
    obtain ⟨y,hy,he⟩ := hx m hm
    obtain ⟨z,hz,hzy⟩ := hy m hm
    exact ⟨z,hz,hzy.trans he⟩
  · exact limiting_extensive (limitingClosure s)

theorem limiting_bounded_exact (h : Int) (hh : 0 ≤ h) (s : Int → Prop)
    (hs : ∀ x, s x → -h ≤ x ∧ x ≤ h) :
    limitingClosure s = s := by
  apply Growth.included_antisymm
  · intro x hx
    let k := h + x.natAbs
    have hk : 0 ≤ k := by dsimp [k]; omega
    have hsk : ∀ y, s y → -k ≤ y ∧ y ≤ k := by
      intro y hy
      have e := hs y hy
      dsimp [k]
      omega
    have hxk : -k ≤ x ∧ x ≤ k := by dsimp [k]; omega
    exact (bounded_subset_recovery (2*k+1) k s (by omega) hsk x hxk).mp
      (hx (2*k+1) (by omega))
  · exact limiting_extensive s

#print axioms refinement_compose_reverse
#print axioms limiting_idempotent
#print axioms limiting_bounded_exact
end SignalY.AffineSignedResidue

namespace SignalY.AffineSignedResidue
-- A set is residue-closed when every exterior point has a separating cylinder.
def residueClosed (s : Int → Prop) : Prop :=
  ∀ x, ¬ s x → ∃ m : Int, 0 < m ∧ ¬ saturation m s x

theorem limiting_closed (s : Int → Prop) :
    residueClosed (limitingClosure s) := by
  classical
  intro x hx
  have ex : ∃ m : Int, 0 < m ∧ ¬ saturation m s x := by
    apply Classical.byContradiction
    intro hn
    apply hx
    intro m hm
    exact Classical.byContradiction (fun he => hn ⟨m,hm,he⟩)
  obtain ⟨m,hm,he⟩ := ex
  refine ⟨m,hm,?_⟩
  rintro ⟨y,hy,hyx⟩
  obtain ⟨z,hz,hzy⟩ := hy m hm
  exact he ⟨z,hz,hzy.trans hyx⟩

theorem limiting_exact_iff_closed (s : Int → Prop) :
    limitingClosure s = s ↔ residueClosed s := by
  constructor
  · intro h
    rw [← h]
    exact limiting_closed s
  · intro h
    apply Growth.included_antisymm
    · intro x hx
      classical
      apply Classical.byContradiction
      intro hn
      obtain ⟨m,hm,he⟩ := h x hn
      exact he (hx m hm)
    · exact limiting_extensive s

#print axioms limiting_closed
#print axioms limiting_exact_iff_closed
end SignalY.AffineSignedResidue

namespace SignalY.AffineSignedResidue
-- Construct a combined residue from a Bezout certificate.
def crtCombine (m n u v a b : Int) : Int :=
  a*v*n + b*u*m

theorem crt_left (m n u v a b : Int) (h : u*m+v*n=1) :
    crtCombine m n u v a b % m = a % m := by
  have e : crtCombine m n u v a b = a + (b-a)*u*m := by
    unfold crtCombine
    calc
      a*v*n+b*u*m = a*(u*m+v*n)+(b-a)*u*m := by
        simp only [Int.mul_add, Int.sub_mul]
        simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
        omega
      _ = a+(b-a)*u*m := by rw [h, Int.mul_one]
  rw [e, Int.add_emod]
  simp

theorem crt_right (m n u v a b : Int) (h : u*m+v*n=1) :
    crtCombine m n u v a b % n = b % n := by
  have e : crtCombine m n u v a b = b+(a-b)*v*n := by
    unfold crtCombine
    calc
      a*v*n+b*u*m = b*(u*m+v*n)+(a-b)*v*n := by
        simp only [Int.mul_add, Int.sub_mul]
        simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
        omega
      _ = b+(a-b)*v*n := by rw [h, Int.mul_one]
  rw [e, Int.add_emod]
  simp

#print axioms crt_left
#print axioms crt_right
end SignalY.AffineSignedResidue

namespace SignalY.AffineSignedResidue
theorem crt_unique (m n u v a b : Int) (h : u*m+v*n=1)
    (hm : a%m=b%m) (hn : a%n=b%n) : a%(m*n)=b%(m*n) := by
  have dm : (a-b)%m=0 := by rw [Int.sub_emod,hm]; simp
  have dn : (a-b)%n=0 := by rw [Int.sub_emod,hn]; simp
  have em : a-b=m*((a-b)/m) := by
    have e := Int.emod_add_mul_ediv (a-b) m
    rw [dm] at e
    omega
  have en : a-b=n*((a-b)/n) := by
    have e := Int.emod_add_mul_ediv (a-b) n
    rw [dn] at e
    omega
  have e : a-b=(m*n)*(u*((a-b)/n)+v*((a-b)/m)) := by
    calc
      a-b = (u*m+v*n)*(a-b) := by rw [h,Int.one_mul]
      _ = u*m*(a-b)+v*n*(a-b) := Int.add_mul _ _ _
      _ = u*m*(n*((a-b)/n))+v*n*(m*((a-b)/m)) := by
        conv => lhs; arg 1; arg 2; rw [en]
        conv => lhs; arg 2; arg 2; rw [em]
      _ = _ := by simp only [Int.mul_add]; ac_rfl
  have ez : (a-b)%(m*n)=0 := by rw [e]; simp
  have er : a = b+(a-b) := by omega
  calc
    a%(m*n) = (b+(a-b))%(m*n) := congrArg (fun x : Int => x%(m*n)) er
    _ = b%(m*n) := by rw [Int.add_emod,ez]; simp

theorem crt_signed_roundtrip (m n u v h a : Int)
    (bez : u*m+v*n=1) (hh : 0 ≤ h) (hb : 2*h < m*n)
    (ha : -h ≤ a ∧ a ≤ h) :
    recover (m*n) h (crtCombine m n u v (a%m) (a%n) % (m*n)) = some a := by
  have hl := crt_left m n u v (a%m) (a%n) bez
  have hr := crt_right m n u v (a%m) (a%n) bez
  simp only [Int.emod_emod] at hl hr
  rw [crt_unique m n u v _ a bez hl hr]
  exact recover_roundtrip (m*n) h a hh hb ha
#print axioms crt_unique
#print axioms crt_signed_roundtrip
end SignalY.AffineSignedResidue

namespace SignalY.AffineSignedResidue
def crtStep (m n u v x y : Int) : Int := crtCombine m n u v x y % (m*n)

theorem crt_step_roundtrip (m n u v a x : Int)
    (bez : u*m+v*n=1) (hx : x%m=a%m) :
    crtStep m n u v x (a%n) = a%(m*n) := by
  unfold crtStep
  apply crt_unique m n u v _ a bez
  · rw [crt_left m n u v x (a%n) bez, hx]
  · rw [crt_right m n u v x (a%n) bez, Int.emod_emod]

structure CRTStage where
  modulus : Int
  u : Int
  v : Int

def crtProduct (m : Int) (stages : List CRTStage) : Int :=
  match stages with
  | [] => m
  | s::ss => crtProduct (m*s.modulus) ss

def crtCertified (m : Int) : List CRTStage → Prop
  | [] => True
  | s::ss => s.u*m+s.v*s.modulus=1 ∧ crtCertified (m*s.modulus) ss

def crtFold (m x : Int) : List (CRTStage × Int) → Int
  | [] => x%m
  | (s,y)::ss => crtFold (m*s.modulus) (crtStep m s.modulus s.u s.v x y) ss

theorem crt_fold_roundtrip (stages : List CRTStage) (m x a : Int)
    (hc : crtCertified m stages) (hx : x%m=a%m) :
    crtFold m x (stages.map (fun s => (s,a%s.modulus))) = a%(crtProduct m stages) := by
  induction stages generalizing m x with
  | nil => exact hx
  | cons s ss ih =>
    simp only [crtFold, crtProduct, List.map_cons]
    have hc' : s.u*m+s.v*s.modulus=1 ∧ crtCertified (m*s.modulus) ss := hc
    apply ih _ _ hc'.2
    rw [crt_step_roundtrip m s.modulus s.u s.v a x hc'.1 hx, Int.emod_emod]
#print axioms crt_fold_roundtrip
end SignalY.AffineSignedResidue

namespace SignalY.AffineSignedResidue
theorem locked_crt_pair {A B : Type} {root : Tracework.Rel A B} {n k : Nat}
    (s : SignalY.ThreeLatticeSequence.LockedState A B root (k+n))
    (stages : List CRTStage) (m ha hr a b : Int)
    (hc : crtCertified m stages)
    (hha : 0 ≤ ha) (hhr : 0 ≤ hr)
    (hma : 2*ha < crtProduct m stages) (hmr : 2*hr < crtProduct m stages)
    (hA : -ha ≤ a ∧ a ≤ ha) (hR : -hr ≤ b-a ∧ b-a ≤ hr) :
    (SignalY.ThreeLatticeSequence.advance s).relation = root ∧
    recoverPair (crtProduct m stages) ha hr
      (crtFold m (a%m) (stages.map (fun t => (t,a%t.modulus))))
      (crtFold m ((b-a)%m) (stages.map (fun t => (t,(b-a)%t.modulus)))) = some (a,b) := by
  rw [crt_fold_roundtrip stages m (a%m) a hc (Int.emod_emod _ _),
      crt_fold_roundtrip stages m ((b-a)%m) (b-a) hc (Int.emod_emod _ _)]
  exact locked_pair_roundtrip s (crtProduct m stages) ha hr a b hha hhr hma hmr hA hR
#print axioms locked_crt_pair
end SignalY.AffineSignedResidue

namespace SignalY.AffineSignedResidue
-- The coefficient invariant of the Rust extended Euclidean loop.
theorem bezout_step (m n a b u v s t q : Int)
    (ha : a=u*m+v*n) (hb : b=s*m+t*n) :
    b=s*m+t*n ∧ a-q*b=(u-q*s)*m+(v-q*t)*n := by
  refine ⟨hb,?_⟩
  rw [ha,hb]
  simp only [Int.mul_add, Int.sub_mul]
  simp only [Int.mul_left_comm, Int.mul_comm]
  omega

theorem bezout_exit (m n a u v : Int)
    (ha : a=u*m+v*n) (h : a=1) : u*m+v*n=1 := by omega
#print axioms bezout_step
#print axioms bezout_exit
end SignalY.AffineSignedResidue

namespace SignalY.AffineSignedResidue
theorem bezout_decreases (a b : Int) (hb : 0 < b) :
    0 ≤ a-(a/b)*b ∧ a-(a/b)*b < b := by
  have e := Int.emod_add_ediv_mul a b
  have hl := Int.emod_nonneg a (by omega : b ≠ 0)
  have hu := Int.emod_lt_of_pos a hb
  omega

theorem bezout_initial (m n : Int) :
    m=1*m+0*n ∧ n=0*m+1*n := by simp

theorem bezout_certified_step (m n a b u v s t : Int)
    (ha : a=u*m+v*n) (hb : b=s*m+t*n) (hp : 0 < b) :
    b=s*m+t*n ∧
    a-(a/b)*b=(u-(a/b)*s)*m+(v-(a/b)*t)*n ∧
    0 ≤ a-(a/b)*b ∧ a-(a/b)*b < b := by
  have h := bezout_step m n a b u v s t (a/b) ha hb
  exact ⟨h.1,h.2,bezout_decreases a b hp⟩
#print axioms bezout_certified_step
end SignalY.AffineSignedResidue

namespace SignalY.AffineSignedResidue
theorem bezout_gcd_step (a b : Int) :
    Int.gcd b (a-(a/b)*b) = Int.gcd a b := by
  rw [Int.gcd_sub_mul_right_right, Int.gcd_comm]

theorem bezout_complete_exit (m n a : Int) (ha : 0 ≤ a)
    (hg : Int.gcd a 0 = Int.gcd m n) :
    a = 1 ↔ Int.gcd m n = 1 := by
  rw [Int.gcd_zero] at hg
  omega

#print axioms bezout_gcd_step
#print axioms bezout_complete_exit
end SignalY.AffineSignedResidue

namespace SignalY.AffineSignedResidue
-- Unbounded integer model of the existing Rust coefficient loop.
def bezoutLoop (a b u v s t : Int) : Int × Int × Int :=
  if hb : 0 < b then
    bezoutLoop b (a-(a/b)*b) s t (u-(a/b)*s) (v-(a/b)*t)
  else (a,u,v)
termination_by b.toNat
decreasing_by
  have hd := bezout_decreases a b hb
  omega

theorem bezoutLoop_contract (m n a b u v s t : Int)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hA : a=u*m+v*n) (hB : b=s*m+t*n) :
    let (g,x,y) := bezoutLoop a b u v s t
    g=x*m+y*n ∧ 0 ≤ g ∧ Int.gcd g 0=Int.gcd a b := by
  by_cases hp : 0 < b
  · rw [bezoutLoop, dif_pos hp]
    have hs := bezout_certified_step m n a b u v s t hA hB hp
    have ih := bezoutLoop_contract m n b (a-(a/b)*b) s t
      (u-(a/b)*s) (v-(a/b)*t) hb hs.2.2.1 hs.1 hs.2.1
    rw [bezout_gcd_step a b] at ih
    exact ih
  · rw [bezoutLoop, dif_neg hp]
    have hz : b=0 := by omega
    exact ⟨hA,ha,by rw [hz]⟩
termination_by b.toNat
decreasing_by
  have hd := bezout_decreases a b hp
  omega
#print axioms bezoutLoop_contract
end SignalY.AffineSignedResidue

namespace SignalY.AffineSignedResidue
def automaticStage (m n : Int) : CRTStage :=
  let (_,u,v) := bezoutLoop m n 1 0 0 1
  ⟨n,u,v⟩

theorem automaticStage_valid (m n : Int) (hm : 0 ≤ m) (hn : 0 ≤ n)
    (hc : Int.gcd m n = 1) :
    (automaticStage m n).u*m+(automaticStage m n).v*n=1 := by
  have h := bezoutLoop_contract m n m n 1 0 0 1 hm hn
    (bezout_initial m n).1 (bezout_initial m n).2
  unfold automaticStage
  generalize bezoutLoop m n 1 0 0 1 = z at h ⊢
  obtain ⟨g,u,v⟩ := z
  change g=u*m+v*n ∧ 0 ≤ g ∧ Int.gcd g 0=Int.gcd m n at h
  change u*m+v*n=1
  have hg := (bezout_complete_exit m n g h.2.1 h.2.2).mpr hc
  omega

theorem automaticStage_roundtrip (m n a : Int) (hm : 0 ≤ m) (hn : 0 ≤ n)
    (hc : Int.gcd m n = 1) :
    crtStep m n (automaticStage m n).u (automaticStage m n).v (a%m) (a%n)
      = a%(m*n) :=
  crt_step_roundtrip m n _ _ a (a%m) (automaticStage_valid m n hm hn hc)
    (Int.emod_emod _ _)
#print axioms automaticStage_valid
#print axioms automaticStage_roundtrip
end SignalY.AffineSignedResidue

namespace SignalY.AffineSignedResidue
def automaticStages (m : Int) : List Int → List CRTStage
  | [] => []
  | n::ns => automaticStage m n :: automaticStages (m*n) ns

def coprimeChain (m : Int) : List Int → Prop
  | [] => True
  | n::ns => 0 ≤ m ∧ 0 ≤ n ∧ Int.gcd m n = 1 ∧ coprimeChain (m*n) ns

theorem automaticStages_certified (ns : List Int) (m : Int)
    (h : coprimeChain m ns) : crtCertified m (automaticStages m ns) := by
  induction ns generalizing m with
  | nil => trivial
  | cons n ns ih =>
    have hh : 0 ≤ m ∧ 0 ≤ n ∧ Int.gcd m n = 1 ∧ coprimeChain (m*n) ns := h
    change (automaticStage m n).u*m+(automaticStage m n).v*n=1 ∧
      crtCertified (m*n) (automaticStages (m*n) ns)
    exact ⟨automaticStage_valid m n hh.1 hh.2.1 hh.2.2.1, ih _ hh.2.2.2⟩

theorem locked_automatic_crt_pair {A B : Type} {root : Tracework.Rel A B} {k j : Nat}
    (s : SignalY.ThreeLatticeSequence.LockedState A B root (k+j))
    (ns : List Int) (m ha hr a b : Int) (hc : coprimeChain m ns)
    (hha : 0 ≤ ha) (hhr : 0 ≤ hr)
    (hma : 2*ha < crtProduct m (automaticStages m ns))
    (hmr : 2*hr < crtProduct m (automaticStages m ns))
    (hA : -ha ≤ a ∧ a ≤ ha) (hR : -hr ≤ b-a ∧ b-a ≤ hr) :
    (SignalY.ThreeLatticeSequence.advance s).relation = root ∧
    recoverPair (crtProduct m (automaticStages m ns)) ha hr
      (crtFold m (a%m) ((automaticStages m ns).map (fun t => (t,a%t.modulus))))
      (crtFold m ((b-a)%m) ((automaticStages m ns).map (fun t => (t,(b-a)%t.modulus)))) = some (a,b) :=
  locked_crt_pair s (automaticStages m ns) m ha hr a b
    (automaticStages_certified ns m hc) hha hhr hma hmr hA hR
#print axioms automaticStages_certified
#print axioms locked_automatic_crt_pair
end SignalY.AffineSignedResidue

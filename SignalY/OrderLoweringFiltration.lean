import SignalY.InvisibleEndomorphisms
import SignalY.FlagCompatiblePrivateAlignment

/-! The order-lowering filtration of §7.323.3. -/
namespace SignalY.OrderLoweringFiltration
open SignalY.AffineSections SignalY.NestedAffineFibers SignalY.PrimarySocleObservation
open SignalY.PrimaryHeightFiltration SignalY.FlagCompatiblePrivateAlignment
open SignalY.InvisibleEndomorphisms SignalY.SocleAutomorphismLift
open scoped SignalY.AffineSections

variable {G : Type u} [Carrier G]

def Killed (p h : Nat) (x : G) := steps p h x = Carrier.z
def KillsLevel (p k : Nat) (f : Observation G G) := ∀ x, Killed p k x → f.map x = Carrier.z

theorem killed_mono {p a b : Nat} {x : G} (le : a ≤ b)
    (h : Killed p a x) : Killed p b x := by
  unfold Killed at *
  rw [show b = b-a+a by omega, steps_add,h,steps_zero]

theorem level_one (p : Nat) (f : Observation G G) : KillsLevel p 1 f ↔ Invisible p f := Iff.rfl

theorem lowering_iff (p k : Nat) (f : Observation G G) :
    KillsLevel p k f ↔ ∀ h x, Killed p h x → Killed p (h-k) (f.map x) := by
  constructor
  · intro hk h x hx
    by_cases le : k ≤ h
    · have he : Killed p k (steps p (h-k) x) := by
        unfold Killed at *
        rw [← steps_add,show k+(h-k)=h by omega]
        exact hx
      unfold Killed
      rw [← map_steps]
      exact hk _ he
    · rw [hk x (killed_mono (by omega) hx)]
      exact steps_zero _ _
  · intro h x hx
    simpa [Killed,steps] using h k x hx

theorem descending {p i j : Nat} {f : Observation G G} (le : i ≤ j)
    (hf : KillsLevel p j f) : KillsLevel p i f := fun x h => hf x (killed_mono le h)

theorem product_level {p i j : Nat} {f g : Observation G G}
    (hf : KillsLevel p i f) (hg : KillsLevel p j g) : KillsLevel p (i+j) (compEnd f g) := by
  intro x hx
  apply hf
  have h := (lowering_iff p j g).1 hg _ x hx
  simpa [show i+j-j=i by omega] using h

theorem add_level {p k : Nat} {f g : Observation G G}
    (hf : KillsLevel p k f) (hg : KillsLevel p k g) :
    KillsLevel p k (addEnd f g) := by
  intro x hx
  change f.map x ⋆ₐ g.map x = _
  rw [hf x hx,hg x hx,Carrier.rightZero]

theorem diff_level {p k : Nat} {f g : Observation G G}
    (hf : KillsLevel p k f) (hg : KillsLevel p k g) :
    KillsLevel p k (diffEnd f g) := by
  intro x hx
  change diff (f.map x) (g.map x) = _
  rw [hf x hx,hg x hx,diff_refl]

def scalarEnd (n : Nat) (f : Observation G G) : Observation G G :=
  match n with
  | 0 => ⟨fun _ => Carrier.z,rfl,fun _ _ => (Carrier.rightZero _).symm⟩
  | n+1 => addEnd (scalarEnd n f) f

theorem scalarEnd_map (n : Nat) (f : Observation G G) (x : G) :
    (scalarEnd n f).map x = multiple n (f.map x) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (fun y => y ⋆ₐ f.map x) ih

theorem scalar_next {p k : Nat} {f : Observation G G} (hf : KillsLevel p k f) :
    KillsLevel p (k+1) (scalarEnd p f) := by
  intro x hx
  have h := (lowering_iff p k f).1 hf (k+1) x hx
  rw [scalarEnd_map]
  simpa [show k+1-k=1 by omega,Killed,steps] using h

def ident : Observation G G := ⟨id,rfl,fun _ _ => rfl⟩
def endPow (f : Observation G G) : Nat → Observation G G
  | 0 => ident
  | n+1 => compEnd f (endPow f n)

theorem power_level {p : Nat} {f : Observation G G} (hf : KillsLevel p 1 f) (n : Nat) :
    KillsLevel p n (endPow f n) := by
  induction n with
  | zero => exact fun _ h => h
  | succ n ih => simpa [endPow,Nat.add_comm] using product_level hf ih

def endProduct : List (Observation G G) → Observation G G
  | [] => ident
  | f :: fs => compEnd f (endProduct fs)

theorem mixed_product_level (p : Nat) (fs : List (Observation G G))
    (each : ∀ f ∈ fs, KillsLevel p 1 f) : KillsLevel p fs.length (endProduct fs) := by
  induction fs with
  | nil => exact fun _ hx => hx
  | cons f fs ih =>
    simpa [endProduct,Nat.add_comm] using
      product_level (each f (by simp)) (ih (fun g hg => each g (by simp [hg])))

theorem mixed_uniform_exponent (p q : Nat) (e : Fin q → Nat) (hp : 0 < p)
    (a : Nat) (ha : ∀ i, e i+1 ≤ a) :
    letI := productCarrier p q e hp
    ∀ x : PrimaryProduct p q e, Killed p a x := by
  letI := productCarrier p q e hp
  intro x
  funext i
  apply Fin.ext
  change (steps p a x i).val = 0
  rw [product_steps]
  exact Nat.mod_eq_zero_of_dvd
    (Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow p (ha i)) _)

theorem mixed_nilpotent (p q : Nat) (e : Fin q → Nat) (hp : 0 < p)
    (a : Nat) (ha : ∀ i, e i+1 ≤ a) :
    letI := productCarrier p q e hp
    ∀ f : Observation (PrimaryProduct p q e) (PrimaryProduct p q e),
      (KillsLevel p a f → ∀ x, f.map x = Carrier.z) ∧
      (KillsLevel p 1 f → ∀ x, (endPow f a).map x = Carrier.z) := by
  letI := productCarrier p q e hp
  intro f
  exact ⟨fun hf x => hf x (mixed_uniform_exponent p q e hp a ha x),
    fun hf x => power_level hf a x (mixed_uniform_exponent p q e hp a ha x)⟩

def levelColumn (b k : Nat) := b-k
def LevelEntries {p q : Nat} {e : Fin q → Nat} (k : Nat) (c : Entries p q e) :=
    ∀ i j, p^(e i+1) ∣ (c i j).val*p^(levelColumn (e j+1) k)

theorem killed_coordinate (p q : Nat) (hp : 0 < p) (e : Fin q → Nat)
    (k : Nat) (x : PrimaryProduct p q e) :
    letI := productCarrier p q e hp
    Killed p k x ↔ ∀ j, p^(levelColumn (e j+1) k) ∣ (x j).val := by
  letI := productCarrier p q e hp
  have eq (j : Fin q) : (steps p k x j).val = 0 ↔
      p^(levelColumn (e j+1) k) ∣ (x j).val := by
    rw [product_steps,Nat.mul_comm,← Nat.dvd_iff_mod_eq_zero]
    exact power_annihilation_iff p (e j+1) k (x j).val hp
  exact ⟨fun h j => (eq j).1 (congrArg (fun y : PrimaryProduct p q e => (y j).val) h),
    fun h => funext (fun j => Fin.ext ((eq j).2 (h j)))⟩

theorem level_entries_valid {p q : Nat} {e : Fin q → Nat} {k : Nat} {c : Entries p q e}
    (h : LevelEntries k c) : Valid c := by
  intro i j
  obtain ⟨n,hn⟩ := Nat.pow_dvd_pow p (show levelColumn (e j+1) k ≤ e j+1 by
    unfold levelColumn; omega)
  rw [hn,← Nat.mul_assoc]
  exact Nat.dvd_mul_right_of_dvd (h i j) _

theorem level_iff_matrix (p q : Nat) (hp : 0 < p) (e : Fin q → Nat)
    (k : Nat) (c : Entries p q e) (valid : Valid c) :
    letI := productCarrier p q e hp
    KillsLevel p k (matrixObservation p q e hp c valid) ↔ LevelEntries k c := by
  letI := productCarrier p q e hp
  constructor
  · intro h i j
    let x : PrimaryProduct p q e := fun l => ⟨(if l=j then p^(levelColumn (e l+1) k) else 0)
      % p^(e l+1), Nat.mod_lt _ (Nat.pow_pos hp)⟩
    have hx : Killed p k x := (killed_coordinate p q hp e k x).2 (fun l => by
      change _ ∣ (if l=j then _ else 0) % _
      apply (Nat.dvd_mod_iff (Nat.pow_dvd_pow p (by unfold levelColumn; omega))).2
      by_cases he : l=j <;> simp [he])
    have hz := congrArg (fun y : PrimaryProduct p q e => (y i).val) (h x hx)
    change rowSum (List.finRange q) (fun l => (c i l).val*(x l).val) % p^(e i+1) = 0 at hz
    rw [rowSum_mod _ _ _ (fun l => if l=j then (c i l).val*p^(levelColumn (e l+1) k) else 0),
      rowSum_unit] at hz
    · exact Nat.dvd_of_mod_eq_zero hz
    · intro l _
      dsimp [x]
      by_cases he : l=j
      · simp only [he,ite_true]
        exact mul_wrapped (valid i j)
      · simp [he]
  · intro h x hx
    funext i
    apply Fin.ext
    change rowSum (List.finRange q) (fun j => (c i j).val*(x j).val) % p^(e i+1) = 0
    rw [rowSum_mod _ _ _ (fun _ => 0),rowSum_zero]
    · exact Nat.zero_mod _
    · simp
    · intro j _
      obtain ⟨t,ht⟩ := (killed_coordinate p q hp e k x).1 hx j
      rw [ht,← Nat.mul_assoc,Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_right_of_dvd (h i j) _),Nat.zero_mod]

def levelBudget {q : Nat} (e : Fin q → Nat) (k : Nat) :=
  sumDepth (fun i => sumDepth (fun j => freeDigits (e i+1) (levelColumn (e j+1) k)))

abbrev LevelParameters (p q : Nat) (e : Fin q → Nat) (k : Nat) :=
  (i j : Fin q) → Fin (p^(freeDigits (e i+1) (levelColumn (e j+1) k)))

def levelCountCodec (p q : Nat) (e : Fin q → Nat) (hp : 0 < p) (k : Nat) :
    FiniteCodec (LevelParameters p q e k) (p^(levelBudget e k)) := by
  let inn (i : Fin q) := powerCodec p hp q (fun j => freeDigits (e i+1) (levelColumn (e j+1) k))
  let out := powerCodec p hp q (fun i => sumDepth (fun j => freeDigits (e i+1) (levelColumn (e j+1) k)))
  refine ⟨fun x => out.encode (fun i => (inn i).encode (x i)),
    fun r i => (inn i).decode (out.decode r i),?_,?_⟩
  · intro x
    funext i
    rw [out.left,(inn i).left]
  · intro r
    have h : (fun i => (inn i).encode ((inn i).decode (out.decode r i))) = out.decode r := by
      funext i
      exact (inn i).right _
    exact (congrArg out.encode h).trans (out.right r)

def encodeLevelEntries (p q : Nat) (e : Fin q → Nat) (hp : 0 < p) (k : Nat)
    (x : LevelParameters p q e k) : Entries p q e :=
  fun i j => encodeEntry p (e i+1) (levelColumn (e j+1) k) hp (x i j)

theorem level_entries_exact (p q : Nat) (e : Fin q → Nat) (hp : 0 < p)
    (k : Nat) (c : Entries p q e) :
    LevelEntries k c ↔ ∃ x, encodeLevelEntries p q e hp k x = c ∧
      ∀ y, encodeLevelEntries p q e hp k y = c → y = x := by
  constructor
  · intro h
    have hh (i j : Fin q) := (invisible_entry_unique p (e i+1)
      (levelColumn (e j+1) k) hp (c i j)).1 (h i j)
    let x (i j : Fin q) := Classical.choose (hh i j)
    have spec (i j : Fin q) := Classical.choose_spec (hh i j)
    refine ⟨x,funext (fun i => funext (fun j => (spec i j).1)),?_⟩
    intro y hy
    funext i j
    exact (spec i j).2 _ (congrFun (congrFun hy i) j)
  · rintro ⟨x,rfl,_⟩ i j
    apply (power_annihilation_iff p (e i+1) (levelColumn (e j+1) k) _ hp).2
    exact Nat.dvd_mul_right _ _

#print axioms lowering_iff
#print axioms product_level
#print axioms scalar_next
#print axioms mixed_nilpotent
#print axioms mixed_product_level
#print axioms level_iff_matrix
#print axioms level_entries_exact
#print axioms levelCountCodec
end SignalY.OrderLoweringFiltration

import SignalY.PrimaryHeightFiltration
import SignalY.PrivateTerminalDirections

/-! §7.323.1: explicit mixed-exponent lifts of the socle automorphism flag. -/
namespace SignalY.SocleAutomorphismLift
open SignalY.AffineSections SignalY.PrimarySocleObservation SignalY.PrimaryHeightFiltration
open scoped SignalY.AffineSections

abbrev Digits (p q : Nat) := Fin q → Fin p
abbrev DigitMatrix (p q : Nat) := Fin q → Fin q → Fin p

def rowSum {I : Type u} (xs : List I) (f : I → Nat) := (xs.map f).sum

theorem rowSum_add {I : Type u} (xs : List I) (f g : I → Nat) :
    rowSum xs (fun i => f i + g i) = rowSum xs f + rowSum xs g := by
  induction xs with
  | nil => rfl
  | cons i is ih => simp only [rowSum,List.map_cons,List.sum_cons] at *; omega

theorem rowSum_mul {I : Type u} (xs : List I) (c : Nat) (f : I → Nat) :
    rowSum xs (fun i => c * f i) = c * rowSum xs f := by
  induction xs with
  | nil => simp [rowSum]
  | cons i is ih => simp only [rowSum,List.map_cons,List.sum_cons] at *; rw [ih,Nat.mul_add]

theorem rowSum_mod {I : Type u} (xs : List I) (n : Nat) (f g : I → Nat)
    (h : ∀ i ∈ xs, f i % n = g i % n) :
    rowSum xs f % n = rowSum xs g % n := by
  induction xs with
  | nil => rfl
  | cons i is ih =>
    simp only [rowSum,List.map_cons,List.sum_cons] at *
    rw [Nat.add_mod (f i),Nat.add_mod (g i),h i (by simp), ih (fun j hj => h j (by simp [hj]))]

theorem rowSum_zero {I : Type u} (xs : List I) (f : I → Nat)
    (h : ∀ i ∈ xs, f i = 0) : rowSum xs f = 0 := by
  induction xs with
  | nil => rfl
  | cons i is ih =>
    simp only [rowSum,List.map_cons,List.sum_cons] at *
    rw [h i (by simp),ih (fun j hj => h j (by simp [hj]))]

def digitAction (p q : Nat) (hp : 0 < p) (M : DigitMatrix p q) (d : Digits p q) :
    Digits p q := fun i =>
  ⟨rowSum (List.finRange q) (fun j => (M i j).val*(d j).val)%p,Nat.mod_lt _ hp⟩

def Triangular {p q : Nat} (e : Fin q → Nat) (M : DigitMatrix p q) :=
  ∀ i j, e i < e j → (M i j).val = 0

def LevelDigits {p q : Nat} (e : Fin q → Nat) (h : Nat) (d : Digits p q) :=
  ∀ i : Fin q, e i < h → (d i).val = 0

def FlagMatrix {p q : Nat} (hp : 0 < p) (e : Fin q → Nat) (M : DigitMatrix p q) :=
  ∀ h d, LevelDigits e h d → LevelDigits e h (digitAction p q hp M d)

theorem rowSum_unit (q : Nat) (j : Fin q) (f : Fin q → Nat) :
    rowSum (List.finRange q) (fun k => if k = j then f k else 0) = f j := by
  have general (xs : List (Fin q)) (nd : xs.Nodup) :
      rowSum xs (fun k => if k = j then f k else 0) = if j ∈ xs then f j else 0 := by
    induction xs with
    | nil => rfl
    | cons v vs ih =>
      have hnd := List.nodup_cons.mp nd
      change (if v = j then f v else 0) + rowSum vs (fun k => if k = j then f k else 0) = _
      rw [ih hnd.2]
      by_cases hv : v = j
      · subst v
        simp [hnd.1]
      · simp [hv,Ne.symm hv]
  rw [general _ (List.nodup_finRange _),ite_eq_left (List.mem_finRange _)]

theorem flag_iff_triangular (p q : Nat) (hp : 1 < p) (e : Fin q → Nat) (M : DigitMatrix p q) :
    FlagMatrix (Nat.zero_lt_of_lt hp) e M ↔ Triangular e M := by
  constructor
  · intro pres i j ne
    let d : Digits p q := fun k => if k=j then ⟨1,hp⟩ else ⟨0,Nat.zero_lt_of_lt hp⟩
    have good : LevelDigits e (e j) d := by
      intro k hk
      have hn : k ≠ j := fun eq => (Nat.lt_irrefl _) (eq ▸ hk)
      simp [d,hn]
    have h := pres (e j) d good i ne
    change rowSum (List.finRange q) (fun k => (M i k).val*(d k).val)%p = 0 at h
    have r : (fun k => (M i k).val*(d k).val) = fun k => if k=j then (M i k).val else 0 := by
      funext k
      by_cases eq : k=j <;> simp [d,eq]
    rwa [r,rowSum_unit,Nat.mod_eq_of_lt (M i j).isLt] at h
  · intro ht h d hd i hi
    change rowSum (List.finRange q) (fun j => (M i j).val*(d j).val)%p = 0
    rw [rowSum_zero]
    · exact Nat.zero_mod _
    · intro j _
      by_cases hj : e j < h
      · rw [hd j hj,Nat.mul_zero]
      · rw [ht i j (by omega),Nat.zero_mul]

def liftedCoefficient {p q : Nat} (e : Fin q → Nat) (M : DigitMatrix p q)
    (i j : Fin q) : Nat :=
  if e j ≤ e i then p^(e i-e j)*(M i j).val else 0

theorem coefficient_well_defined {p q : Nat} (e : Fin q → Nat) (M : DigitMatrix p q)
    (i j : Fin q) : p^(e i+1) ∣ liftedCoefficient e M i j * p^(e j+1) := by
  by_cases h : e j ≤ e i
  · rw [liftedCoefficient,ite_eq_left h]
    have eq : p^(e i-e j) * (M i j).val * p^(e j+1) =
        p^(e i+1) * (M i j).val := by
      rw [Nat.mul_assoc, Nat.mul_comm (M i j).val _, ← Nat.mul_assoc,
        ← Nat.pow_add, show e i-e j+(e j+1) = e i+1 by omega]
    rw [eq]
    exact Nat.dvd_mul_right _ _
  · simp [liftedCoefficient,h]

theorem lifted_terminal_coefficient {p q : Nat} (e : Fin q → Nat) (M : DigitMatrix p q)
    (tri : Triangular e M) (i j : Fin q) :
    liftedCoefficient e M i j * p^(e j) = p^(e i) * (M i j).val := by
  by_cases h : e j ≤ e i
  · rw [liftedCoefficient,ite_eq_left h,Nat.mul_assoc,Nat.mul_comm (M i j).val _,
      ← Nat.mul_assoc, ← Nat.pow_add,show e i-e j+e j=e i by omega]
  · simp [liftedCoefficient,h,tri i j (by omega)]

theorem mul_wrapped {m n c x : Nat} (h : m ∣ c*n) :
    c*(x%n)%m = c*x%m := by
  have eq : c*x = c*(x%n)+(c*n)*(x/n) := by
    rw [Nat.mul_assoc,← Nat.mul_add,Nat.mod_add_div]
  conv => rhs; rw [eq]
  have d : m ∣ (c*n)*(x/n) := Nat.dvd_mul_right_of_dvd h _
  rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd d, Nat.add_zero, Nat.mod_mod]

def liftAction (p q : Nat) (e : Fin q → Nat) (hp : 0 < p) (M : DigitMatrix p q)
    (x : PrimaryProduct p q e) : PrimaryProduct p q e :=
  fun i => ⟨rowSum (List.finRange q) (fun j => liftedCoefficient e M i j*(x j).val)
    % p^(e i+1),Nat.mod_lt _ (Nat.pow_pos hp)⟩

def liftObservation (p q : Nat) (e : Fin q → Nat) (hp : 0 < p) (M : DigitMatrix p q) :
    letI := productCarrier p q e hp
    Observation (PrimaryProduct p q e) (PrimaryProduct p q e) := by
  letI := productCarrier p q e hp
  refine ⟨liftAction p q e hp M,?_,?_⟩
  · funext i
    apply Fin.ext
    change rowSum (List.finRange q) (fun j => liftedCoefficient e M i j*0) % p^(e i+1) = 0
    rw [rowSum_zero]
    · exact Nat.zero_mod _
    · simp
  · intro a b
    funext i
    apply Fin.ext
    let n := p^(e i+1)
    let c := liftedCoefficient e M i
    let s (x : PrimaryProduct p q e) := rowSum (List.finRange q) (fun j => c j*(x j).val)
    change rowSum (List.finRange q) (fun j => c j*(((a j).val+(b j).val)%p^(e j+1)))%n =
      (s a % n + s b % n) % n
    rw [Nat.mod_add_mod,Nat.add_mod_mod]
    have h := rowSum_mod (List.finRange q) n
      (fun j => c j*(((a j).val+(b j).val)%p^(e j+1)))
      (fun j => c j*(a j).val+c j*(b j).val)
      (fun j _ => by rw [mul_wrapped (coefficient_well_defined e M i j),Nat.mul_add])
    rwa [rowSum_add] at h

theorem lift_on_digits (p q : Nat) (e : Fin q → Nat) (hp : 0 < p) (M : DigitMatrix p q)
    (tri : Triangular e M) (d : Digits p q) :
    liftAction p q e hp M (mixedDigits p q e hp d) =
      mixedDigits p q e hp (digitAction p q hp M d) := by
  funext i
  apply Fin.ext
  change rowSum (List.finRange q) (fun j => liftedCoefficient e M i j*(p^(e j)*(d j).val))
    % p^(e i+1) = p^(e i)*(rowSum (List.finRange q) (fun j => (M i j).val*(d j).val)%p)
  have eq : (fun j => liftedCoefficient e M i j*(p^(e j)*(d j).val)) =
      fun j => p^(e i)*((M i j).val*(d j).val) := by
    funext j
    rw [← Nat.mul_assoc,lifted_terminal_coefficient e M tri,Nat.mul_assoc]
  rw [eq,rowSum_mul,Nat.pow_succ,Nat.mul_mod_mul_left]

private theorem dependent_fin_has_cover (q : Nat) (size : Fin q → Nat) :
    ∃ l : List ((i : Fin q) → Fin (size i)), ∀ x, x ∈ l := by
  induction q with
  | zero =>
    refine ⟨[fun i => Fin.elim0 i],?_⟩
    intro x
    apply List.mem_singleton.mpr
    funext i
    exact Fin.elim0 i
  | succ q ih =>
    obtain ⟨tl,htl⟩ := ih (fun i => size i.succ)
    refine ⟨(List.finRange (size 0)).flatMap
      (fun a => tl.map (fun tail => Fin.cases a tail)),?_⟩
    intro x
    apply List.mem_flatMap.mpr
    refine ⟨x 0,List.mem_finRange _,?_⟩
    apply List.mem_map.mpr
    refine ⟨fun i => x i.succ,htl _,?_⟩
    funext i
    refine Fin.cases ?_ (fun _ => ?_) i <;> rfl

private theorem unique_cover {X : Type u} (l : List X) :
    ∃ s : List X, s.Nodup ∧ ∀ x, x ∈ s ↔ x ∈ l := by
  classical
  induction l with
  | nil => exact ⟨[],by simp,fun _ => Iff.rfl⟩
  | cons x xs ih =>
    obtain ⟨s,nd,cv⟩ := ih
    by_cases h : x ∈ s
    · refine ⟨s,nd,fun z => ?_⟩
      rw [List.mem_cons,← cv]
      exact ⟨Or.inr,fun hz => hz.elim (fun e => e.symm ▸ h) id⟩
    · exact ⟨x :: s,List.nodup_cons.mpr ⟨h,nd⟩,fun z => by simp only [List.mem_cons,cv]⟩

private theorem finite_injective_surjective {X : Type u} (l : List X)
    (cover : ∀ x, x ∈ l) (f : X → X) (inj : Function.Injective f) :
    Function.Surjective f := by
  classical
  letI : DecidableEq X := fun a b => Classical.propDecidable (a=b)
  obtain ⟨s,nd,eq⟩ := unique_cover l
  have all x := (eq x).2 (cover x)
  intro y
  apply Classical.byContradiction
  intro fail
  have clean : (s.map f).Nodup := List.pairwise_map.mpr
    (nd.imp (fun {a b} ne he => ne (inj he)))
  have incl : s.map f ⊆ s.erase y := by
    intro z hm
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hm
    exact (List.mem_erase_of_ne (fun e => fail ⟨x,e⟩)).2 (all _)
  have len := clean.length_le_of_subset incl
  rw [List.length_map,List.length_erase_of_mem (all _)] at len
  have pos : 0 < s.length := List.length_pos_of_mem (all y)
  omega

theorem primary_injective_surjective (p q : Nat) (e : Fin q → Nat)
    (f : PrimaryProduct p q e → PrimaryProduct p q e) (inj : Function.Injective f) :
    Function.Surjective f := by
  obtain ⟨l,h⟩ := dependent_fin_has_cover q (fun i => p^(e i+1))
  exact finite_injective_surjective l h f inj

def AutoActs (p q : Nat) (e : Fin q → Nat) (hp : 0 < p) (M : DigitMatrix p q) : Prop :=
  letI := productCarrier p q e hp
  ∃ f : Observation (PrimaryProduct p q e) (PrimaryProduct p q e),
    Function.Injective f.map ∧ Function.Surjective f.map ∧
    ∀ d, f.map (mixedDigits p q e hp d) = mixedDigits p q e hp (digitAction p q hp M d)

/-- Exact image of restriction in terminal digit matrices. The reverse
implication supplies the concrete, coefficient-by-coefficient lift. -/
theorem socle_image_iff (p q : Nat) (hp : 1 < p) (e : Fin q → Nat) (M : DigitMatrix p q) :
    AutoActs p q e (Nat.zero_lt_of_lt hp) M ↔
    Function.Injective (digitAction p q (Nat.zero_lt_of_lt hp) M) ∧
      FlagMatrix (Nat.zero_lt_of_lt hp) e M := by
  have hpos := Nat.zero_lt_of_lt hp
  letI := productCarrier p q e hpos
  constructor
  · rintro ⟨f,inj,_,acts⟩
    constructor
    · intro d b eq
      have hi := (mixed_observation_is_faithful_iff p q e hpos f).1 inj
      apply hi
      change f.map (mixedDigits p q e hpos d) = f.map (mixedDigits p q e hpos b)
      rw [acts,acts,eq]
    · intro h d hd
      have hh := (mixed_digits_height p q e hpos h d).2 hd
      have himage := height_preserved f p h hh
      rw [acts] at himage
      exact (mixed_digits_height p q e hpos h _).1 himage
  · rintro ⟨inj,flag⟩
    let f := liftObservation p q e hpos M
    have acts (d : Digits p q) :
        f.map (mixedDigits p q e hpos d) = mixedDigits p q e hpos (digitAction p q hpos M d) :=
      lift_on_digits p q e hpos M ((flag_iff_triangular p q hp e M).1 flag) d
    have hfi : Function.Injective f.map := by
      apply (mixed_observation_is_faithful_iff p q e hpos f).2
      intro a b he
      change f.map (mixedDigits p q e hpos a) = f.map (mixedDigits p q e hpos b) at he
      rw [acts,acts] at he
      apply inj
      have ds := (mixed_digits_height p q e hpos 0 (digitAction p q hpos M b)).2
        (fun j hj => (Nat.not_lt_zero _ hj).elim)
      obtain ⟨c,_,_,uni⟩ := (mixed_height_digits_unique p q e hpos 0 _).1 ds
      exact (uni _ he).trans (uni _ rfl).symm
    exact ⟨f,hfi,primary_injective_surjective p q e f.map hfi,acts⟩

/-- Two automorphisms agree on the socle exactly when the second is the
first composed on the right with an automorphism fixing the socle. -/
theorem same_socle_action_iff_kernel_coset {G : Type u} [Carrier G]
    (p : Nat) (f g : Observation G G)
    (fi : Function.Injective f.map)
    (fs : Function.Surjective f.map)
    (gi : Function.Injective g.map)
    (gs : Function.Surjective g.map) :
    (∀ x, Socle p x → f.map x = g.map x) ↔
      ∃ k : Observation G G, Function.Injective k.map ∧ Function.Surjective k.map ∧
        (∀ x, Socle p x → k.map x = x) ∧ ∀ x, f.map (k.map x) = g.map x := by
  constructor
  · intro agree
    let pull (x : G) := Classical.choose (fs (g.map x))
    have act (x : G) : f.map (pull x) = g.map x := Classical.choose_spec (fs (g.map x))
    let k : Observation G G :=
      ⟨pull,fi (by rw [act,g.mapZero,f.mapZero]),
        fun a b => fi (by rw [act,f.mapAdd,act,act,g.mapAdd])⟩
    refine ⟨k,?_,?_,?_,act⟩
    · intro a b he
      exact gi ((act a).symm.trans ((congrArg f.map he).trans (act b)))
    · intro y
      obtain ⟨x,hx⟩ := gs (f.map y)
      exact ⟨x,fi ((act x).trans hx)⟩
    · intro x hx
      exact fi ((act x).trans (agree x hx).symm)
  · rintro ⟨k,_,_,fix,comp⟩ x hx
    rw [← comp,fix x hx]

open SignalY.PrivateTerminalDirections

theorem map_bundle {G D : Type u} [Carrier G] [Carrier D] {I : Type v}
    (f : Observation G D) (w : I → G) (xs : List I) :
    f.map (addBundle w xs) = addBundle (fun j => f.map (w j)) xs := by
  induction xs with
  | nil => exact f.mapZero
  | cons j js ih => simp only [addBundle,f.mapAdd,ih]

theorem bundle_value (p q : Nat) (hp : 0 < p) (e : Fin q → Nat)
    (x : Fin q → PrimaryProduct p q e) (xs : List (Fin q)) (i : Fin q) :
    letI := productCarrier p q e hp
    (addBundle x xs i).val = rowSum xs (fun j => (x j i).val) % p^(e i+1) := by
  letI := productCarrier p q e hp
  induction xs with
  | nil => change 0 = 0 % _; simp
  | cons j js ih =>
    change ((x j i).val + (addBundle x js i).val) % _ =
      ((x j i).val + rowSum js (fun k => (x k i).val)) % _
    rw [ih,Nat.add_mod_mod]

def coordUnit (p q : Nat) (hp : 1 < p) (j : Fin q) : Digits p q :=
  fun i => if i=j then ⟨1,hp⟩ else ⟨0,Nat.zero_lt_of_lt hp⟩

theorem every_observation_has_terminal_matrix (p q : Nat) (hp : 1 < p) (e : Fin q → Nat) :
    letI := productCarrier p q e (Nat.zero_lt_of_lt hp)
    ∀ f : Observation (PrimaryProduct p q e) (PrimaryProduct p q e),
      ∃ M : DigitMatrix p q, Triangular e M ∧
        ∀ d, f.map (mixedDigits p q e (Nat.zero_lt_of_lt hp) d) =
          mixedDigits p q e (Nat.zero_lt_of_lt hp)
            (digitAction p q (Nat.zero_lt_of_lt hp) M d) := by
  have hpos := Nat.zero_lt_of_lt hp
  letI := productCarrier p q e hpos
  intro f
  let unit (j : Fin q) := mixedDigits p q e hpos (coordUnit p q hp j)
  have hu (j : Fin q) : Height p (e j) (unit j) := by
    apply (mixed_digits_height p q e hpos (e j) _).2
    intro i hi
    have ne : i ≠ j := fun eq => (Nat.lt_irrefl _) (eq ▸ hi)
    simp [coordUnit,ne]
  have hr (j : Fin q) := (mixed_height_digits_unique p q e hpos (e j) _).1
    (height_preserved f p (e j) (hu j))
  let col (j : Fin q) := Classical.choose (hr j)
  have props (j : Fin q) := Classical.choose_spec (hr j)
  let M : DigitMatrix p q := fun i j => col j i
  refine ⟨M,fun i j hij => (props j).2.1 i hij,?_⟩
  intro d
  let xs := List.finRange q
  have hy : addBundle (fun j => multiple (d j).val (unit j)) xs =
      mixedDigits p q e hpos d := by
    funext i
    apply Fin.ext
    change (addBundle (fun j => multiple (d j).val (unit j)) xs i).val = p^(e i)*(d i).val
    rw [bundle_value]
    have hm : p^(e i)*(d i).val < p^(e i+1) := by
      rw [Nat.pow_succ]
      exact Nat.mul_lt_mul_of_pos_left (d i).isLt (Nat.pow_pos hpos)
    rw [← Nat.mod_eq_of_lt hm]
    have term : (fun j => (d j).val*(unit j i).val) =
        fun j => if j=i then p^(e i)*(d j).val else 0 := by
      funext j
      change (d j).val*(p^(e i)*(coordUnit p q hp j i).val) = _
      by_cases eq : j=i
      · subst j
        simp [coordUnit,Nat.mul_comm]
      · simp [coordUnit,eq,Ne.symm eq]
    calc
      _ = rowSum xs (fun j => (d j).val*(unit j i).val) % p^(e i+1) :=
        rowSum_mod xs _ _ _ (fun j _ => by rw [product_multiple,Nat.mod_mod])
      _ = _ := by rw [term]; unfold xs; rw [rowSum_unit]
  rw [← hy,map_bundle]
  funext i
  apply Fin.ext
  rw [bundle_value]
  change rowSum xs (fun j => (f.map (multiple (d j).val (unit j)) i).val) % p^(e i+1) =
    p^(e i) * (rowSum xs (fun j => (M i j).val*(d j).val)%p)
  calc
    _ = rowSum xs (fun j => p^(e i)*((M i j).val*(d j).val)) % p^(e i+1) := by
      apply rowSum_mod
      intro j _
      rw [map_multiple,product_multiple,(props j).1.symm,Nat.mod_mod]
      change ((d j).val*(p^(e i)*(M i j).val))%_ = _
      rw [← Nat.mul_assoc,Nat.mul_comm (d j).val _,Nat.mul_assoc,Nat.mul_comm (d j).val _]
    _ = _ := by rw [rowSum_mul,Nat.pow_succ,Nat.mul_mod_mul_left]


#print axioms every_observation_has_terminal_matrix
#print axioms flag_iff_triangular
#print axioms lift_on_digits
#print axioms primary_injective_surjective
#print axioms socle_image_iff
#print axioms same_socle_action_iff_kernel_coset

end SignalY.SocleAutomorphismLift

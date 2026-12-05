import SignalY.GlobalAffineFiber
import SignalY.SimultaneousSmithRecovery

/-! §7.321.2: pairwise agreement can coexist with a globally empty fiber.
Over a field, elimination of one generator at a time constructs a separating
row. A supplied Smith reduction instead gives failed divisibility/zero rows. -/
namespace SignalY.LinearInconsistency
open Lean.Grind

section Field
variable {K : Type u} [Field K]

abbrev Vec (K : Type u) (m : Nat) := Fin m → K

def zeroVec {m : Nat} : Vec K m := fun _ => 0

def lin {m : Nat} (a : K) (x y : Vec K m) : Vec K m := fun i => a*x i + y i

def eval : {m : Nat} → Vec K m → Vec K m → K
  | 0, _, _ => 0
  | n+1, ell, x => ell 0 * x 0 + eval (m:=n) (fun i => ell i.succ) (fun i => x i.succ)

theorem eval_zero {m : Nat} (ell : Vec K m) : eval ell zeroVec = 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [eval, zeroVec]
    have h := ih (fun i => ell i.succ)
    change eval (fun i => ell i.succ) (fun _ => 0) = 0 at h
    rw [h]
    grind

theorem eval_comm {m : Nat} (ell x : Vec K m) : eval ell x = eval x ell := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [eval]
    rw [ih]
    grind

theorem eval_lin {m : Nat} (ell x y : Vec K m) (a : K) :
    eval ell (lin a x y) = a * eval ell x + eval ell y := by
  induction m with
  | zero => simp only [eval]; grind
  | succ m ih =>
    simp only [eval]
    have h := ih (fun i => ell i.succ) (fun i => x i.succ) (fun i => y i.succ)
    rw [show (fun i : Fin m => lin a x y i.succ) =
       lin a (fun i : Fin m => x i.succ) (fun i : Fin m => y i.succ) from rfl, h]
    change ell 0 * (a*x 0+y 0) + _ = _
    grind

def basis {m : Nat} (i : Fin m) : Vec K m := fun j => if j=i then 1 else 0

theorem eval_basis {m : Nat} (i : Fin m) (x : Vec K m) : eval (basis i) x = x i := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · have he : (fun j : Fin m => (basis (0 : Fin (m+1)) : Vec K (m+1)) j.succ) = zeroVec := by
        funext j
        simp [basis, zeroVec, Fin.succ_ne_zero]
      simp only [eval, he, eval_comm (zeroVec : Vec K m), eval_zero]
      simp [basis, Semiring.one_mul, Semiring.add_zero]
    · have he : (fun k : Fin m => (basis j.succ : Vec K (m+1)) k.succ) = basis j := by
        funext k
        simp [basis]
      simp only [eval, he, ih]
      have hn : (0 : Fin (m+1)) ≠ j.succ := Ne.symm (Fin.succ_ne_zero j)
      simp [basis, hn, Semiring.zero_mul, AddCommMonoid.zero_add]

/-- The columns span exactly the compatible right-hand sides. -/
def Span {m : Nat} : List (Vec K m) → Vec K m → Prop
  | [], x => x = zeroVec
  | v::vs, x => ∃ a y, Span vs y ∧ x = lin a v y

theorem span_of_column {m : Nat} (vs : List (Vec K m)) {v : Vec K m}
    (hm : v ∈ vs) : Span vs v := by
  have hzero (xs : List (Vec K m)) : Span xs zeroVec := by
    induction xs with
    | nil => rfl
    | cons x ys ih =>
      refine ⟨0,zeroVec,ih,?_⟩
      funext i
      simp [lin, Semiring.zero_mul, AddCommMonoid.zero_add]
  induction vs with
  | nil => simp at hm
  | cons x xs ih =>
    rcases List.mem_cons.mp hm with hv | htail
    · subst v
      refine ⟨1,zeroVec,hzero xs,?_⟩
      funext i
      simp [lin, zeroVec, Semiring.one_mul, Semiring.add_zero]
    · refine ⟨0,v,ih htail,?_⟩
      funext i
      simp [lin, Semiring.zero_mul, AddCommMonoid.zero_add]

theorem span_annihilated {m : Nat} (ell y : Vec K m) (vs : List (Vec K m))
    (hz : ∀ v ∈ vs, eval ell v = 0) (hy : Span vs y) : eval ell y = 0 := by
  induction vs generalizing y with
  | nil =>
    change y = zeroVec at hy
    rw [hy, eval_zero]
  | cons v vs ih =>
    obtain ⟨a,x,hx,rfl⟩ := hy
    rw [eval_lin, hz v (by simp), ih x (fun t ht => hz t (by simp [ht])) hx]
    grind

private theorem span_map {m : Nat} (P : Vec K m → Vec K m)
    (hz : P zeroVec = zeroVec) (hl : ∀ a x y, P (lin a x y) = lin a (P x) (P y))
    (vs : List (Vec K m)) (z : Vec K m) :
    Span (vs.map P) z ↔ ∃ x, Span vs x ∧ P x = z := by
  induction vs generalizing z with
  | nil =>
    change (z = zeroVec) ↔ ∃ x, x = zeroVec ∧ P x = z
    simp [hz, eq_comm]
  | cons v vs ih =>
    change (∃ a y, Span (vs.map P) y ∧ z = lin a (P v) y) ↔
      ∃ x, (∃ a y, Span vs y ∧ x = lin a v y) ∧ P x = z
    constructor
    · rintro ⟨a,y,hy,rfl⟩
      obtain ⟨x,hx,rfl⟩ := (ih y).mp hy
      exact ⟨lin a v x,⟨a,x,hx,rfl⟩,hl _ _ _⟩
    · rintro ⟨_,⟨a,x,hx,rfl⟩,rfl⟩
      exact ⟨a,P x,(ih _).mpr ⟨x,hx,rfl⟩,hl _ _ _⟩

private def projectAway {m : Nat} (v : Vec K m) (i : Fin m) (x : Vec K m) : Vec K m :=
  fun j => x j - (x i * (v i)⁻¹) * v j

private theorem project_zero {m : Nat} (v : Vec K m) (i : Fin m) :
    projectAway v i zeroVec = zeroVec := by
  funext j
  simp only [projectAway, zeroVec]
  grind

private theorem project_lin {m : Nat} (v : Vec K m) (i : Fin m)
    (a : K) (x y : Vec K m) :
    projectAway v i (lin a x y) = lin a (projectAway v i x) (projectAway v i y) := by
  funext j
  simp only [projectAway, lin]
  grind

private theorem project_pivot {m : Nat} (v : Vec K m) (i : Fin m) (hi : v i ≠ 0) :
    projectAway v i v = zeroVec := by
  funext j
  simp only [projectAway, zeroVec, Field.mul_inv_cancel hi]
  grind

private theorem projected_equal {m : Nat} (v : Vec K m) (i : Fin m) (x y : Vec K m)
    (h : projectAway v i x = projectAway v i y) :
    x = lin ((x i - y i)*(v i)⁻¹) v y := by
  funext j
  have hj := congrFun h j
  simp only [projectAway] at hj
  simp only [lin]
  grind

private def pullRow {m : Nat} (v : Vec K m) (i : Fin m) (ell : Vec K m) : Vec K m :=
  lin (-((v i)⁻¹ * eval ell v)) (basis i) ell

private theorem pull_eval {m : Nat} (v : Vec K m) (i : Fin m) (ell x : Vec K m) :
    eval (pullRow v i ell) x = eval ell (projectAway v i x) := by
  have hp : projectAway v i x = lin (-(x i * (v i)⁻¹)) v x := by
    funext j
    simp only [projectAway, lin]
    grind
  rw [hp, eval_lin, eval_comm (pullRow v i ell) x]
  unfold pullRow
  rw [eval_lin, eval_comm x (basis i), eval_basis, eval_comm x ell]
  grind

private theorem separate {m : Nat} (vs : List (Vec K m)) (b : Vec K m)
    (h : ¬ Span vs b) : ∃ ell : Vec K m, (∀ v ∈ vs, eval ell v = 0) ∧ eval ell b ≠ 0 := by
  classical
  cases vs with
  | nil =>
    have hp : ∃ i, b i ≠ 0 := by
      apply Classical.byContradiction
      intro no
      apply h
      funext i
      exact Classical.byContradiction (fun ne => no ⟨i,ne⟩)
    obtain ⟨i,hi⟩ := hp
    exact ⟨basis i,by simp,by simpa [eval_basis] using hi⟩
  | cons v vs =>
    by_cases pivot : ∃ i, v i ≠ 0
    · obtain ⟨i,hi⟩ := pivot
      let P := projectAway v i
      have hP : ¬ Span (vs.map P) (P b) := by
        intro hb
        obtain ⟨y,hy,hey⟩ := (span_map P (project_zero v i) (project_lin v i) vs (P b)).mp hb
        exact h ⟨(b i-y i)*(v i)⁻¹,y,hy,projected_equal v i b y hey.symm⟩
      obtain ⟨ell,ha,hb⟩ := separate (vs.map P) (P b) hP
      refine ⟨pullRow v i ell, ?_, ?_⟩
      · intro x hx
        rw [pull_eval]
        rcases List.mem_cons.mp hx with he | ht
        · subst x
          rw [project_pivot v i hi, eval_zero]
        · exact ha (P x) (List.mem_map.mpr ⟨x,ht,rfl⟩)
      · simpa only [pull_eval] using hb
    · have hz : v = zeroVec := by
        funext i
        exact Classical.byContradiction (fun ne => pivot ⟨i,ne⟩)
      have ht : ¬ Span vs b := by
        intro hb
        apply h
        refine ⟨0,b,hb,?_⟩
        funext i
        simp [lin, Semiring.zero_mul, AddCommMonoid.zero_add]
      obtain ⟨ell,ha,hb⟩ := separate vs b ht
      exact ⟨ell,fun x hx => (List.mem_cons.mp hx).elim
        (fun he => by rw [he,hz,eval_zero]) (ha x),hb⟩
termination_by vs.length
decreasing_by all_goals (simp_wf; simp_all)

theorem linear_inconsistent_iff_certificate {m : Nat} (columns : List (Vec K m)) (b : Vec K m) :
    (¬ Span columns b) ↔ ∃ ell : Vec K m,
      (∀ col ∈ columns, eval ell col = 0) ∧ eval ell b ≠ 0 := by
  exact ⟨separate columns b, fun ⟨ell,hell,hb⟩ hs =>
    hb (span_annihilated ell b columns hell hs)⟩

/-- Column action Mx: the coefficient carrier is tied to exactly these columns. -/
def columnAction {m : Nat} : (columns : List (Vec K m)) → (Fin columns.length → K) → Vec K m
  | [], _ => zeroVec
  | v::vs, coeff => lin (coeff 0) v (columnAction vs (fun j => coeff j.succ))

theorem column_image_iff_span {m : Nat} (columns : List (Vec K m)) (b : Vec K m) :
    (∃ coeff, columnAction columns coeff = b) ↔ Span columns b := by
  induction columns generalizing b with
  | nil =>
    change (∃ _ : Fin 0 → K, zeroVec = b) ↔ b = zeroVec
    exact ⟨fun ⟨_,h⟩ => h.symm, fun h => ⟨Fin.elim0,h.symm⟩⟩
  | cons v vs ih =>
    constructor
    · rintro ⟨coeff,rfl⟩
      exact ⟨coeff 0, columnAction vs (fun j => coeff j.succ),
        (ih _).mp ⟨_,rfl⟩, rfl⟩
    · rintro ⟨r,y,hy,rfl⟩
      obtain ⟨coeff,h⟩ := (ih y).mpr hy
      refine ⟨Fin.cases r coeff,?_⟩
      change lin r v (columnAction vs coeff) = lin r v y
      rw [h]

theorem matrix_inconsistent_iff_row {m : Nat} (columns : List (Vec K m)) (b : Vec K m) :
    (¬ ∃ coeff, columnAction columns coeff = b) ↔ ∃ ell : Vec K m,
      (∀ col ∈ columns, eval ell col = 0) ∧ eval ell b ≠ 0 := by
  rw [column_image_iff_span]
  exact linear_inconsistent_iff_certificate columns b

end Field
section BinaryPairwise

def binaryObs (i : Fin 3) (x : Bool × Bool) : Bool :=
  if i = 0 then x.1 else if i = 1 then x.2 else xor x.1 x.2

def binaryTarget (i : Fin 3) : Bool := i == 2

theorem binary_every_pair_feasible (i j : Fin 3) :
    ∃ x, binaryObs i x = binaryTarget i ∧ binaryObs j x = binaryTarget j := by
  have hi : i=0 ∨ i=1 ∨ i=2 := by omega
  have hj : j=0 ∨ j=1 ∨ j=2 := by omega
  rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;>
    first | exact ⟨(false,false),by decide⟩ | exact ⟨(false,true),by decide⟩ |
      exact ⟨(true,false),by decide⟩

theorem binary_no_common_witness :
    ¬ ∃ x, ∀ i, binaryObs i x = binaryTarget i := by
  rintro ⟨x,h⟩
  have h0 : x.1 = false := h 0
  have h1 : x.2 = false := h 1
  have h2 : xor x.1 x.2 = true := h 2
  rw [h0,h1] at h2
  contradiction

theorem binary_separator_vanishes (x : Bool × Bool) :
    xor (xor (binaryObs 0 x) (binaryObs 1 x)) (binaryObs 2 x) = false := by
  change xor (xor x.1 x.2) (xor x.1 x.2) = false
  exact Bool.xor_self _

theorem binary_separator_detects :
    xor (xor (binaryTarget 0) (binaryTarget 1)) (binaryTarget 2) = true := rfl
end BinaryPairwise

section Smith
open SimultaneousSmithRecovery

/-- A recorded failed row in a verified reduction is an exact rejection. -/
def FailedRow {p e t z : Nat} (v : Fin t → Nat) (b : Coordinates p e t z) : Prop :=
  (∃ i, ¬ NestedResidueProjection.modulus p (v i) ∣ (b.1 i).val) ∨
  (∃ j, (b.2 j).val ≠ 0)

theorem smith_inconsistent_iff_failed_row {p e t free z : Nat} (hp : 0 < p)
    (d : Vector p e t) {X Y : Type} {M : X → Y}
    (cert : Certificate (f:=free) (z:=z) hp d M)
    (v : Fin t → Nat) (hs : Stamped d v) (b : Y) :
    (¬ ∃ x, M x = b) ↔ FailedRow v (cert.row.forward b) := by
  rw [original_admission hp d cert v hs b]
  constructor
  · intro h
    apply Classical.byContradiction
    intro no
    apply h
    exact ⟨fun i => Classical.byContradiction (fun hi => no (Or.inl ⟨i,hi⟩)),
      fun j => Classical.byContradiction (fun hj => no (Or.inr ⟨j,hj⟩))⟩
  · intro h ha
    rcases h with ⟨i,hi⟩ | ⟨j,hj⟩
    · exact hi (ha.1 i)
    · exact hj (ha.2 j)
end Smith

#print axioms matrix_inconsistent_iff_row
#print axioms binary_every_pair_feasible
#print axioms binary_no_common_witness
#print axioms smith_inconsistent_iff_failed_row
end SignalY.LinearInconsistency

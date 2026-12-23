import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.Abel

/-! A kernel chosen from actual translation invariance, rather than
an arbitrary subspace in a sumset, has complete quotient fibers.
The residual quotient is exact and aperiodic. -/
namespace Green50PeriodKernel
open scoped Pointwise
local notation "K" => ZMod 2
local instance : Fact (Nat.Prime 2) := ⟨by decide⟩
variable {n : ℕ}
local notation "X" => Fin n → K

theorem add_self_zero (x : X) : x+x=0 := by
  ext i
  change x i+x i=0
  rw [← two_mul]
  have h : (2:K)=0 := by decide
  rw [h,zero_mul]

/-- The largest direction subspace preserving the whole set. -/
def periods (S : Set X) : Submodule K X where
  carrier := {w | ∀ x, x∈S ↔ x+w∈S}
  zero_mem' := by intro x; simp
  add_mem' := by
    intro a b ha hb x
    exact (ha x).trans (by simpa [add_assoc] using hb (x+a))
  smul_mem' := by
    intro c a ha
    have hc : ∀ c : K, c=0∨c=1 := by decide
    rcases hc c with rfl|rfl
    · intro x; simp
    · simpa using ha

theorem period_in_set {S : Set X} (h0 : 0∈S) :
    ∀ w∈periods S,w∈S := by
  intro w hw
  have h := hw 0
  simpa using h.mp h0

/-- Periods survive adding a further set, with both directions of
membership preserved by the order-two translation. -/
theorem periods_add_le (S T : Set X) : periods S≤periods (S+T) := by
  intro w hw x
  have forward (y : X) (hy : y∈S+T) : y+w∈S+T := by
    obtain ⟨a,ha,b,hb,rfl⟩ := Set.mem_add.mp hy
    exact Set.mem_add.mpr ⟨a+w,(hw a).mp ha,b,hb,by abel⟩
  refine ⟨forward x,?_⟩
  intro hx
  have hh := forward (x+w) hx
  rwa [add_assoc,add_self_zero,add_zero] at hh

/-- Quotient readings and original membership are equivalent,
provided the entire kernel is a period space. -/
theorem exact_fiber (S : Set X) (W : Submodule K X)
    (hW : W≤periods S) (x : X) :
    W.mkQ x∈W.mkQ '' S ↔ x∈S := by
  constructor
  · rintro ⟨y,hy,hq⟩
    have hdiff : x-y∈W := (Submodule.Quotient.eq W).mp hq.symm
    have hh := (hW hdiff) y
    have he : y+(x-y)=x := by abel
    exact he ▸ hh.mp hy
  · exact fun hx=>⟨x,hx,rfl⟩

/-- No residual nonzero direction preserves the quotient image if
the kernel was chosen as the full period space. -/
theorem quotient_aperiodic (S : Set X)
    (t : X ⧸ periods S)
    (h : ∀ y, y∈(periods S).mkQ '' S ↔ y+t∈(periods S).mkQ '' S) :
    t=0 := by
  let W := periods S
  obtain ⟨a,ha⟩ := W.mkQ_surjective t
  have hp : a∈periods S := by
    intro x
    have hh := h (W.mkQ x)
    change W.mkQ x∈W.mkQ '' S ↔ W.mkQ x+t∈W.mkQ '' S at hh
    rw [← ha,← map_add] at hh
    exact (exact_fiber S W (le_refl _) x).symm.trans
      (hh.trans (exact_fiber S W (le_refl _) (x+a)))
  rw [← ha]
  have hk : a∈LinearMap.ker W.mkQ := by
    rw [Submodule.ker_mkQ]
    exact hp
  exact LinearMap.mem_ker.mp hk

section Image
variable {Y : Type*} [AddCommGroup Y] [Module K Y]

theorem image_add (q : X →ₗ[K] Y) (S T : Set X) :
    q '' (S+T)=q '' S + q '' T := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨a,ha,b,hb,rfl⟩ := Set.mem_add.mp hx
    exact Set.mem_add.mpr ⟨q a,⟨a,ha,rfl⟩,q b,⟨b,hb,rfl⟩,(map_add q a b).symm⟩
  · intro hy
    obtain ⟨u,⟨a,ha,rfl⟩,v,⟨b,hb,rfl⟩,rfl⟩ := Set.mem_add.mp hy
    exact ⟨a+b,Set.mem_add.mpr ⟨a,ha,b,hb,rfl⟩,map_add q a b⟩

theorem image_multiple (q : X →ₗ[K] Y) (S : Set X) (m : ℕ) :
    q '' (m • S)=m • (q '' S) := by
  induction m with
  | zero => simp; rfl
  | succ m ih => rw [succ_nsmul,succ_nsmul,image_add,ih]
end Image

theorem zero_in_eight {A : Set X} (hA : A.Nonempty) : (0:X)∈8 • A := by
  obtain ⟨a,ha⟩ := hA
  have h2 : (0:X)∈2 • A := by
    rw [two_nsmul]
    exact Set.mem_add.mpr ⟨a,ha,a,ha,add_self_zero a⟩
  have h4 : (0:X)∈4 • A := by
    have hh := Set.add_mem_add h2 h2
    rw [zero_add,← add_nsmul] at hh
    exact hh
  have hh := Set.add_mem_add h4 h4
  rw [zero_add,← add_nsmul] at hh
  exact hh

/-- The actual period space of 8A lies in 8A and all fibers in 10A
are complete along it. Thus quotienting loses no membership at all. -/
theorem exact_tenfold (A : Set X) (hA : A.Nonempty) :
    let W := periods (8 • A)
    (∀ w∈W,w∈8 • A) ∧
    ∀ x : X, x∈10 • A ↔ W.mkQ x∈10 • (W.mkQ '' A) := by
  let W := periods (8 • A)
  have hW : W≤periods (10 • A) := by
    change periods (8 • A)≤periods (10 • A)
    have hh := periods_add_le (8 • A) (2 • A)
    rwa [← add_nsmul] at hh
  refine ⟨period_in_set (zero_in_eight hA),?_⟩
  intro x
  have hh := exact_fiber (10 • A) W hW x
  rw [image_multiple] at hh
  exact hh.symm

/-- The period kernels of the partial sumsets are nested. -/
theorem nested_periods (A : Set X) (k m : ℕ) :
    periods (k • A)≤periods ((k+m) • A) := by
  rw [add_nsmul]
  exact periods_add_le _ _

/-- Quotient by the full period space of the chosen sumset. The
period-free residual is exactly the corresponding multiple of
the original projected set. -/
theorem exact_multiple (A : Set X) (m : ℕ) (x : X) :
    let W := periods (m • A)
    x∈m • A ↔ W.mkQ x∈m • (W.mkQ '' A) := by
  let W := periods (m • A)
  have hh := exact_fiber (m • A) W (le_refl _) x
  rw [image_multiple] at hh
  exact hh.symm

theorem periods_univ : periods (Set.univ : Set X)=⊤ := by
  ext x
  simp [periods]

#print axioms nested_periods
#print axioms exact_multiple
#print axioms periods_univ
#print axioms add_self_zero
#print axioms period_in_set
#print axioms periods_add_le
#print axioms exact_fiber
#print axioms quotient_aperiodic
#print axioms image_multiple
#print axioms zero_in_eight
#print axioms exact_tenfold
end Green50PeriodKernel

import Green50QuotientLift
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Finset.Max

/-! An obstruction to obtaining logarithmic codimension by treating the
doubled quotient as an arbitrary dense binary set. Hamming weight is
coordinate-dependent; the argument bounds every affine flat contained
in the ball, including translated and non-coordinate flats. -/
namespace Green50HammingObstruction
open scoped Pointwise
open Finset Module
local notation "K" => ZMod 2
local instance : Fact (Nat.Prime 2) := ⟨by decide⟩
variable {n : ℕ}
local notation "X" => Fin n → K

def support (x : X) : Finset (Fin n) :=
  Finset.univ.filter (fun i => x i≠0)

def weight (x : X) : ℕ := (support x).card

def ball (r : ℕ) : Finset X :=
  Finset.univ.filter (fun x=>weight x≤r)

theorem weight_add_le (x y : X) : weight (x+y)≤weight x+weight y := by
  have hs : support (x+y)⊆support x ∪ support y := by
    intro i hi
    simp only [support,mem_filter,mem_univ,true_and,Pi.add_apply,mem_union] at *
    by_contra! h
    exact hi (by simp [h.1,h.2])
  exact (card_le_card hs).trans (card_union_le (support x) (support y))

/-- A maximal-support point of an affine flat has enough nonzero
coordinates to determine every direction. Otherwise moving by an
unseen nonzero direction would strictly enlarge that support. -/
theorem flat_weight_bound (W : Submodule K X) (a : X) (r : ℕ)
    (h : ∀ w : W,weight (a+(w:X))≤r) : finrank K W≤r := by
  classical
  let : Fintype W := Fintype.ofFinite _
  obtain ⟨w,hw,hmax⟩ := Finset.exists_max_image (Finset.univ : Finset W)
    (fun w=>weight (a+(w:X))) ⟨0,mem_univ _⟩
  let x := a+(w:X)
  let S := support x
  let f : W →ₗ[K] (↥S → K) :=
    { toFun := fun d i => (d:X) i
      map_add' := by intro d e; rfl
      map_smul' := by intro c d; rfl }
  have hinj : Function.Injective f := by
    intro y z he
    by_contra hn
    let d : W := y-z
    have hd : d≠0 := sub_ne_zero.mpr hn
    have hzero (i : Fin n) (hi : i∈support x) : (d:X) i=0 := by
      have hh := congrFun he ⟨i,hi⟩
      change (y:X) i=(z:X) i at hh
      change (y:X) i-(z:X) i=0
      rw [hh,sub_self]
    have hsub : support x⊆support (x+(d:X)) := by
      intro i hi
      have hi' : x i≠0 := (mem_filter.mp hi).2
      apply mem_filter.mpr
      refine ⟨mem_univ _,?_⟩
      change x i+(d:X) i≠0
      rw [hzero i hi,add_zero]
      exact hi'
    have hd' : (d:X)≠0 := fun hz=>hd (Subtype.ext hz)
    have hex : ∃ i : Fin n,(d:X) i≠0 := by
      by_contra! hzero'
      exact hd' (funext hzero')
    obtain ⟨i,hi⟩ := hex
    have hnS : i∉support x := fun hm=>hi (hzero i hm)
    have hx0 : x i=0 := by
      by_contra hnz
      exact hnS (mem_filter.mpr ⟨mem_univ _,hnz⟩)
    have hnew : i∈support (x+(d:X)) := by
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      change x i+(d:X) i≠0
      rwa [hx0,zero_add]
    have hss : support x⊂support (x+(d:X)) :=
      Finset.ssubset_iff_subset_ne.mpr ⟨hsub,fun heq=>hnS (heq.symm ▸ hnew)⟩
    have hlt : weight x<weight (x+(d:X)) := card_lt_card hss
    have hmax' : weight (a+((w+d:W):X))≤weight (a+(w:X)) :=
      hmax (w+d) (mem_univ _)
    have heq : a+((w+d:W):X)=x+(d:X) := by change a+((w:X)+(d:X))=_; unfold x; abel
    rw [heq] at hmax'
    exact (not_lt_of_ge hmax') hlt
  have hdim := LinearMap.finrank_le_finrank_of_injective (f:=f) hinj
  simp at hdim
  exact hdim.trans (h w)

/-- Every affine flat contained in the doubled radius-r Hamming ball
has dimension at most 2r. No choice of a non-coordinate direction
or change of the affine anchor escapes the bound. -/
theorem doubled_ball_flat_bound (r : ℕ) (W : Submodule K X) (a : X)
    (h : ∀ w : W,a+(w:X)∈2 • ball r) : finrank K W≤2*r := by
  apply flat_weight_bound W a
  intro w
  have hw := h w
  rw [two_nsmul] at hw
  obtain ⟨x,hx,y,hy,he⟩ := Finset.mem_add.mp hw
  have hx' : weight x≤r := (mem_filter.mp hx).2
  have hy' : weight y≤r := (mem_filter.mp hy).2
  rw [← he]
  exact (weight_add_le x y).trans (by omega)

theorem doubled_ball_codimension (r : ℕ) (W : Submodule K X) (a : X)
    (h : ∀ w : W,a+(w:X)∈2 • ball r) :
    n-2*r≤finrank K (X ⧸ W) := by
  have hdim := doubled_ball_flat_bound r W a h
  have htotal := W.finrank_quotient_add_finrank
  simp at htotal
  omega

/-- The doubled Hamming ball is exactly the radius-doubled ball:
partition the true support, not a projection of it. -/
theorem doubled_ball_exact (r : ℕ) : 2 • (ball r : Finset X)=ball (2*r) := by
  classical
  ext x
  constructor
  · intro hx
    rw [two_nsmul] at hx
    obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_add.mp hx
    have ha' := (mem_filter.mp ha).2
    have hb' := (mem_filter.mp hb).2
    exact mem_filter.mpr ⟨mem_univ _,(weight_add_le a b).trans (by omega)⟩
  · intro hx
    have hx' : weight x≤2*r := (mem_filter.mp hx).2
    obtain ⟨S,hS,hcard⟩ := Finset.exists_subset_card_eq
      (s:=support x) (min_le_left (weight x) r)
    let a : X := fun i=>if i∈S then x i else 0
    let b : X := fun i=>if i∈S then 0 else x i
    have ha : support a=S := by
      ext i
      simp only [support,mem_filter,mem_univ,true_and,a]
      by_cases hi : i∈S
      · have hn := (mem_filter.mp (hS hi)).2
        simp [hi,hn]
      · simp [hi]
    have hb : support b=support x \ S := by
      ext i
      simp only [support,mem_filter,mem_univ,true_and,b,mem_sdiff]
      by_cases hi : i∈S <;> simp [hi]
    have ha' : weight a≤r := by
      unfold weight
      rw [ha,hcard]
      exact min_le_right _ _
    have hb' : weight b≤r := by
      unfold weight
      rw [hb,card_sdiff_of_subset hS,hcard]
      change weight x-min (weight x) r≤r
      omega
    have he : a+b=x := by
      ext i
      change (if i∈S then x i else 0)+(if i∈S then 0 else x i)=x i
      by_cases hi : i∈S <;> simp [hi]
    rw [two_nsmul]
    exact Finset.mem_add.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,ha'⟩,
      b,mem_filter.mpr ⟨mem_univ _,hb'⟩,he⟩

/-- The same obstruction to twofold doubling can disappear completely
after just two further summands. -/
theorem fourfold_ball_full (r : ℕ) (h : n≤4*r) : 4 • (ball r : Finset X)=univ := by
  have he : 4 • (ball r : Finset X)=ball (2*(2*r)) := by
    calc
      _ = 2 • (2 • (ball r : Finset X)) := by rw [← mul_nsmul]
      _ = 2 • ball (2*r) := by rw [doubled_ball_exact]
      _ = _ := doubled_ball_exact _
  rw [he]
  apply eq_univ_of_forall
  intro x
  have hw : weight x≤n := by
    unfold weight
    simpa using (card_le_univ (s:=support x))
  apply mem_filter.mpr
  exact ⟨mem_univ _,by omega⟩

#print axioms doubled_ball_exact
#print axioms fourfold_ball_full
#print axioms weight_add_le
#print axioms flat_weight_bound
#print axioms doubled_ball_flat_bound
#print axioms doubled_ball_codimension
end Green50HammingObstruction

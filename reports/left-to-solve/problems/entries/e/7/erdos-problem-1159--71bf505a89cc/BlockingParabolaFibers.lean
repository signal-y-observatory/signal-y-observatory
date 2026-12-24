import Mathlib.Algebra.CharP.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! A field-plane test for Erdős 1159. Read the original graph
points (x,x²+t) by y-a*x. The fibers retain the original x addresses.
This concerns characteristic two field planes, not all projective
planes or all possible blocking sets. -/
namespace Erdos1159ParabolaFibers
open Finset
open scoped BigOperators Classical
variable {F : Type*} [Field F] [CharP F 2]

def read (a x : F) : F := x^2-a*x

omit [CharP F 2] in
/-- The projected reading is exactly the intercept of the original
point on the translated graph, not a different equation. -/
theorem graph_read (a t x : F) : (x^2+t)-a*x=read a x+t := by unfold read; ring

omit [CharP F 2] in
theorem graph_offsets_recover (t u x y : F)
    (h : (x,x^2+t)=(y,y^2+u)) : x=y ∧ t=u := by
  have hxy : x=y := congrArg Prod.fst h
  subst y
  exact ⟨rfl,add_left_cancel (congrArg Prod.snd h)⟩

theorem self_add_zero (x : F) : x+x=0 := by
  have htwo : (2:F)=0 := CharP.cast_eq_zero F 2
  rw [← two_mul,htwo,zero_mul]

theorem read_add (a x y : F) : read a (x+y)=read a x+read a y := by
  have htwo : (2:F)=0 := CharP.cast_eq_zero F 2
  calc
    _ = read a x+read a y+(2:F)*x*y := by unfold read; ring
    _ = _ := by rw [htwo,zero_mul,zero_mul,add_zero]

/-- Equality of readings recovers precisely the two possible
original addresses, differing by the slope a. -/
theorem read_eq_iff (a x y : F) :
    read a x=read a y ↔ x=y ∨ x=y+a := by
  have hf : (x-y)*(x+y-a)=read a x-read a y := by unfold read; ring
  constructor
  · intro h
    have he : (x-y)*(x+y-a)=0 := by rw [hf,h,sub_self]
    rcases mul_eq_zero.mp he with hz|hz
    · exact Or.inl (sub_eq_zero.mp hz)
    · right
      have hh : x+y=a := sub_eq_zero.mp hz
      calc
        x = x+(y+y) := by rw [self_add_zero,add_zero]
        _ = y+(x+y) := by ring
        _ = y+a := by rw [hh]
  · rintro (rfl|h)
    · rfl
    · have hz : x+y-a=0 := by
        rw [h]
        calc
          _ = y+y := by ring
          _ = 0 := self_add_zero y
      have he : (x-y)*(x+y-a)=0 := by rw [hz,mul_zero]
      rw [hf] at he
      exact sub_eq_zero.mp he

omit [CharP F 2] in
theorem scaled_read (a x : F) :
    read a (a*x)=a^2*read 1 x := by unfold read; ring

omit [CharP F 2] in
/-- Scaling does not lose the original witness. This identifies
all nonzero-slope reachable intercepts with scaled copies of the
one fixed additive image. -/
theorem scaled_range_iff (a b : F) (ha : a≠0) :
    (∃ x, read a x=b) ↔ ∃ u, read 1 u=b/a^2 := by
  constructor
  · rintro ⟨x,hx⟩
    refine ⟨x/a,?_⟩
    have he : a*(x/a)=x := by field_simp [ha]
    have hs := scaled_read a (x/a)
    rw [he,hx] at hs
    apply (eq_div_iff (pow_ne_zero 2 ha)).mpr
    rw [mul_comm,← hs]
  · rintro ⟨u,hu⟩
    refine ⟨a*u,?_⟩
    rw [scaled_read,hu]
    field_simp

section Finite
variable [Fintype F]

noncomputable def intercepts (a t : F) : Finset F :=
  Finset.univ.image (fun x => read a x+t)

theorem zero_slope_full (t : F) : intercepts 0 t=Finset.univ := by
  apply Finset.eq_univ_of_card
  unfold intercepts
  rw [Finset.card_image_of_injective]
  · simp
  · intro x y h
    have he := (read_eq_iff 0 x y).mp (add_right_cancel h)
    simpa using he

/-- Both original addresses are retained in every occupied fiber,
and the witness separation is nonzero for nonzero slope. -/
theorem exact_fiber (a t b x : F) (hx : read a x+t=b) :
    (Finset.univ.filter fun y => read a y+t=b)={x,x+a} := by
  ext y
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,
    Finset.mem_singleton]
  rw [← hx,add_left_inj,read_eq_iff]

theorem fiber_two (a t b x : F) (ha : a≠0) (hx : read a x+t=b) :
    (Finset.univ.filter fun y => read a y+t=b).card=2 := by
  rw [exact_fiber a t b x hx]
  have hn : x≠x+a := by
    intro h
    apply ha
    exact add_left_cancel (show x+a=x+0 by simpa using h.symm)
  simp [hn]

/-- No unobserved addresses are invented; the reachable intercepts
have exactly half the cardinality of the field. -/
theorem half_intercepts (a t : F) (ha : a≠0) :
    Fintype.card F=2*(intercepts a t).card := by
  have h := Finset.card_eq_sum_card_image (fun x : F => read a x+t) Finset.univ
  rw [Finset.card_univ] at h
  change Fintype.card F=∑ b∈intercepts a t,
    (Finset.univ.filter fun x => read a x+t=b).card at h
  calc
    _ = ∑ b∈intercepts a t,(Finset.univ.filter fun x => read a x+t=b).card := h
    _ = ∑ _b∈intercepts a t,2 := by
      apply Finset.sum_congr rfl
      intro b hb
      obtain ⟨x,_,hx⟩ := Finset.mem_image.mp hb
      exact fiber_two a t b x ha hx
    _ = _ := by simp [Nat.mul_comm]

/-- If the offset difference belongs to the additive reading image,
the two translated graph images recover exactly the same intercepts. -/
theorem equal_translates (a t u : F) (h : ∃ z, read a z=u-t) :
    intercepts a t=intercepts a u := by
  obtain ⟨z,hz⟩ := h
  have hd : t+read a z=u := by rw [hz]; ring
  have hd' : u+read a z=t := by rw [← hd,add_assoc,self_add_zero,add_zero]
  ext b
  constructor
  · intro hb
    obtain ⟨x,_,hx⟩ := Finset.mem_image.mp hb
    apply Finset.mem_image.mpr
    refine ⟨x+z,Finset.mem_univ _,?_⟩
    rw [read_add,← hx]
    linear_combination hd'
  · intro hb
    obtain ⟨x,_,hx⟩ := Finset.mem_image.mp hb
    apply Finset.mem_image.mpr
    refine ⟨x+z,Finset.mem_univ _,?_⟩
    rw [read_add,← hx]
    linear_combination hd

/-- When the difference is absent, the images have no shared
intercept, rather than merely different descriptions. -/
theorem disjoint_translates (a t u : F) (h : ¬∃ z, read a z=u-t) :
    Disjoint (intercepts a t) (intercepts a u) := by
  apply Finset.disjoint_left.mpr
  intro b hb hc
  obtain ⟨x,_,hx⟩ := Finset.mem_image.mp hb
  obtain ⟨y,_,hy⟩ := Finset.mem_image.mp hc
  refine h ⟨x+y,?_⟩
  rw [read_add]
  have he := hx.trans hy.symm
  linear_combination he + self_add_zero (read a y)

/-- Two translated parabolas cover every intercept exactly when
their offset difference lies outside the fixed image for that slope. -/
theorem two_translates_full_iff (a t u : F) (ha : a≠0) :
    intercepts a t ∪ intercepts a u=Finset.univ ↔
      ¬∃ z, read a z=u-t := by
  constructor
  · intro hc h
    rw [equal_translates a t u h,Finset.union_self] at hc
    have hh := half_intercepts a u ha
    rw [hc,Finset.card_univ] at hh
    have hp : 0<Fintype.card F := Fintype.card_pos
    omega
  · intro h
    apply Finset.eq_univ_of_card
    rw [Finset.card_union_of_disjoint (disjoint_translates a t u h)]
    have ht := half_intercepts a t ha
    have hu := half_intercepts a u ha
    omega

end Finite

#print axioms graph_read
#print axioms graph_offsets_recover
#print axioms read_add
#print axioms read_eq_iff
#print axioms scaled_read
#print axioms scaled_range_iff
#print axioms zero_slope_full
#print axioms exact_fiber
#print axioms fiber_two
#print axioms half_intercepts
#print axioms equal_translates
#print axioms disjoint_translates
#print axioms two_translates_full_iff
end Erdos1159ParabolaFibers

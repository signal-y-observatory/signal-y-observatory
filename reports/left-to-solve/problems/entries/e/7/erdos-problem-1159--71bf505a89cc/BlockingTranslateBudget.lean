import BlockingParabolaFibers
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators

/-! A bounded family of vertical translates of one characteristic-two
parabola cannot cover all projective lines at a uniform cap as the
field grows. Count its missed directions using exact residue
memberships in one additive half-field. -/
namespace Erdos1159TranslateBudget
open scoped Classical BigOperators
open Finset Erdos1159ParabolaFibers
variable {F : Type*} [Field F] [CharP F 2] [Fintype F]

noncomputable def H : Finset F := intercepts 1 0

omit [Fintype F] in
theorem read_sub (a x y : F) : read a (x-y)=read a x-read a y := by
  apply eq_sub_of_add_eq
  rw [←read_add,sub_add_cancel]

omit [CharP F 2] in
theorem mem_H (x : F) : x∈(H : Finset F) ↔ ∃ z, read 1 z=x := by
  simp [H,intercepts]

omit [CharP F 2] in
theorem zero_H : (0:F)∈H := by
  exact (mem_H 0).mpr ⟨0,by simp [Erdos1159ParabolaFibers.read]⟩

/-- There are just two readings: same additive coset or the other
coset. If their bits agree, subtracting the two original points
recovers a member of H. -/
theorem same_bit_diff (x y : F) (h : x∈H ↔ y∈H) :
    y-x∈H := by
  by_cases hx : x∈H
  · obtain ⟨u,hu⟩ := (mem_H x).mp hx
    obtain ⟨v,hv⟩ := (mem_H y).mp (h.mp hx)
    exact (mem_H _).mpr ⟨v-u,by rw [read_sub,hv,hu]⟩
  · have hy : y∉H := fun hy => hx (h.mpr hy)
    have hn : ¬∃ z, read (1:F) z=x-0 := by
      simpa [mem_H] using hx
    have hf := (two_translates_full_iff (1:F) 0 x one_ne_zero).mpr hn
    have hyu : y∈intercepts (1:F) 0 ∪ intercepts 1 x := by rw [hf]; exact Finset.mem_univ _
    have hyx : y∈intercepts (1:F) x := (Finset.mem_union.mp hyu).resolve_left hy
    obtain ⟨z,_,hz⟩ := Finset.mem_image.mp hyx
    exact (mem_H _).mpr ⟨z,eq_sub_of_add_eq hz⟩

/-- Keep one bit for each offset other than the fixed anchor t₀. -/
noncomputable def code (T : Finset F) (t₀ b : F) : ↥(T.erase t₀) → Bool :=
  fun t => decide (b*((t:F)-t₀)∈H)

noncomputable def kernel (T : Finset F) (t₀ : F) : Finset F :=
  Finset.univ.filter (fun b => ∀ t∈T.erase t₀, b*(t-t₀)∈H)

omit [CharP F 2] in
theorem zero_kernel (T : Finset F) (t₀ : F) : 0∈kernel T t₀ := by
  simp [kernel,zero_H]

/-- Equality of all readings makes the original difference land in
the exact common kernel, not merely a collision of counts. -/
theorem code_difference (T : Finset F) (t₀ u v : F)
    (h : code T t₀ u=code T t₀ v) : v-u∈kernel T t₀ := by
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,?_⟩
  intro t ht
  have hbit := congrFun h ⟨t,ht⟩
  have hiff : u*(t-t₀)∈H ↔ v*(t-t₀)∈H := by
    change decide (u*(t-t₀)∈H)=decide (v*(t-t₀)∈H) at hbit
    constructor
    · intro hu
      exact of_decide_eq_true (hbit.symm.trans (decide_eq_true hu))
    · intro hv
      exact of_decide_eq_true (hbit.trans (decide_eq_true hv))
  have hh := same_bit_diff _ _ hiff
  rw [← sub_mul] at hh
  exact hh

/-- Each fiber injects into the common kernel by subtracting one
original member. There are at most 2^k codes for k offsets. -/
theorem kernel_mass (T : Finset F) (t₀ : F) :
    Fintype.card F≤(kernel T t₀).card*2^(T.erase t₀).card := by
  have hcount : (Finset.univ : Finset F).card ≤
      (kernel T t₀).card*(Finset.univ.image (code T t₀)).card := by
    apply Finset.card_le_mul_card_image
    intro c hc
    obtain ⟨b,hb,hbc⟩ := Finset.mem_image.mp hc
    apply Finset.card_le_card_of_injOn (fun v => v-b)
    · intro v hv
      exact code_difference T t₀ b v (hbc.trans (Finset.mem_filter.mp hv).2.symm)
    · intro v hv w hw h
      exact add_right_cancel (by simpa only [sub_eq_add_neg] using h)
  have hc : (Finset.univ.image (code T t₀)).card ≤ 2^(T.erase t₀).card := by
    have hh := Finset.card_le_univ (Finset.univ.image (code T t₀))
    simpa only [Fintype.card_fun,Fintype.card_bool,Fintype.card_coe] using hh
  rw [Finset.card_univ] at hcount
  exact hcount.trans (Nat.mul_le_mul_left _ hc)

noncomputable def covered (a : F) (T : Finset F) : Finset F := T.biUnion (intercepts a)

noncomputable def badSlopes (T : Finset F) (t₀ : F) : Finset F :=
  Finset.univ.filter (fun a => a≠0 ∧ ∀ t∈T, ∃ z, read a z=t-t₀)

/-- A nonzero slope misses a line precisely when every translate
reads as the same half of the intercept carrier. -/
theorem bad_iff (T : Finset F) (t₀ a : F) (ht₀ : t₀∈T) (ha : a≠0) :
    a∈badSlopes T t₀ ↔ covered a T≠Finset.univ := by
  constructor
  · intro hbad hfull
    have h := (Finset.mem_filter.mp hbad).2.2
    have he : covered a T=intercepts a t₀ := by
      ext x
      simp only [covered,Finset.mem_biUnion]
      constructor
      · rintro ⟨t,ht,hx⟩
        rwa [← equal_translates a t₀ t (h t ht)] at hx
      · intro hx
        exact ⟨t₀,ht₀,hx⟩
    have hh := half_intercepts a t₀ ha
    rw [←he,hfull,Finset.card_univ] at hh
    have hp : 0<Fintype.card F := Fintype.card_pos
    omega
  · intro h
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,ha,?_⟩
    intro t ht
    by_contra hn
    apply h
    have hf := (two_translates_full_iff a t₀ t ha).mpr hn
    apply Finset.eq_univ_of_forall
    intro x
    have hx : x∈intercepts a t₀ ∪ intercepts a t := by rw [hf]; exact Finset.mem_univ _
    rcases Finset.mem_union.mp hx with hx|hx
    · exact Finset.mem_biUnion.mpr ⟨t₀,ht₀,hx⟩
    · exact Finset.mem_biUnion.mpr ⟨t,ht,hx⟩

omit [Fintype F] in
/-- Nonzero slopes are recoverable from the reciprocal-square
parameter; the map is a permutation of the finite binary field. -/
theorem reciprocal_square_inj : Function.Injective (fun a:F => (a^2)⁻¹) := by
  intro x y h
  have hs : x^2=y^2 := by
    have h' := congrArg Inv.inv h
    simpa using h'
  have hr : read (0:F) x=read 0 y := by simpa [Erdos1159ParabolaFibers.read] using hs
  simpa using (read_eq_iff 0 x y).mp hr

omit [CharP F 2] in
/-- The parameter for a missed slope lies exactly in the common
kernel with zero removed. Each offset is kept under its own bit. -/
theorem parameter_iff (T : Finset F) (t₀ a : F) (ha : a≠0) :
    a∈badSlopes T t₀ ↔ (a^2)⁻¹∈kernel T t₀ := by
  simp only [badSlopes,kernel,Finset.mem_filter,Finset.mem_univ,true_and]
  have hscale (t : F) :
      (∃ z, read a z=t-t₀) ↔ (a^2)⁻¹*(t-t₀)∈H := by
    rw [mem_H,scaled_range_iff a (t-t₀) ha]
    simp only [div_eq_mul_inv,mul_comm]
  constructor
  · intro h t ht
    exact (hscale t).mp (h.2 t (Finset.mem_erase.mp ht).2)
  · intro h
    refine ⟨ha,?_⟩
    intro t ht
    by_cases ht' : t=t₀
    · subst t; exact ⟨0,by simp [Erdos1159ParabolaFibers.read]⟩
    · exact (hscale t).mpr (h t (Finset.mem_erase.mpr ⟨ht',ht⟩))

theorem bad_card (T : Finset F) (t₀ : F) :
    (badSlopes T t₀).card+1=(kernel T t₀).card := by
  let f : F→F := fun a => (a^2)⁻¹
  have hinj : Function.Injective f := reciprocal_square_inj
  have hsurj : Function.Surjective f := Finite.surjective_of_injective hinj
  have he : (badSlopes T t₀).image f=(kernel T t₀).erase 0 := by
    ext b
    constructor
    · intro hb
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hb
      have hane := (Finset.mem_filter.mp ha).2.1
      refine Finset.mem_erase.mpr ⟨?_,(parameter_iff T t₀ a hane).mp ha⟩
      simp [f,hane]
    · intro hb
      obtain ⟨a,ha⟩ := hsurj b
      have hane : a≠0 := by
        intro h
        subst a
        have hh : b=0 := by simpa [f] using ha.symm
        exact (Finset.mem_erase.mp hb).1 hh
      refine Finset.mem_image.mpr ⟨a,?_,ha⟩
      apply (parameter_iff T t₀ a hane).mpr
      change f a∈kernel T t₀
      rw [ha]
      exact (Finset.mem_erase.mp hb).2
  have hi := congrArg Finset.card he
  rw [Finset.card_image_of_injective _ hinj,Finset.card_erase_of_mem (zero_kernel T t₀)] at hi
  have hpos : 0<(kernel T t₀).card :=
    Finset.card_pos.mpr ⟨0,zero_kernel T t₀⟩
  omega

/-- The actual point family keeps both x and the offset, so no
two source addresses are conflated in a vertical line. -/
noncomputable def graphFamily (T : Finset F) : Finset (F×F) :=
  (Finset.univ.product T).image (fun p => (p.1,p.1^2+p.2))

omit [CharP F 2] in
theorem vertical_count (T : Finset F) (x : F) :
    ((graphFamily T).filter fun p => p.1=x).card=T.card := by
  have he : ((graphFamily T).filter fun p => p.1=x) =
      T.image (fun t => (x,x^2+t)) := by
    ext p
    constructor
    · intro hp
      obtain ⟨hp,hx⟩ := Finset.mem_filter.mp hp
      obtain ⟨⟨y,t⟩,hyt,rfl⟩ := Finset.mem_image.mp hp
      change y=x at hx
      subst y
      exact Finset.mem_image.mpr ⟨t,(Finset.mem_product.mp hyt).2,rfl⟩
    · intro hp
      obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hp
      refine Finset.mem_filter.mpr ⟨?_,rfl⟩
      exact Finset.mem_image.mpr ⟨(x,t),Finset.mem_product.mpr ⟨Finset.mem_univ _,ht⟩,rfl⟩
  rw [he,Finset.card_image_of_injective]
  intro t u h
  exact (graph_offsets_recover t u x x h).2

omit [CharP F 2] in
theorem covered_iff_point (T : Finset F) (a b : F) :
    b∈covered a T ↔ ∃ p∈graphFamily T, p.2-a*p.1=b := by
  constructor
  · intro hb
    obtain ⟨t,ht,hbt⟩ := Finset.mem_biUnion.mp hb
    obtain ⟨x,_,hx⟩ := Finset.mem_image.mp hbt
    refine ⟨(x,x^2+t),?_,?_⟩
    · exact Finset.mem_image.mpr ⟨(x,t),Finset.mem_product.mpr ⟨Finset.mem_univ _,ht⟩,rfl⟩
    · exact (graph_read a t x).trans hx
  · rintro ⟨p,hp,hb⟩
    obtain ⟨⟨x,t⟩,hxt,rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_biUnion.mpr ⟨t,(Finset.mem_product.mp hxt).2,
      Finset.mem_image.mpr ⟨x,Finset.mem_univ _,(graph_read a t x).symm.trans hb⟩⟩

/-- A missed direction needs one of the selected points at infinity.
Combining the bit count with the vertical line cap k≤C gives a
field-size ceiling for this particular graph family. -/
theorem field_size_ceiling (T D : Finset F) (t₀ : F) (C : ℕ)
    (ht₀ : t₀∈T) (hvertical : T.card≤C) (hinfinity : D.card≤C)
    (hcover : ∀ a, a≠0 → a∉D → covered a T=Finset.univ) :
    Fintype.card F≤(C+1)*2^(C-1) := by
  have hsub : badSlopes T t₀⊆D := by
    intro a ha
    by_contra hn
    have hane := (Finset.mem_filter.mp ha).2.1
    exact ((bad_iff T t₀ a ht₀ hane).mp ha) (hcover a hane hn)
  have hm := kernel_mass T t₀
  have hb := bad_card T t₀
  rw [←hb,Finset.card_erase_of_mem ht₀] at hm
  have hbc := (Finset.card_le_card hsub).trans hinfinity
  have hpow : 2^(T.card-1)≤2^(C-1) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  exact hm.trans (Nat.mul_le_mul (by omega) hpow)

/-- Apply the ceiling to the actual affine graph points and line
coverage, retaining the graph chart's direction set. -/
theorem graph_family_ceiling (T D : Finset F) (t₀ : F) (C : ℕ)
    (ht₀ : t₀∈T) (hinfinity : D.card≤C)
    (hvertical : ∀ x, ((graphFamily T).filter fun p => p.1=x).card≤C)
    (hcover : ∀ a, a≠0 → a∉D → ∀ b, ∃ p∈graphFamily T, p.2-a*p.1=b) :
    Fintype.card F≤(C+1)*2^(C-1) := by
  refine field_size_ceiling T D t₀ C ht₀ ?_ hinfinity ?_
  · simpa only [vertical_count T 0] using hvertical 0
  · intro a ha haD
    apply Finset.eq_univ_of_forall
    intro b
    exact (covered_iff_point T a b).mpr (hcover a ha haD b)

#print axioms vertical_count
#print axioms covered_iff_point
#print axioms graph_family_ceiling
#print axioms read_sub
#print axioms same_bit_diff
#print axioms code_difference
#print axioms kernel_mass
#print axioms bad_iff
#print axioms reciprocal_square_inj
#print axioms parameter_iff
#print axioms bad_card
#print axioms field_size_ceiling
end Erdos1159TranslateBudget

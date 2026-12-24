import BlockingThreeParabolas
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases

/-! The three-coefficient characteristic-two construction is not
characteristic-independent. Completion of the square recovers the
odd-characteristic fibers, and an exact F₁₃ calculation closes the
specific coefficient relation c,d,c+d in that field. -/
namespace Erdos1159OddParabolas
open Finset
open Erdos1159ThreeParabolas
variable {F : Type*} [Field F]

theorem square_identity (c a x : F) :
    (2*c*x-a)^2=a^2+4*c*reading c a x := by
  unfold reading
  ring

/-- Completing the square retains a reversible original x witness. -/
theorem complete_square (c a b : F) (hc : c≠0) (h2 : (2:F)≠0) :
    (∃ x, reading c a x=b) ↔ ∃ y, y^2=a^2+4*c*b := by
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨2*c*x-a,by rw [square_identity,hx]⟩
  · rintro ⟨y,hy⟩
    refine ⟨(y+a)/(2*c),?_⟩
    have h2c : 2*c≠0 := mul_ne_zero h2 hc
    have he : 2*c*((y+a)/(2*c))-a=y := by field_simp [h2c]; ring
    have h := square_identity c a ((y+a)/(2*c))
    rw [he,hy] at h
    have h4c : 4*c≠0 := by
      have h4 : (4:F)=2*2 := by ring
      rw [h4]
      exact mul_ne_zero (mul_ne_zero h2 h2) hc
    exact (mul_left_cancel₀ h4c (add_left_cancel h)).symm

theorem reflected_fiber (c a x y : F) (hc : c≠0) :
    reading c a x=reading c a y ↔ x=y ∨ x+y=a/c := by
  have hf : c*(x-y)*(x+y-a/c)=reading c a x-reading c a y := by
    unfold reading
    field_simp [hc]; ring
  constructor
  · intro h
    have hz : c*(x-y)*(x+y-a/c)=0 := by rw [hf,h,sub_self]
    rcases mul_eq_zero.mp hz with hz|hz
    · exact Or.inl (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hc))
    · exact Or.inr (sub_eq_zero.mp hz)
  · intro h
    have hz : c*(x-y)*(x+y-a/c)=0 := by
      rcases h with rfl|h
      · simp
      · rw [h,sub_self,mul_zero]
    rw [hf] at hz
    exact sub_eq_zero.mp hz

variable [Fintype F]
open scoped Classical

theorem exact_reflected_fiber (c a b x : F) (hc : c≠0) (hx : reading c a x=b) :
    (Finset.univ.filter fun y => reading c a y=b)={x,a/c-x} := by
  ext y
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,
    Finset.mem_singleton]
  rw [←hx,reflected_fiber c a y x hc]
  constructor
  · rintro (h|h)
    · exact Or.inl h
    · exact Or.inr (eq_sub_of_add_eq h)
  · rintro (h|h)
    · exact Or.inl h
    · exact Or.inr (eq_sub_iff_add_eq.mp h)

theorem reflected_fiber_count (c a b x : F) (hc : c≠0) (hx : reading c a x=b) :
    (Finset.univ.filter fun y => reading c a y=b).card=
      if x=a/c-x then 1 else 2 := by
  rw [exact_reflected_fiber c a b x hc hx]
  split
  · rename_i h
    rw [Finset.card_insert_of_mem (Finset.mem_singleton.mpr h),Finset.card_singleton]
  · rename_i h
    rw [Finset.card_insert_of_notMem (by simpa only [Finset.mem_singleton] using h),
      Finset.card_singleton]

omit [Fintype F] in
theorem slope_scale (c a u : F) :
    reading c a (a*u)=a^2*reading c 1 u := by unfold reading; ring

omit [Fintype F] in
theorem normalize_coefficient (e c x : F) (hc : c≠0) :
    reading (e/c) 1 (c*x)=c*reading e 1 x := by
  unfold reading
  field_simp [hc]

def Missed (c d a b : F) : Prop :=
  ∀ x, reading c a x≠b ∧ reading d a x≠b ∧ reading (c+d) a x≠b

omit [Fintype F] in
theorem missed_scale (c d a b : F) (ha : a≠0)
    (h : Missed c d 1 b) : Missed c d a (a^2*b) := by
  intro x
  have he : a*(x/a)=x := by field_simp [ha]
  have hs (e : F) : reading e a x=a^2*reading e 1 (x/a) := by
    simpa only [he] using slope_scale e a (x/a)
  have hn (e : F) (h' : reading e 1 (x/a)≠b) :
      reading e a x≠a^2*b := by
    intro hh
    apply h'
    exact mul_left_cancel₀ (pow_ne_zero 2 ha) (by rw [←hs,hh])
  exact ⟨hn c (h (x/a)).1,hn d (h (x/a)).2.1,hn (c+d) (h (x/a)).2.2⟩

section F13
local instance : Fact (Nat.Prime 13) := ⟨by decide⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- Normalize the first coefficient to one. The eleven possible
remaining coefficient ratios each miss an original intercept.
Kernel reduction, not an untrusted native executable, checks this. -/
theorem normalized_miss13 : ∀ d : ZMod 13, d≠0 → 1+d≠0 →
    ∃ b : ZMod 13, Missed 1 d 1 b := by
  unfold Missed reading
  decide

/-- Every candidate c,d,c+d in F₁₃ has a missed intercept at slope
one; normalize using the exact original change of coordinates. -/
theorem miss13 (c d : ZMod 13) (hc : c≠0) (hd : d≠0) (hcd : c+d≠0) :
    ∃ b, Missed c d 1 b := by
  have hs : (1:ZMod 13)+d/c=(c+d)/c := by field_simp [hc]
  obtain ⟨b,hb⟩ := normalized_miss13 (d/c) (div_ne_zero hd hc) (by
    rw [hs]; exact div_ne_zero hcd hc)
  refine ⟨b/c,?_⟩
  intro x
  have he : c*(b/c)=b := by field_simp [hc]
  have hn (e : ZMod 13) (h : reading (e/c) 1 (c*x)≠b) :
      reading e 1 x≠b/c := by
    intro hh
    apply h
    rw [normalize_coefficient e c x hc,hh,he]
  refine ⟨hn c ?_,hn d (hb (c*x)).2.1,hn (c+d) ?_⟩
  · rw [div_self hc]
    exact (hb (c*x)).1
  · rw [←hs]
    exact (hb (c*x)).2.2

/-- A missing reading certifies absence of an actual graph point. -/
theorem missed_actual (c d a b : ZMod 13) (h : Missed c d a b) :
    ¬ ∃ p∈family c d, p.2-a*p.1=b := by
  classical
  rintro ⟨p,hp,he⟩
  have hparts : (p∈graph c ∨ p∈graph d) ∨ p∈graph (c+d) := by
    simpa only [family,Finset.mem_union] using hp
  rcases hparts with hp|hp
  · rcases hp with hp|hp
    · apply (h p.1).1
      unfold reading
      rw [←(graph_mem c p).mp hp]
      exact he
    · apply (h p.1).2.1
      unfold reading
      rw [←(graph_mem d p).mp hp]
      exact he
  · apply (h p.1).2.2
    unfold reading
    rw [←(graph_mem (c+d) p).mp hp]
    exact he

/-- All twelve nonzero finite slopes fail coverage for this family.
If the selected infinity directions are at most six, an original
projective line remains uncovered. -/
theorem no_cap_six_13 (c d : ZMod 13) (hc : c≠0) (hd : d≠0) (hcd : c+d≠0)
    (D : Finset (ZMod 13)) (hD : D.card≤6) :
    ∃ a : ZMod 13, a≠0 ∧ a∉D ∧ ∃ b, ¬∃ p∈family c d, p.2-a*p.1=b := by
  have ha : ∃ a : ZMod 13, a≠0 ∧ a∉D := by
    by_contra! h
    have hsub : (Finset.univ : Finset (ZMod 13)).erase 0⊆D := by
      intro x hx
      exact h x (Finset.mem_erase.mp hx).1
    have hh := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,ZMod.card] at hh
    omega
  obtain ⟨a,ha,haD⟩ := ha
  obtain ⟨b,hb⟩ := miss13 c d hc hd hcd
  exact ⟨a,ha,haD,a^2*b,missed_actual c d a (a^2*b) (missed_scale c d a b ha hb)⟩
end F13

#print axioms square_identity
#print axioms complete_square
#print axioms reflected_fiber
#print axioms exact_reflected_fiber
#print axioms reflected_fiber_count
#print axioms slope_scale
#print axioms normalize_coefficient
#print axioms missed_scale
#print axioms normalized_miss13
#print axioms miss13
#print axioms missed_actual
#print axioms no_cap_six_13
end Erdos1159OddParabolas

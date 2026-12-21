import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card

namespace TernaryExtension

abbrev Point := ZMod 3 × ZMod 3 × ZMod 3

/-- The nine points in the original answer, in the original coordinates. -/
def cap : Finset Point :=
  {(0,0,0),(2,0,0),(0,2,0),(2,2,0),(1,0,1),(0,1,1),(2,1,1),(1,2,1),(1,1,2)}

def graphHeight (x y : ZMod 3) : ZMod 3 := 2 - ((x-1)^2+(y-1)^2)

theorem cap_graph : ∀ p : Point, p ∈ cap ↔ p.2.2 = graphHeight p.1 p.2.1 :=
  by decide +kernel

def fullLine (p d : Point) : Finset Point := {p,p+d,p-d}

def scale (t : ZMod 3) (d : Point) : Point := (t*d.1,t*d.2.1,t*d.2.2)

theorem scale_zero : ∀ d : Point, scale 0 d = 0 := by decide +kernel
theorem scale_one : ∀ d : Point, scale 1 d = d := by decide +kernel
theorem scale_two : ∀ d : Point, scale 2 d = -d := by decide +kernel

theorem line_as_image (p d : Point) :
    (Finset.univ : Finset (ZMod 3)).image (fun t => p + scale t d) = fullLine p d := by
  have h : (Finset.univ : Finset (ZMod 3)) = {0,1,2} := by decide
  rw [h]
  simp only [Finset.image_insert,Finset.image_singleton,scale_zero,scale_one,scale_two,
    add_zero,fullLine,sub_eq_add_neg]

def linesAt (p : Point) : Finset (Finset Point) :=
  (Finset.univ.erase (0 : Point)).image (fullLine p)

def completed (p : Point) : Finset (Finset Point) :=
  (linesAt p).filter (fun L => L ⊆ insert p cap)

def outside : Finset Point := Finset.univ \ cap

/-- All computations below are checked by the kernel, not native evaluation. -/
theorem cap_card : cap.card = 9 := by decide

theorem outside_card : outside.card = 18 := by decide

theorem double_direction : ∀ d : Point, d+d = -d := by decide

theorem line_reanchor (p q d : Point) (hq : q ∈ fullLine p d) :
    fullLine q d = fullLine p d := by
  have h : q = p ∨ q = p+d ∨ q = p-d := by
    simpa only [fullLine, Finset.mem_insert, Finset.mem_singleton] using hq
  rcases h with rfl | rfl | rfl
  · rfl
  · have ha : p+d+d=p-d := by rw [add_assoc, double_direction, sub_eq_add_neg]
    have hb : p+d-d=p := add_sub_cancel_right p d
    unfold fullLine
    rw [ha,hb]
    ext x
    simp only [Finset.mem_insert,Finset.mem_singleton,or_left_comm,or_comm]
  · have ha : p-d+d=p := sub_add_cancel p d
    have hb : p-d-d=p+d := by rw [sub_sub, double_direction, sub_neg_eq_add]
    unfold fullLine
    rw [ha,hb]
    ext x
    simp only [Finset.mem_insert,Finset.mem_singleton,or_assoc,or_comm]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem line_card : ∀ p d : Point, d ≠ 0 → (fullLine p d).card = 3 := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem cap_no_line : ∀ p d : Point, d ≠ 0 → ¬ fullLine p d ⊆ cap := by decide +kernel

/-- A line in the enlarged set has to contain the new point, so enumeration at p is exhaustive. -/
theorem mem_completed_iff (p : Point) (L : Finset Point) :
    L ∈ completed p ↔
      (∃ q d : Point, d ≠ 0 ∧ fullLine q d = L) ∧ L ⊆ insert p cap := by
  constructor
  · intro h
    obtain ⟨hl, hsub⟩ := Finset.mem_filter.mp h
    obtain ⟨d, hd, he⟩ := Finset.mem_image.mp hl
    exact ⟨⟨p,d,(Finset.mem_erase.mp hd).1,he⟩,hsub⟩
  · rintro ⟨⟨q,d,hd,rfl⟩,hsub⟩
    have hp : p ∈ fullLine q d := by
      by_contra hn
      apply cap_no_line q d hd
      intro x hx
      rcases Finset.mem_insert.mp (hsub hx) with he | ha
      · exact (hn (he ▸ hx)).elim
      · exact ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
      ⟨d,Finset.mem_erase.mpr ⟨hd,Finset.mem_univ d⟩,line_reanchor q p d hp⟩,hsub⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem outside_two : ∀ p : Point, p ∉ cap → (completed p).card = 2 := by decide +kernel

theorem sample_lines : completed (0,0,1) =
    {{(0,0,1),(1,1,2),(2,2,0)}, {(0,0,1),(1,2,1),(2,1,1)}} := by decide +kernel

#print axioms cap_card
#print axioms outside_card
#print axioms line_card
#print axioms line_as_image
#print axioms cap_no_line
#print axioms mem_completed_iff
#print axioms outside_two
#print axioms cap_graph
#print axioms sample_lines

end TernaryExtension

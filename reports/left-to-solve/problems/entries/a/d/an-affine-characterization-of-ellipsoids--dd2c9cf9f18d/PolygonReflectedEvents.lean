import Mathlib

/-!
A finite affine event map for a polygon and its reflection about a moving
boundary anchor. The point labels remain fixed; only the reflected copies
move. This file checks the exact sign and shoelace data. It does not assume
that an arbitrary list of labels is the actual convex hull boundary.
-/
namespace PolygonReflectedEvents

abbrev P := ℝ × ℝ

def det (a b : P) : ℝ := a.1*b.2-a.2*b.1

def move (a d : P) (w t : ℝ) : P :=
  (a.1+w*t*d.1,a.2+w*t*d.2)

def orient (a b c : P) : ℝ :=
  (b.1-a.1)*(c.2-a.2)-(b.2-a.2)*(c.1-a.1)

theorem determinant_affine (a b d : P) (u v t : ℝ) :
    det (move a d u t) (move b d v t) =
      det a b + t*(v*det a d + u*det d b) := by
  unfold det move
  ring

theorem orientation_affine (a b c d : P) (u v w t : ℝ) :
    orient (move a d u t) (move b d v t) (move c d w t) =
      orient a b c + t*((v-u)*det d (c.1-a.1,c.2-a.2) +
        (w-u)*det (b.1-a.1,b.2-a.2) d) := by
  unfold orient move det
  ring

def line (a b t : ℝ) : ℝ := a+b*t
noncomputable def root (a b : ℝ) : ℝ := -a/b

theorem root_exact (a b t : ℝ) (hb : b ≠ 0) :
    line a b t = 0 ↔ t = root a b := by
  unfold line root
  constructor
  · intro h
    apply (eq_div_iff hb).2
    linarith
  · intro h
    have h' := (eq_div_iff hb).1 h
    linarith

theorem line_signs (a b s t l r : ℝ)
    (hs : l < s ∧ s < r) (ht : l < t ∧ t < r)
    (h : b ≠ 0 → ¬ (l < root a b ∧ root a b < r)) :
    (line a b s < 0 ↔ line a b t < 0) ∧
    (line a b s = 0 ↔ line a b t = 0) ∧
    (0 ≤ line a b s ↔ 0 ≤ line a b t) := by
  by_cases hb : b = 0
  · simp [line,hb]
  have hroot : root a b ≤ l ∨ r ≤ root a b := by
    by_contra hn
    push Not at hn
    exact h hb hn
  have hf (z : ℝ) : line a b z = b*(z-root a b) := by
    unfold line root
    field_simp
    ring
  rw [hf s,hf t]
  rcases hroot with hl | hr
  · have hss : 0 < s-root a b := by linarith [hs.1]
    have htt : 0 < t-root a b := by linarith [ht.1]
    rcases lt_or_gt_of_ne hb with hb' | hb'
    · have h1 := mul_neg_of_neg_of_pos hb' hss
      have h2 := mul_neg_of_neg_of_pos hb' htt
      exact ⟨by constructor <;> intro <;> assumption, by constructor <;> intro h0 <;> linarith, by constructor <;> intro h0 <;> linarith⟩
    · have h1 := mul_pos hb' hss
      have h2 := mul_pos hb' htt
      exact ⟨by constructor <;> intro h0 <;> linarith, by constructor <;> intro h0 <;> linarith, by constructor <;> intro <;> linarith⟩
  · have hss : s-root a b < 0 := by linarith [hs.2]
    have htt : t-root a b < 0 := by linarith [ht.2]
    rcases lt_or_gt_of_ne hb with hb' | hb'
    · have h1 := mul_pos_of_neg_of_neg hb' hss
      have h2 := mul_pos_of_neg_of_neg hb' htt
      exact ⟨by constructor <;> intro h0 <;> linarith, by constructor <;> intro h0 <;> linarith, by constructor <;> intro <;> linarith⟩
    · have h1 := mul_neg_of_pos_of_neg hb' hss
      have h2 := mul_neg_of_pos_of_neg hb' htt
      exact ⟨by constructor <;> intro <;> assumption, by constructor <;> intro h0 <;> linarith, by constructor <;> intro h0 <;> linarith⟩

section Family
variable {ι : Type*}
variable (a : ι → P) (d : P) (w : ι → ℝ)

def point (i : ι) (t : ℝ) := move (a i) d (w i) t

def o0 (i j k : ι) := orient (a i) (a j) (a k)
def o1 (i j k : ι) :=
  (w j-w i)*det d ((a k).1-(a i).1,(a k).2-(a i).2) +
    (w k-w i)*det ((a j).1-(a i).1,(a j).2-(a i).2) d

def coord (p : P) (e : Bool) := if e then p.1 else p.2
def c0 (i j : ι) (e : Bool) := coord (a j) e - coord (a i) e
def c1 (i j : ι) (e : Bool) := (w j-w i)*coord d e

theorem orient_line (i j k : ι) (t : ℝ) :
    orient (point a d w i t) (point a d w j t) (point a d w k t) =
      line (o0 a i j k) (o1 a d w i j k) t := by
  rw [point,point,point,orientation_affine]
  unfold line o0 o1
  ring

theorem coordinate_line (i j : ι) (e : Bool) (t : ℝ) :
    coord (point a d w j t) e - coord (point a d w i t) e =
      line (c0 a i j e) (c1 d w i j e) t := by
  cases e <;> simp [coord,point,move,line,c0,c1] <;> ring

variable [Fintype ι]

noncomputable def events : Finset ℝ := by
  classical
  exact {0,1} ∪
    (Finset.univ : Finset (ι × ι × ι)).image
      (fun (i,j,k) => root (o0 a i j k) (o1 a d w i j k)) ∪
    (Finset.univ : Finset (ι × ι × Bool)).image
      (fun (i,j,e) => root (c0 a i j e) (c1 d w i j e))

theorem orientation_event (i j k : ι) :
    root (o0 a i j k) (o1 a d w i j k) ∈ events a d w := by
  classical
  unfold events
  exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(i,j,k),Finset.mem_univ _,rfl⟩))

theorem coordinate_event (i j : ι) (e : Bool) :
    root (c0 a i j e) (c1 d w i j e) ∈ events a d w := by
  classical
  unfold events
  exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(i,j,e),Finset.mem_univ _,rfl⟩)

/-- A conservative bound counts all triple and coordinate roots, even
    roots outside the edge or roots of constant functions. -/
theorem event_count :
    (events a d w).card ≤ 2 + (Fintype.card ι)^3 + 2*(Fintype.card ι)^2 := by
  classical
  unfold events
  let X := (Finset.univ : Finset (ι × ι × ι)).image
      (fun (i,j,k) => root (o0 a i j k) (o1 a d w i j k))
  let Y := (Finset.univ : Finset (ι × ι × Bool)).image
      (fun (i,j,e) => root (c0 a i j e) (c1 d w i j e))
  change (({0,1} : Finset ℝ) ∪ X ∪ Y).card ≤ _
  have hx : X.card ≤ (Fintype.card ι)^3 := by
    calc
      X.card ≤ (Finset.univ : Finset (ι × ι × ι)).card := Finset.card_image_le
      _ = _ := by simp [pow_succ, Fintype.card_prod]; ring
  have hy : Y.card ≤ 2*(Fintype.card ι)^2 := by
    calc
      Y.card ≤ (Finset.univ : Finset (ι × ι × Bool)).card := Finset.card_image_le
      _ = _ := by simp [pow_succ, Fintype.card_prod]; ring
  have h0 : ({0,1} : Finset ℝ).card = 2 := by simp
  have h1 := Finset.card_union_le ({0,1} : Finset ℝ) X
  have h2 := Finset.card_union_le (({0,1} : Finset ℝ) ∪ X) Y
  omega

def noEvent (l r : ℝ) : Prop :=
  ∀ z ∈ events a d w, ¬ (l < z ∧ z < r)

theorem orientation_signs (i j k : ι) (s t l r : ℝ)
    (hs : l < s ∧ s < r) (ht : l < t ∧ t < r)
    (h : noEvent a d w l r) :
    let f := fun z => orient (point a d w i z) (point a d w j z) (point a d w k z)
    (f s < 0 ↔ f t < 0) ∧ (f s = 0 ↔ f t = 0) ∧ (0 ≤ f s ↔ 0 ≤ f t) := by
  dsimp
  rw [orient_line,orient_line]
  exact line_signs _ _ _ _ _ _ hs ht (fun _ => h _ (orientation_event a d w i j k))

theorem coordinate_signs (i j : ι) (e : Bool) (s t l r : ℝ)
    (hs : l < s ∧ s < r) (ht : l < t ∧ t < r)
    (h : noEvent a d w l r) :
    let f := fun z => coord (point a d w j z) e - coord (point a d w i z) e
    (f s < 0 ↔ f t < 0) ∧ (f s = 0 ↔ f t = 0) ∧ (0 ≤ f s ↔ 0 ≤ f t) := by
  dsimp
  rw [coordinate_line,coordinate_line]
  exact line_signs _ _ _ _ _ _ hs ht (fun _ => h _ (coordinate_event a d w i j e))

def supporting (i j : ι) (t : ℝ) :=
  ∀ k : ι, 0 ≤ orient (point a d w i t) (point a d w j t) (point a d w k t)

theorem supporting_invariant (i j : ι) (s t l r : ℝ)
    (hs : l < s ∧ s < r) (ht : l < t ∧ t < r)
    (h : noEvent a d w l r) :
    supporting a d w i j s ↔ supporting a d w i j t := by
  constructor <;> intro H k
  · exact (orientation_signs a d w i j k s t l r hs ht h).2.2.mp (H k)
  · exact (orientation_signs a d w i j k s t l r hs ht h).2.2.mpr (H k)

theorem collision_invariant (i j : ι) (s t l r : ℝ)
    (hs : l < s ∧ s < r) (ht : l < t ∧ t < r)
    (h : noEvent a d w l r) :
    point a d w i s = point a d w j s ↔ point a d w i t = point a d w j t := by
  have h1 := (coordinate_signs a d w i j true s t l r hs ht h).2.1
  have h2 := (coordinate_signs a d w i j false s t l r hs ht h).2.1
  simp only [coord,if_true,Bool.false_eq_true,if_false,sub_eq_zero] at h1 h2
  exact ⟨fun H => Prod.ext (h1.mp (congrArg Prod.fst H.symm)).symm (h2.mp (congrArg Prod.snd H.symm)).symm,
    fun H => Prod.ext (h1.mpr (congrArg Prod.fst H.symm)).symm (h2.mpr (congrArg Prod.snd H.symm)).symm⟩

def twiceArea (edges : List (ι × ι)) (t : ℝ) : ℝ :=
  (edges.map fun (i,j) => det (point a d w i t) (point a d w j t)).sum

def areaSlope (edges : List (ι × ι)) : ℝ :=
  (edges.map fun (i,j) => w j*det (a i) d+w i*det d (a j)).sum

omit [Fintype ι] in
theorem shoelace_affine (edges : List (ι × ι)) (t : ℝ) :
    twiceArea a d w edges t =
      twiceArea a d w edges 0 + t*areaSlope a d w edges := by
  induction edges with
  | nil => simp [twiceArea,areaSlope]
  | cons e es ih =>
    rcases e with ⟨i,j⟩
    simp only [twiceArea,List.map_cons,List.sum_cons,areaSlope] at *
    rw [ih,point,point,determinant_affine]
    repeat rw [point]
    rw [determinant_affine]
    ring

omit [Fintype ι] in
theorem shoelace_interpolation (edges : List (ι × ι)) (s t u : ℝ) :
    twiceArea a d w edges ((1-u)*s+u*t) =
      (1-u)*twiceArea a d w edges s+u*twiceArea a d w edges t := by
  rw [shoelace_affine,shoelace_affine a d w edges s,shoelace_affine a d w edges t]
  ring

end Family

/-- The actual input to the reflection problem: two copies of each
    original label, one fixed and one reflected around x(t). -/
def basePoint {ι : Type*} (v : ι → P) (x : P) (i : Bool × ι) : P :=
  if i.1 then (2*x.1-(v i.2).1, 2*x.2-(v i.2).2) else v i.2

def speed {ι : Type*} (i : Bool × ι) : ℝ := if i.1 then 1 else 0

theorem fixed_copy {ι : Type*} (v : ι → P) (x e : P) (i : ι) (t : ℝ) :
    point (basePoint v x) (2*e.1,2*e.2) speed (false,i) t = v i := by
  simp [point,move,basePoint,speed]

theorem reflected_copy {ι : Type*} (v : ι → P) (x e : P) (i : ι) (t : ℝ) :
    point (basePoint v x) (2*e.1,2*e.2) speed (true,i) t =
      (2*(x.1+t*e.1)-(v i).1,2*(x.2+t*e.2)-(v i).2) := by
  simp [point,move,basePoint,speed]
  constructor <;> ring

theorem edge_event_bound {ι : Type*} [Fintype ι] (v : ι → P) (x e : P) :
    (events (basePoint v x) (2*e.1,2*e.2) speed).card ≤
      2 + (2*Fintype.card ι)^3 + 2*(2*Fintype.card ι)^2 := by
  simpa [Fintype.card_prod] using
    (event_count (basePoint v x) (2*e.1,2*e.2) speed)

#print axioms event_count
#print axioms fixed_copy
#print axioms reflected_copy
#print axioms edge_event_bound
#print axioms determinant_affine
#print axioms orientation_affine
#print axioms root_exact
#print axioms line_signs
#print axioms orient_line
#print axioms coordinate_line
#print axioms orientation_event
#print axioms coordinate_event
#print axioms orientation_signs
#print axioms coordinate_signs
#print axioms supporting_invariant
#print axioms collision_invariant
#print axioms shoelace_affine
#print axioms shoelace_interpolation
end PolygonReflectedEvents

import PolygonReflectedEvents
import Mathlib

namespace PolygonBoundaryRecovery
open PolygonReflectedEvents
open Set

def between (x y z : ℝ) : Prop :=
  (x ≤ z ∧ z ≤ y) ∨ (y ≤ z ∧ z ≤ x)

theorem orient_combo (A B X Y : P) (u v : ℝ) (h : u+v=1) :
    orient A B (u • X + v • Y) =
      u*orient A B X + v*orient A B Y := by
  simp [orient, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  linear_combination (A.2*(B.1-A.1)-A.1*(B.2-A.2))*h

theorem segment_collinear (A B Z : P) (h : Z ∈ segment ℝ A B) :
    orient A B Z = 0 := by
  obtain ⟨u,v,_,_,huv,rfl⟩ := h
  rw [orient_combo A B A B u v huv]
  unfold orient
  ring

theorem between_segment_x (A B Z : P) (hAB : A.1 ≠ B.1)
    (hz : orient A B Z = 0) (h : between A.1 B.1 Z.1) :
    Z ∈ segment ℝ A B := by
  let q := (Z.1-A.1)/(B.1-A.1)
  have hd : B.1-A.1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hAB)
  have hq : q*(B.1-A.1)=Z.1-A.1 := (div_mul_cancel₀ _ hd)
  have hq0 : 0 ≤ q := by
    rcases h with h | h
    · exact div_nonneg (sub_nonneg.mpr h.1) (sub_nonneg.mpr (le_trans h.1 h.2))
    · exact div_nonneg_of_nonpos (sub_nonpos.mpr h.2) (sub_nonpos.mpr (le_trans h.1 h.2))
  have hq1 : q ≤ 1 := by
    rcases h with h | h
    · have hp : 0 < B.1-A.1 := sub_pos.mpr (lt_of_le_of_ne (le_trans h.1 h.2) hAB)
      exact (div_le_iff₀ hp).2 (by linarith [h.2])
    · have hp : B.1-A.1 < 0 := sub_neg.mpr (lt_of_le_of_ne (le_trans h.1 h.2) (Ne.symm hAB))
      exact (div_le_iff_of_neg hp).2 (by linarith [h.1])
  have hy : q*(B.2-A.2)=Z.2-A.2 := by
    apply (mul_right_cancel₀ hd)
    unfold orient at hz
    linear_combination (B.2-A.2)*hq - hz
  refine ⟨1-q,q,by linarith,hq0,by ring,?_⟩
  apply Prod.ext <;> simp [smul_eq_mul]
  · linear_combination hq
  · linear_combination hy

theorem between_segment (A B Z : P) (hAB : A ≠ B)
    (hz : orient A B Z = 0) (hx : between A.1 B.1 Z.1)
    (hy : between A.2 B.2 Z.2) : Z ∈ segment ℝ A B := by
  by_cases h : A.1 = B.1
  · have h' : A.2 ≠ B.2 := fun H => hAB (Prod.ext h H)
    have hz' : orient (A.2,A.1) (B.2,B.1) (Z.2,Z.1) = 0 := by
      unfold orient at *
      linear_combination -hz
    obtain ⟨u,v,hu,hv,huv,heq⟩ :=
      between_segment_x (A.2,A.1) (B.2,B.1) (Z.2,Z.1) h' hz' hy
    refine ⟨u,v,hu,hv,huv,Prod.ext ?_ ?_⟩
    · exact congrArg Prod.snd heq
    · exact congrArg Prod.fst heq
  · exact between_segment_x A B Z h hz hx

theorem convex_combination_between (x y u v : ℝ) (hu : 0 ≤ u)
    (hv : 0 ≤ v) (huv : u+v=1) : between x y (u*x+v*y) := by
  have hux : u*x+v*x=x := by linear_combination x*huv
  have huy : u*y+v*y=y := by linear_combination y*huv
  rcases le_total x y with h | h
  · left
    constructor <;> nlinarith [mul_nonneg hv (sub_nonneg.mpr h),
      mul_nonneg hu (sub_nonneg.mpr h)]
  · right
    constructor <;> nlinarith [mul_nonneg hu (sub_nonneg.mpr h),
      mul_nonneg hv (sub_nonneg.mpr h)]

theorem segment_between (A B Z : P) (h : Z ∈ segment ℝ A B) :
    between A.1 B.1 Z.1 ∧ between A.2 B.2 Z.2 := by
  obtain ⟨u,v,hu,hv,huv,rfl⟩ := h
  exact ⟨convex_combination_between _ _ _ _ hu hv huv,
    convex_combination_between _ _ _ _ hu hv huv⟩

/-- The intersection of the supporting half-plane with the additional
condition that every zero lies on the proposed segment is convex. -/
theorem convex_face_gate (A B : P) :
    Convex ℝ {Z : P | 0 ≤ orient A B Z ∧
      (orient A B Z = 0 → Z ∈ segment ℝ A B)} := by
  intro X hX Y hY u v hu hv huv
  change 0 ≤ orient A B X ∧ _ at hX
  change 0 ≤ orient A B Y ∧ _ at hY
  change 0 ≤ orient A B (u • X+v • Y) ∧ _
  rw [orient_combo A B X Y u v huv]
  refine ⟨add_nonneg (mul_nonneg hu hX.1) (mul_nonneg hv hY.1),?_⟩
  intro hz
  by_cases hu0 : u=0
  · have hv1 : v=1 := by linarith
    simp [hu0,hv1] at hz ⊢
    exact hY.2 hz
  by_cases hv0 : v=0
  · have hu1 : u=1 := by linarith
    simp [hu1,hv0] at hz ⊢
    exact hX.2 hz
  have hx0 : orient A B X = 0 := by
    have hp : u*orient A B X = 0 := by
      linarith [mul_nonneg hu hX.1, mul_nonneg hv hY.1]
    exact (mul_eq_zero.mp hp).resolve_left hu0
  have hy0 : orient A B Y = 0 := by
    have hzero : v*orient A B Y = 0 := by simpa [hx0] using hz
    exact (mul_eq_zero.mp hzero).resolve_left hv0
  exact (convex_segment (𝕜 := ℝ) A B) (hX.2 hx0) (hY.2 hy0) hu hv huv

/-- All exact supporting face points, not just the labeled vertices. -/
theorem exact_face {ι : Type*} (p : ι → P) (i j : ι)
    (hAB : p i ≠ p j)
    (hside : ∀ k, 0 ≤ orient (p i) (p j) (p k))
    (hbetween : ∀ k, orient (p i) (p j) (p k)=0 →
      between (p i).1 (p j).1 (p k).1 ∧ between (p i).2 (p j).2 (p k).2) :
    convexHull ℝ (range p) ∩ {z | orient (p i) (p j) z = 0} =
      segment ℝ (p i) (p j) := by
  have inc : range p ⊆ {z : P | 0 ≤ orient (p i) (p j) z ∧
        (orient (p i) (p j) z = 0 → z ∈ segment ℝ (p i) (p j))} := by
    rintro z ⟨k,rfl⟩
    exact ⟨hside k,fun h => between_segment _ _ _ hAB h (hbetween k h).1 (hbetween k h).2⟩
  have gate := convexHull_min inc (convex_face_gate (p i) (p j))
  apply Subset.antisymm
  · intro z hz
    exact (gate hz.1).2 hz.2
  · intro z hz
    exact ⟨(convex_convexHull ℝ (range p)).segment_subset
      (subset_convexHull ℝ _ (mem_range_self i))
      (subset_convexHull ℝ _ (mem_range_self j)) hz,
      segment_collinear _ _ _ hz⟩

section Movement
variable {ι : Type*} [Fintype ι]
variable (a : ι → P) (d : P) (w : ι → ℝ)
def edge (i j : ι) (t : ℝ) : Prop :=
  point a d w i t ≠ point a d w j t ∧
  supporting a d w i j t ∧
  ∀ k, orient (point a d w i t) (point a d w j t) (point a d w k t)=0 →
    between (point a d w i t).1 (point a d w j t).1 (point a d w k t).1 ∧
    between (point a d w i t).2 (point a d w j t).2 (point a d w k t).2

theorem coordinates_le (i j : ι) (e : Bool) (s t l r : ℝ)
    (hs : l<s ∧ s<r) (ht : l<t ∧ t<r) (h : noEvent a d w l r) :
    coord (point a d w i s) e ≤ coord (point a d w j s) e ↔
    coord (point a d w i t) e ≤ coord (point a d w j t) e := by
  simpa only [sub_nonneg] using (coordinate_signs a d w i j e s t l r hs ht h).2.2

theorem between_invariant (i j k : ι) (e : Bool) (s t l r : ℝ)
    (hs : l<s ∧ s<r) (ht : l<t ∧ t<r) (h : noEvent a d w l r) :
    between (coord (point a d w i s) e) (coord (point a d w j s) e) (coord (point a d w k s) e) ↔
    between (coord (point a d w i t) e) (coord (point a d w j t) e) (coord (point a d w k t) e) := by
  unfold between
  rw [coordinates_le a d w i k e s t l r hs ht h,
    coordinates_le a d w k j e s t l r hs ht h,
    coordinates_le a d w j k e s t l r hs ht h,
    coordinates_le a d w k i e s t l r hs ht h]

theorem edge_invariant (i j : ι) (s t l r : ℝ)
    (hs : l<s ∧ s<r) (ht : l<t ∧ t<r) (h : noEvent a d w l r) :
    edge a d w i j s ↔ edge a d w i j t := by
  have he := collision_invariant a d w i j s t l r hs ht h
  have hsup := supporting_invariant a d w i j s t l r hs ht h
  constructor
  · rintro ⟨hn,hside,hb⟩
    refine ⟨fun H => hn (he.mpr H),hsup.mp hside,?_⟩
    intro k hk
    have hz := (orientation_signs a d w i j k s t l r hs ht h).2.1
    obtain ⟨hx,hy⟩ := hb k (hz.mpr hk)
    exact ⟨(between_invariant a d w i j k true s t l r hs ht h).mp hx,
      (between_invariant a d w i j k false s t l r hs ht h).mp hy⟩
  · rintro ⟨hn,hside,hb⟩
    refine ⟨fun H => hn (he.mp H),hsup.mpr hside,?_⟩
    intro k hk
    have hz := (orientation_signs a d w i j k s t l r hs ht h).2.1
    obtain ⟨hx,hy⟩ := hb k (hz.mp hk)
    exact ⟨(between_invariant a d w i j k true s t l r hs ht h).mpr hx,
      (between_invariant a d w i j k false s t l r hs ht h).mpr hy⟩

omit [Fintype ι] in
theorem edge_exact (i j : ι) (t : ℝ) (h : edge a d w i j t) :
    convexHull ℝ (range (fun k => point a d w k t)) ∩
      {z | orient (point a d w i t) (point a d w j t) z = 0} =
      segment ℝ (point a d w i t) (point a d w j t) :=
  exact_face _ _ _ h.1 h.2.1 h.2.2

omit [Fintype ι] in
/-- The finite label test is equivalent to exact recovery of the
whole supporting face when the endpoints are distinct and supporting. -/
theorem edge_iff_face (i j : ι) (t : ℝ)
    (hn : point a d w i t ≠ point a d w j t)
    (hs : supporting a d w i j t) :
    edge a d w i j t ↔
      convexHull ℝ (range (fun k => point a d w k t)) ∩
        {z | orient (point a d w i t) (point a d w j t) z = 0} =
        segment ℝ (point a d w i t) (point a d w j t) := by
  refine ⟨edge_exact a d w i j t,?_⟩
  intro h
  refine ⟨hn,hs,?_⟩
  intro k hk
  apply segment_between
  rw [← h]
  exact ⟨subset_convexHull ℝ _ (mem_range_self k),hk⟩

theorem fixed_boundary_faces (edges : List (ι × ι)) (s t l r : ℝ)
    (hs : l<s ∧ s<r) (ht : l<t ∧ t<r) (h : noEvent a d w l r)
    (he : ∀ e ∈ edges, edge a d w e.1 e.2 s) :
    ∀ e ∈ edges,
      convexHull ℝ (range (fun k => point a d w k t)) ∩
      {z | orient (point a d w e.1 t) (point a d w e.2 t) z = 0} =
      segment ℝ (point a d w e.1 t) (point a d w e.2 t) := by
  intro e hem
  exact edge_exact a d w e.1 e.2 t ((edge_invariant a d w e.1 e.2 s t l r hs ht h).mp (he e hem))
/-- Cyclic positions are fixed independently of the moving coordinates. -/
def next {n : ℕ} (i : Fin n) : Fin n :=
  ⟨(i.val+1)%n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

/-- One representative per geometric vertex, each directed maximal face
present, and every other admitted labeled edge equal to one of those
faces. The order uses cyclic positions, rather than sorting labels. -/
def completeCycle {n : ℕ} (v : Fin n → ι) (t : ℝ) : Prop :=
  (∀ i j, i ≠ j → point a d w (v i) t ≠ point a d w (v j) t) ∧
  (∀ i, edge a d w (v i) (v (next i)) t) ∧
  (∀ i j, edge a d w i j t → ∃ k,
    point a d w i t = point a d w (v k) t ∧
    point a d w j t = point a d w (v (next k)) t)

theorem completeCycle_transport {n : ℕ} (v : Fin n → ι) (s t l r : ℝ)
    (hs : l<s ∧ s<r) (ht : l<t ∧ t<r) (h : noEvent a d w l r)
    (hc : completeCycle a d w v s) : completeCycle a d w v t := by
  refine ⟨?_,?_,?_⟩
  · intro i j hn he
    exact hc.1 i j hn ((collision_invariant a d w (v i) (v j) s t l r hs ht h).mpr he)
  · intro i
    exact (edge_invariant a d w (v i) (v (next i)) s t l r hs ht h).mp (hc.2.1 i)
  · intro i j he
    obtain ⟨k,hk1,hk2⟩ := hc.2.2 i j ((edge_invariant a d w i j s t l r hs ht h).mpr he)
    exact ⟨k,(collision_invariant a d w i (v k) s t l r hs ht h).mp hk1,
      (collision_invariant a d w j (v (next k)) s t l r hs ht h).mp hk2⟩

theorem completeCycle_invariant {n : ℕ} (v : Fin n → ι) (s t l r : ℝ)
    (hs : l<s ∧ s<r) (ht : l<t ∧ t<r) (h : noEvent a d w l r) :
    completeCycle a d w v s ↔ completeCycle a d w v t :=
  ⟨completeCycle_transport a d w v s t l r hs ht h,
    completeCycle_transport a d w v t s l r ht hs h⟩

end Movement

#print axioms completeCycle_transport
#print axioms completeCycle_invariant
#print axioms convex_combination_between
#print axioms segment_between
#print axioms edge_iff_face
#print axioms orient_combo
#print axioms segment_collinear
#print axioms between_segment_x
#print axioms between_segment
#print axioms convex_face_gate
#print axioms exact_face
#print axioms coordinates_le
#print axioms between_invariant
#print axioms edge_invariant
#print axioms edge_exact
#print axioms fixed_boundary_faces
end PolygonBoundaryRecovery
